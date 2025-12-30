
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>
#include<algorithm>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <exception>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <array>

#include <sys/random.h>

#include <openssl/sha.h>
#include <openssl/ec.h>
#include <openssl/bn.h>
#include <openssl/obj_mac.h>
#include <openssl/evp.h>

namespace {

// ---------------- networking helpers ----------------
void send_all(int fd, const void* data, size_t len) {
    const uint8_t* p = static_cast<const uint8_t*>(data);
    while (len > 0) {
        ssize_t sent = send(fd, p, len, 0);
        if (sent <= 0) throw std::runtime_error("send failed");
        p += static_cast<size_t>(sent);
        len -= static_cast<size_t>(sent);
    }
}

void send_u64(int fd, uint64_t v) {
    uint64_t net = htobe64(v);
    send_all(fd, &net, sizeof(net));
}

void send_string(int fd, const std::string& s) {
    send_u64(fd, static_cast<uint64_t>(s.size()));
    if (!s.empty()) send_all(fd, s.data(), s.size());
}

int connect_to(const std::string& host_ip, uint16_t port) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) throw std::runtime_error("socket() failed");

    sockaddr_in addr{};
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    if (inet_pton(AF_INET, host_ip.c_str(), &addr.sin_addr) != 1) {
        close(fd);
        throw std::runtime_error("inet_pton failed for host " + host_ip);
    }

    if (connect(fd, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0) {
        int e = errno;
        close(fd);
        throw std::runtime_error("connect failed to " + host_ip + ":" + std::to_string(port) +
                                 " errno=" + std::to_string(e) + " (" + std::strerror(e) + ")");
    }
    return fd;
}

// ---------------- randomness ----------------
uint64_t random_u64() {
    uint64_t value = 0;
    size_t filled = 0;
    uint8_t* ptr = reinterpret_cast<uint8_t*>(&value);
    while (filled < sizeof(value)) {
        ssize_t got = getrandom(ptr + filled, sizeof(value) - filled, 0);
        if (got < 0) {
            if (errno == EINTR) continue;
            throw std::runtime_error("getrandom failed");
        }
        filled += static_cast<size_t>(got);
    }
    return value;
}

// ---------------- hex helpers ----------------
static int hexval(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return 10 + (c - 'a');
    if ('A' <= c && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static std::vector<uint8_t> hex_to_bytes(const std::string& hex) {
    std::string s = hex;
    // allow whitespace/newlines in key files
    s.erase(std::remove_if(s.begin(), s.end(), [](unsigned char ch){ return std::isspace(ch); }), s.end());

    if (s.size() % 2 != 0) throw std::runtime_error("hex length must be even");
    std::vector<uint8_t> out(s.size() / 2);
    for (size_t i = 0; i < out.size(); ++i) {
        int hi = hexval(s[2*i]);
        int lo = hexval(s[2*i + 1]);
        if (hi < 0 || lo < 0) throw std::runtime_error("invalid hex");
        out[i] = static_cast<uint8_t>((hi << 4) | lo);
    }
    return out;
}

static std::vector<uint8_t> read_file_bytes_hex(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open file: " + path);
    std::string hex((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    return hex_to_bytes(hex);
}

// ---------------- canonical message to sign ----------------
static void append_u64_be(std::vector<uint8_t>& buf, uint64_t v) {
    uint64_t net = htobe64(v);
    uint8_t tmp[8];
    std::memcpy(tmp, &net, 8);
    buf.insert(buf.end(), tmp, tmp + 8);
}

static void append_string(std::vector<uint8_t>& buf, const std::string& s) {
    append_u64_be(buf, static_cast<uint64_t>(s.size()));
    buf.insert(buf.end(), s.begin(), s.end());
}

static std::vector<uint8_t> build_to_sign(const std::string& role,
                                          const std::string& name,
                                          uint64_t bid_share,
                                          uint64_t id_share,
                                          uint64_t r_bid,
                                          const std::array<uint8_t,33>& C_bid) {
    std::vector<uint8_t> m;
    const char tag[] = "BIDMSGv1";
    m.insert(m.end(), tag, tag + sizeof(tag) - 1);

    append_string(m, role);
    append_string(m, name);
    append_u64_be(m, bid_share);
    append_u64_be(m, id_share);
    append_u64_be(m, r_bid);
    m.insert(m.end(), C_bid.begin(), C_bid.end());

    return m;
}

static std::array<uint8_t,64> ed25519_sign(const std::vector<uint8_t>& msg,
                                           const std::vector<uint8_t>& priv_seed_32) {
    if (priv_seed_32.size() != 32) throw std::runtime_error("Ed25519 private key must be 32 bytes (seed)");

    EVP_PKEY* pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr,
                                                  priv_seed_32.data(), priv_seed_32.size());
    if (!pkey) throw std::runtime_error("EVP_PKEY_new_raw_private_key failed");

    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    if (!ctx) { EVP_PKEY_free(pkey); throw std::runtime_error("EVP_MD_CTX_new failed"); }

    if (EVP_DigestSignInit(ctx, nullptr, nullptr, nullptr, pkey) != 1) {
        EVP_MD_CTX_free(ctx); EVP_PKEY_free(pkey);
        throw std::runtime_error("EVP_DigestSignInit failed");
    }

    std::array<uint8_t,64> sig{};
    size_t siglen = sig.size();
    if (EVP_DigestSign(ctx, sig.data(), &siglen, msg.data(), msg.size()) != 1 || siglen != 64) {
        EVP_MD_CTX_free(ctx); EVP_PKEY_free(pkey);
        throw std::runtime_error("EVP_DigestSign failed");
    }

    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(pkey);
    return sig;
}

// =====================================================================
// Pedersen commitment over secp256k1: C = s*G + r*H
// H = hash_to_scalar("PEDERSEN_H_V1") * G   (MUST match p0/p1)
// =====================================================================

struct PedersenCtx {
    EC_GROUP* group{nullptr};
    BN_CTX* bn_ctx{nullptr};
    BIGNUM* order{nullptr};
    EC_POINT* H{nullptr};

    PedersenCtx() {
        group = EC_GROUP_new_by_curve_name(NID_secp256k1);
        if (!group) throw std::runtime_error("EC_GROUP_new_by_curve_name failed");

        bn_ctx = BN_CTX_new();
        if (!bn_ctx) throw std::runtime_error("BN_CTX_new failed");

        order = BN_new();
        if (!order) throw std::runtime_error("BN_new(order) failed");

        if (EC_GROUP_get_order(group, order, bn_ctx) != 1)
            throw std::runtime_error("EC_GROUP_get_order failed");

        H = EC_POINT_new(group);
        if (!H) throw std::runtime_error("EC_POINT_new(H) failed");

        const char label[] = "PEDERSEN_H_V1";
        uint8_t digest[32];
        SHA256(reinterpret_cast<const uint8_t*>(label), sizeof(label) - 1, digest);

        BIGNUM* h = BN_bin2bn(digest, 32, nullptr);
        if (!h) throw std::runtime_error("BN_bin2bn failed");

        if (BN_mod(h, h, order, bn_ctx) != 1) {
            BN_free(h);
            throw std::runtime_error("BN_mod failed");
        }
        if (BN_is_zero(h)) {
            BN_free(h);
            throw std::runtime_error("derived H scalar is zero; change label");
        }

        if (EC_POINT_mul(group, H, h, nullptr, nullptr, bn_ctx) != 1) {
            BN_free(h);
            throw std::runtime_error("EC_POINT_mul for H failed");
        }
        BN_free(h);
    }

    ~PedersenCtx() {
        if (H) EC_POINT_free(H);
        if (order) BN_free(order);
        if (bn_ctx) BN_CTX_free(bn_ctx);
        if (group) EC_GROUP_free(group);
    }
};

PedersenCtx& pedersen() {
    static PedersenCtx ctx;
    return ctx;
}

static BIGNUM* u64_to_bn_mod(uint64_t v, const BIGNUM* mod, BN_CTX* bn_ctx) {
    uint8_t be[8];
    uint64_t net = htobe64(v);
    std::memcpy(be, &net, 8);

    BIGNUM* bn = BN_bin2bn(be, 8, nullptr);
    if (!bn) throw std::runtime_error("BN_bin2bn failed");

    if (BN_mod(bn, bn, mod, bn_ctx) != 1) {
        BN_free(bn);
        throw std::runtime_error("BN_mod failed");
    }
    return bn;
}

std::array<uint8_t, 33> pedersen_commit_compressed(uint64_t share, uint64_t r) {
    auto& ctx = pedersen();

    BIGNUM* s = u64_to_bn_mod(share, ctx.order, ctx.bn_ctx);
    BIGNUM* rr = u64_to_bn_mod(r, ctx.order, ctx.bn_ctx);

    EC_POINT* C = EC_POINT_new(ctx.group);
    EC_POINT* rH = EC_POINT_new(ctx.group);
    if (!C || !rH) {
        if (C) EC_POINT_free(C);
        if (rH) EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_new failed");
    }

    if (EC_POINT_mul(ctx.group, C, s, nullptr, nullptr, ctx.bn_ctx) != 1) {
        EC_POINT_free(C); EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_mul(C=sG) failed");
    }

    if (EC_POINT_mul(ctx.group, rH, nullptr, ctx.H, rr, ctx.bn_ctx) != 1) {
        EC_POINT_free(C); EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_mul(rH=rH) failed");
    }

    if (EC_POINT_add(ctx.group, C, C, rH, ctx.bn_ctx) != 1) {
        EC_POINT_free(C); EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_add failed");
    }

    std::array<uint8_t, 33> out{};
    size_t n = EC_POINT_point2oct(ctx.group, C, POINT_CONVERSION_COMPRESSED,
                                 out.data(), out.size(), ctx.bn_ctx);
    if (n != out.size()) {
        EC_POINT_free(C); EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_point2oct failed");
    }

    EC_POINT_free(C);
    EC_POINT_free(rH);
    BN_free(s);
    BN_free(rr);
    return out;
}

// ---------------- args ----------------
struct Args {
    std::string role;      // buyer or seller
    std::string name;
    uint64_t bid = 0;      // full bid value
    uint64_t id  = 0;      // full id value
    std::string p0_ip = "127.0.0.1";
    std::string p1_ip = "127.0.0.1";
    std::string p0_pub_path = "keys/p0.elg.pub";
    std::string p1_pub_path = "keys/p1.elg.pub";
};

static void usage(const char* prog) {
    std::cerr <<
      "Usage:\n"
      "  " << prog << " --role buyer|seller --name <str> --bid <u64> --id <u64> [--p0 <ip>] [--p1 <ip>] [--p0pub <path>] [--p1pub <path>]\n"
      "\nExamples:\n"
      "  " << prog << " --role buyer  --name Bidder-Alpha --bid 80 --id 1001\n"
      "  " << prog << " --role seller --name Bidder-Delta --bid 50 --id 2001\n";
}

Args parse_args(int argc, char** argv) {
    Args a;
    for (int i = 1; i < argc; ++i) {
        std::string s(argv[i]);
        auto need = [&](const std::string& flag) -> std::string {
            if (i + 1 >= argc) throw std::invalid_argument("missing value for " + flag);
            return std::string(argv[++i]);
        };

        if (s == "--role") a.role = need("--role");
        else if (s == "--name") a.name = need("--name");
        else if (s == "--bid") a.bid = std::stoull(need("--bid"));
        else if (s == "--id")  a.id  = std::stoull(need("--id"));
        else if (s == "--p0")  a.p0_ip = need("--p0");
        else if (s == "--p1")  a.p1_ip = need("--p1");
        else if (s == "--p0pub") a.p0_pub_path = need("--p0pub");
        else if (s == "--p1pub") a.p1_pub_path = need("--p1pub");
        else throw std::invalid_argument("Unknown argument: " + s);
    }

    if (a.role != "buyer" && a.role != "seller")
        throw std::invalid_argument("--role must be buyer or seller");
    if (a.name.empty())
        throw std::invalid_argument("--name is required");
    return a;
}

uint16_t port_for_p0(const std::string& role) { return (role == "buyer") ? 7000 : 7002; }
uint16_t port_for_p1(const std::string& role) { return (role == "buyer") ? 7001 : 7003; }

// ---------------- ElGamal (ECIES style) ----------------
std::array<uint8_t,33> read_pubkey_compressed(const std::string& path) {
    auto bytes = read_file_bytes_hex(path);
    if (bytes.size() != 33) throw std::runtime_error("ElGamal public key must be 33 bytes in " + path);
    std::array<uint8_t,33> out{};
    std::memcpy(out.data(), bytes.data(), out.size());
    return out;
}

struct EncryptedPayload {
    std::array<uint8_t,33> eph_pub{};
    std::array<uint8_t,12> nonce{};
    std::array<uint8_t,16> tag{};
    std::vector<uint8_t> ciphertext;
};

static void random_bytes(uint8_t* out, size_t n) {
    size_t filled = 0;
    while (filled < n) {
        ssize_t got = getrandom(out + filled, n - filled, 0);
        if (got < 0) {
            if (errno == EINTR) continue;
            throw std::runtime_error("getrandom failed");
        }
        filled += static_cast<size_t>(got);
    }
}

EncryptedPayload elgamal_encrypt(const std::vector<uint8_t>& plaintext,
                                 const std::array<uint8_t,33>& pubkey_bytes) {
    auto& ctx = pedersen();

    EC_POINT* pub = EC_POINT_new(ctx.group);
    if (!pub) throw std::runtime_error("EC_POINT_new failed for pubkey");
    if (EC_POINT_oct2point(ctx.group, pub, pubkey_bytes.data(), pubkey_bytes.size(), ctx.bn_ctx) != 1) {
        EC_POINT_free(pub);
        throw std::runtime_error("invalid auctioneer public key");
    }

    BIGNUM* k = BN_new();
    EC_POINT* eph = EC_POINT_new(ctx.group);
    EC_POINT* shared = EC_POINT_new(ctx.group);
    if (!k || !eph || !shared) {
        if (k) BN_free(k);
        if (eph) EC_POINT_free(eph);
        if (shared) EC_POINT_free(shared);
        EC_POINT_free(pub);
        throw std::runtime_error("allocation failed");
    }

    if (BN_rand_range(k, ctx.order) != 1) {
        BN_free(k); EC_POINT_free(eph); EC_POINT_free(shared); EC_POINT_free(pub);
        throw std::runtime_error("BN_rand_range failed");
    }

    if (EC_POINT_mul(ctx.group, eph, k, nullptr, nullptr, ctx.bn_ctx) != 1 ||
        EC_POINT_mul(ctx.group, shared, nullptr, pub, k, ctx.bn_ctx) != 1) {
        BN_free(k); EC_POINT_free(eph); EC_POINT_free(shared); EC_POINT_free(pub);
        throw std::runtime_error("EC_POINT_mul failed");
    }

    EncryptedPayload out;
    size_t eph_len = EC_POINT_point2oct(ctx.group, eph, POINT_CONVERSION_COMPRESSED,
                                        out.eph_pub.data(), out.eph_pub.size(), ctx.bn_ctx);
    if (eph_len != out.eph_pub.size()) {
        BN_free(k); EC_POINT_free(eph); EC_POINT_free(shared); EC_POINT_free(pub);
        throw std::runtime_error("failed to encode ephemeral key");
    }

    std::array<uint8_t,33> shared_bytes{};
    size_t shared_len = EC_POINT_point2oct(ctx.group, shared, POINT_CONVERSION_COMPRESSED,
                                           shared_bytes.data(), shared_bytes.size(), ctx.bn_ctx);
    if (shared_len != shared_bytes.size()) {
        BN_free(k); EC_POINT_free(eph); EC_POINT_free(shared); EC_POINT_free(pub);
        throw std::runtime_error("failed to encode shared secret");
    }

    BN_free(k);
    EC_POINT_free(eph);
    EC_POINT_free(shared);
    EC_POINT_free(pub);

    uint8_t key[32];
    SHA256(shared_bytes.data(), shared_bytes.size(), key);

    random_bytes(out.nonce.data(), out.nonce.size());

    EVP_CIPHER_CTX* cctx = EVP_CIPHER_CTX_new();
    if (!cctx) throw std::runtime_error("EVP_CIPHER_CTX_new failed");

    if (EVP_EncryptInit_ex(cctx, EVP_aes_256_gcm(), nullptr, nullptr, nullptr) != 1 ||
        EVP_CIPHER_CTX_ctrl(cctx, EVP_CTRL_GCM_SET_IVLEN, out.nonce.size(), nullptr) != 1 ||
        EVP_EncryptInit_ex(cctx, nullptr, nullptr, key, out.nonce.data()) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM init failed");
    }

    std::vector<uint8_t> cipher(plaintext.size());
    int len = 0, total = 0;
    if (EVP_EncryptUpdate(cctx, cipher.data(), &len, plaintext.data(), static_cast<int>(plaintext.size())) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM encrypt failed");
    }
    total = len;

    if (EVP_EncryptFinal_ex(cctx, cipher.data() + total, &len) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM final failed");
    }
    total += len;
    cipher.resize(static_cast<size_t>(total));

    if (EVP_CIPHER_CTX_ctrl(cctx, EVP_CTRL_GCM_GET_TAG, out.tag.size(), out.tag.data()) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM get tag failed");
    }

    EVP_CIPHER_CTX_free(cctx);
    out.ciphertext = std::move(cipher);
    return out;
}

std::vector<uint8_t> serialize_encrypted(const EncryptedPayload& enc) {
    std::vector<uint8_t> out;
    out.reserve(enc.eph_pub.size() + enc.nonce.size() + enc.tag.size() + enc.ciphertext.size());
    out.insert(out.end(), enc.eph_pub.begin(), enc.eph_pub.end());
    out.insert(out.end(), enc.nonce.begin(), enc.nonce.end());
    out.insert(out.end(), enc.tag.begin(), enc.tag.end());
    out.insert(out.end(), enc.ciphertext.begin(), enc.ciphertext.end());
    return out;
}

std::vector<uint8_t> build_plaintext(const std::string& name,
                                     uint64_t bid_share,
                                     uint64_t id_share,
                                     uint64_t r_bid,
                                     const std::array<uint8_t,33>& C_bid,
                                     const std::array<uint8_t,64>& sig) {
    std::vector<uint8_t> buf;
    append_string(buf, name);
    append_u64_be(buf, bid_share);
    append_u64_be(buf, id_share);
    append_u64_be(buf, r_bid);
    buf.insert(buf.end(), C_bid.begin(), C_bid.end());
    buf.insert(buf.end(), sig.begin(), sig.end());
    return buf;
}

void send_to_auctioneer(const std::string& ip, uint16_t port,
                        const std::string& name,
                        uint64_t bid_share, uint64_t id_share,
                        uint64_t r_bid,
                        const std::array<uint8_t, 33>& C_bid,
                        const std::array<uint8_t, 64>& sig,
                        const std::array<uint8_t,33>& enc_pub) {
    int fd = connect_to(ip, port);

    auto plaintext = build_plaintext(name, bid_share, id_share, r_bid, C_bid, sig);
    auto enc = elgamal_encrypt(plaintext, enc_pub);
    auto wire = serialize_encrypted(enc);

    send_u64(fd, static_cast<uint64_t>(wire.size()));
    send_all(fd, wire.data(), wire.size());

    close(fd);
}

} // namespace

int main(int argc, char** argv) {
    try {
        Args a = parse_args(argc, argv);

        // load bidder private key (Ed25519 seed) from keys/<name>.priv
        std::string priv_path = std::string("keys/") + a.name + ".priv";
        auto priv = read_file_bytes_hex(priv_path);
        if (priv.size() != 32) {
            throw std::runtime_error("private key must be 32 bytes hex in " + priv_path);
        }

        auto p0_pub = read_pubkey_compressed(a.p0_pub_path);
        auto p1_pub = read_pubkey_compressed(a.p1_pub_path);

        // -------- additive sharing --------
        uint64_t bid0 = random_u64();
        uint64_t bid1 = a.bid - bid0; // wrap OK

        uint64_t id0 = random_u64();
        uint64_t id1 = a.id - id0;

        // commitment randomness per share
        uint64_t r0 = random_u64();
        uint64_t r1 = random_u64();

        auto C0 = pedersen_commit_compressed(bid0, r0);
        auto C1 = pedersen_commit_compressed(bid1, r1);

        // sign messages per-auctioneer (shares differ!)
        auto m0 = build_to_sign(a.role, a.name, bid0, id0, r0, C0);
        auto m1 = build_to_sign(a.role, a.name, bid1, id1, r1, C1);

        auto sig0 = ed25519_sign(m0, priv);
        auto sig1 = ed25519_sign(m1, priv);

        uint16_t p0_port = port_for_p0(a.role);
        uint16_t p1_port = port_for_p1(a.role);

        std::cout << "Bidder '" << a.name << "' role=" << a.role << "\n"
                  << "  full bid=" << a.bid << " full id=" << a.id << "\n"
                  << "  sending shares: (P0 bid=" << bid0 << ", P1 bid=" << bid1 << ")\n"
                  << "                (P0 id =" << id0  << ", P1 id =" << id1  << ")\n"
                  << "  -> P0 " << a.p0_ip << ":" << p0_port << "\n"
                  << "  -> P1 " << a.p1_ip << ":" << p1_port << "\n";

        send_to_auctioneer(a.p0_ip, p0_port, a.name, bid0, id0, r0, C0, sig0, p0_pub);
        send_to_auctioneer(a.p1_ip, p1_port, a.name, bid1, id1, r1, C1, sig1, p1_pub);

        std::cout << "Bidder '" << a.name << "' done.\n";
        return 0;

    } catch (const std::exception& ex) {
        std::cerr << "bidder error: " << ex.what() << "\n";
        usage(argv[0]);
        return 1;
    }
}
