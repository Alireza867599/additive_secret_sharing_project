#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <array>
#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <exception>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <sys/random.h>

#include <openssl/sha.h>
#include <openssl/ec.h>
#include <openssl/bn.h>
#include <openssl/obj_mac.h>

#include <openssl/evp.h>   // Ed25519

namespace {

static std::vector<uint8_t> read_file_bytes_hex(const std::string& path) {
    std::ifstream in(path);
    if (!in)
        throw std::runtime_error("cannot open file: " + path);

    std::string hex;
    in >> hex;  // read hex string (ignores whitespace)

    if (hex.size() % 2 != 0)
        throw std::runtime_error("hex file has odd length: " + path);

    auto hexval = [](char c) -> int {
        if ('0' <= c && c <= '9') return c - '0';
        if ('a' <= c && c <= 'f') return c - 'a' + 10;
        if ('A' <= c && c <= 'F') return c - 'A' + 10;
        return -1;
    };

    std::vector<uint8_t> out(hex.size() / 2);
    for (size_t i = 0; i < out.size(); ++i) {
        int hi = hexval(hex[2*i]);
        int lo = hexval(hex[2*i + 1]);
        if (hi < 0 || lo < 0)
            throw std::runtime_error("invalid hex character in " + path);
        out[i] = static_cast<uint8_t>((hi << 4) | lo);
    }
    return out;
}


// =================== basic wrap arithmetic ===================
uint64_t add_wrap(uint64_t a, uint64_t b) { return a + b; }
uint64_t sub_wrap(uint64_t a, uint64_t b) { return a - b; }
uint64_t mul_wrap(uint64_t a, uint64_t b) {
    return static_cast<uint64_t>(static_cast<unsigned __int128>(a) * b);
}

// =================== randomness ===================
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
uint64_t random_mask31() { return random_u64() & ((1ULL << 31) - 1); }

// =================== networking ===================
void send_all(int fd, const void* data, size_t len) {
    const uint8_t* ptr = static_cast<const uint8_t*>(data);
    while (len > 0) {
        ssize_t sent = send(fd, ptr, len, 0);
        if (sent <= 0) throw std::runtime_error("send failed");
        ptr += static_cast<size_t>(sent);
        len -= static_cast<size_t>(sent);
    }
}
void recv_all(int fd, void* data, size_t len) {
    uint8_t* ptr = static_cast<uint8_t*>(data);
    while (len > 0) {
        ssize_t got = recv(fd, ptr, len, MSG_WAITALL);
        if (got <= 0) throw std::runtime_error("recv failed");
        ptr += static_cast<size_t>(got);
        len -= static_cast<size_t>(got);
    }
}
void send_u64(int fd, uint64_t value) {
    uint64_t net = htobe64(value);
    send_all(fd, &net, sizeof(net));
}
uint64_t recv_u64(int fd) {
    uint64_t net = 0;
    recv_all(fd, &net, sizeof(net));
    return be64toh(net);
}
void send_u64_pair(int fd, uint64_t first, uint64_t second) {
    uint64_t buf[2] = { htobe64(first), htobe64(second) };
    send_all(fd, buf, sizeof(buf));
}
void recv_u64_pair(int fd, uint64_t& first, uint64_t& second) {
    uint64_t buf[2];
    recv_all(fd, buf, sizeof(buf));
    first = be64toh(buf[0]);
    second = be64toh(buf[1]);
}
void send_u64_vector(int fd, const std::vector<uint64_t>& values) {
    if (values.empty()) return;
    std::vector<uint64_t> buf(values.size());
    for (size_t i = 0; i < values.size(); ++i) buf[i] = htobe64(values[i]);
    send_all(fd, buf.data(), buf.size() * sizeof(uint64_t));
}
void recv_u64_vector(int fd, std::vector<uint64_t>& values) {
    if (values.empty()) return;
    std::vector<uint64_t> buf(values.size());
    recv_all(fd, buf.data(), buf.size() * sizeof(uint64_t));
    for (size_t i = 0; i < values.size(); ++i) values[i] = be64toh(buf[i]);
}
int create_listener(uint16_t port) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) throw std::runtime_error("socket creation failed");
    int opt = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));

    sockaddr_in addr{};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = INADDR_ANY;
    addr.sin_port = htons(port);
    if (bind(fd, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0)
        throw std::runtime_error("bind failed");
    if (listen(fd, 128) < 0) throw std::runtime_error("listen failed");
    return fd;
}

// =================== string helpers ===================
std::string recv_string(int fd) {
    uint64_t n = recv_u64(fd);
    std::string s;
    s.resize(static_cast<size_t>(n));
    if (n) recv_all(fd, s.data(), static_cast<size_t>(n));
    return s;
}
void recv_bytes(int fd, uint8_t* out, size_t n) { recv_all(fd, out, n); }

// =================== shuffle helpers ===================
std::vector<uint64_t> apply_shuffle_masks(const std::vector<uint64_t>& c_share,
                                         const std::vector<uint64_t>& a_share,
                                         const std::vector<uint64_t>& b_share,
                                         const std::vector<uint64_t>& e_total,
                                         const std::vector<uint64_t>& f_total,
                                         uint64_t n,
                                         bool include_public_term) {
    std::vector<uint64_t> result = c_share;
    for (uint64_t col = 0; col < n; ++col) {
        uint64_t acc = result[col];
        for (uint64_t row = 0; row < n; ++row) {
            uint64_t offset = row * n + col;
            uint64_t eb = mul_wrap(e_total[row], b_share[offset]);
            uint64_t af = mul_wrap(a_share[row], f_total[offset]);
            uint64_t contribution = add_wrap(eb, af);
            if (include_public_term) {
                uint64_t ef = mul_wrap(e_total[row], f_total[offset]);
                contribution = add_wrap(contribution, ef);
            }
            acc = add_wrap(acc, contribution);
        }
        result[col] = acc;
    }
    return result;
}
std::vector<std::pair<uint64_t, uint64_t>> build_bubble_schedule(uint64_t n) {
    std::vector<std::pair<uint64_t, uint64_t>> schedule;
    schedule.reserve(n * (n - 1) / 2);
    for (uint64_t pass = 0; pass < n - 1; ++pass) {
        for (uint64_t i = 0; i < n - 1 - pass; ++i) schedule.emplace_back(i, i + 1);
    }
    return schedule;
}

// =================== Pedersen commitment (secp256k1) ===================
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
            throw std::runtime_error("derived H scalar is zero; choose different label");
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
PedersenCtx& pedersen() { static PedersenCtx ctx; return ctx; }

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

static void pedersen_commit(uint64_t share, uint64_t r, std::array<uint8_t, 33>& out_compressed) {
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

    size_t n = EC_POINT_point2oct(ctx.group, C, POINT_CONVERSION_COMPRESSED,
                                  out_compressed.data(), out_compressed.size(), ctx.bn_ctx);
    if (n != out_compressed.size()) {
        EC_POINT_free(C); EC_POINT_free(rH);
        BN_free(s); BN_free(rr);
        throw std::runtime_error("EC_POINT_point2oct failed");
    }

    EC_POINT_free(C);
    EC_POINT_free(rH);
    BN_free(s);
    BN_free(rr);
}

static bool pedersen_verify(uint64_t share, uint64_t r, const std::array<uint8_t, 33>& C_recv) {
    auto& ctx = pedersen();
    EC_POINT* tmp = EC_POINT_new(ctx.group);
    if (!tmp) throw std::runtime_error("EC_POINT_new failed");
    bool parse_ok = (EC_POINT_oct2point(ctx.group, tmp, C_recv.data(), C_recv.size(), ctx.bn_ctx)
                                         == 1);
    EC_POINT_free(tmp);
    if (!parse_ok) return false;

    std::array<uint8_t, 33> C_exp{};
    pedersen_commit(share, r, C_exp);
    return (C_exp == C_recv);
}

// =================== ElGamal (ECIES-style) decryption ===================
struct ElgamalPriv { std::array<uint8_t,32> scalar; };

ElgamalPriv load_elgamal_priv(const std::string& path) {
    auto bytes = read_file_bytes_hex(path);
    if (bytes.size() != 32) throw std::runtime_error("ElGamal private key must be 32 bytes in " + path);
    ElgamalPriv p{};
    std::memcpy(p.scalar.data(), bytes.data(), p.scalar.size());
    return p;
}

static uint64_t read_u64_be(const std::vector<uint8_t>& buf, size_t& off) {
    if (off + 8 > buf.size()) throw std::runtime_error("malformed plaintext (u64)");
    uint64_t net = 0;
    std::memcpy(&net, buf.data() + off, 8);
    off += 8;
    return be64toh(net);
}

static std::string read_string_len(const std::vector<uint8_t>& buf, size_t& off) {
    uint64_t n = read_u64_be(buf, off);
    if (off + n > buf.size()) throw std::runtime_error("malformed plaintext (string)");
    std::string s(reinterpret_cast<const char*>(buf.data() + off), static_cast<size_t>(n));
    off += static_cast<size_t>(n);
    return s;
}

struct PlainBidderPayload {
    std::string name;
    uint64_t bid_share;
    uint64_t id_share;
    uint64_t r_bid;
    std::array<uint8_t,33> C_bid;
    std::array<uint8_t,64> sig;
};

PlainBidderPayload decode_plaintext(const std::vector<uint8_t>& plaintext) {
    size_t off = 0;
    PlainBidderPayload p;
    p.name = read_string_len(plaintext, off);
    p.bid_share = read_u64_be(plaintext, off);
    p.id_share  = read_u64_be(plaintext, off);
    p.r_bid     = read_u64_be(plaintext, off);

    if (off + p.C_bid.size() + p.sig.size() != plaintext.size())
        throw std::runtime_error("malformed plaintext (length mismatch)");
    std::memcpy(p.C_bid.data(), plaintext.data() + off, p.C_bid.size());
    off += p.C_bid.size();
    std::memcpy(p.sig.data(), plaintext.data() + off, p.sig.size());
    return p;
}

std::vector<uint8_t> elgamal_decrypt(const std::vector<uint8_t>& wire,
                                     const ElgamalPriv& priv) {
    auto& ctx = pedersen();
    constexpr size_t eph_len = 33, nonce_len = 12, tag_len = 16;
    if (wire.size() < eph_len + nonce_len + tag_len)
        throw std::runtime_error("ciphertext too short");

    const uint8_t* eph_bytes = wire.data();
    const uint8_t* nonce = eph_bytes + eph_len;
    const uint8_t* tag   = nonce + nonce_len;
    const uint8_t* cipher = tag + tag_len;
    size_t cipher_len = wire.size() - (eph_len + nonce_len + tag_len);

    EC_POINT* eph = EC_POINT_new(ctx.group);
    if (!eph) throw std::runtime_error("EC_POINT_new failed");
    if (EC_POINT_oct2point(ctx.group, eph, eph_bytes, eph_len, ctx.bn_ctx) != 1) {
        EC_POINT_free(eph);
        throw std::runtime_error("invalid ephemeral key");
    }

    BIGNUM* d = BN_bin2bn(priv.scalar.data(), priv.scalar.size(), nullptr);
    EC_POINT* shared = EC_POINT_new(ctx.group);
    if (!d || !shared) {
        if (d) BN_free(d);
        if (shared) EC_POINT_free(shared);
        EC_POINT_free(eph);
        throw std::runtime_error("allocation failed");
    }

    if (EC_POINT_mul(ctx.group, shared, nullptr, eph, d, ctx.bn_ctx) != 1) {
        BN_free(d); EC_POINT_free(shared); EC_POINT_free(eph);
        throw std::runtime_error("shared secret derivation failed");
    }

    std::array<uint8_t,33> shared_bytes{};
    size_t out_len = EC_POINT_point2oct(ctx.group, shared, POINT_CONVERSION_COMPRESSED,
                                        shared_bytes.data(), shared_bytes.size(), ctx.bn_ctx);
    BN_free(d);
    EC_POINT_free(shared);
    EC_POINT_free(eph);
    if (out_len != shared_bytes.size()) throw std::runtime_error("encode shared secret failed");

    uint8_t key[32];
    SHA256(shared_bytes.data(), shared_bytes.size(), key);

    EVP_CIPHER_CTX* cctx = EVP_CIPHER_CTX_new();
    if (!cctx) throw std::runtime_error("EVP_CIPHER_CTX_new failed");

    if (EVP_DecryptInit_ex(cctx, EVP_aes_256_gcm(), nullptr, nullptr, nullptr) != 1 ||
        EVP_CIPHER_CTX_ctrl(cctx, EVP_CTRL_GCM_SET_IVLEN, nonce_len, nullptr) != 1 ||
        EVP_DecryptInit_ex(cctx, nullptr, nullptr, key, nonce) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM init failed");
    }

    std::vector<uint8_t> plaintext(cipher_len);
    int len = 0, total = 0;
    if (EVP_DecryptUpdate(cctx, plaintext.data(), &len, cipher, static_cast<int>(cipher_len)) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM decrypt failed");
    }
    total = len;

    if (EVP_CIPHER_CTX_ctrl(cctx, EVP_CTRL_GCM_SET_TAG, tag_len, const_cast<uint8_t*>(tag)) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM set tag failed");
    }

    if (EVP_DecryptFinal_ex(cctx, plaintext.data() + total, &len) != 1) {
        EVP_CIPHER_CTX_free(cctx);
        throw std::runtime_error("AES-GCM tag verification failed");
    }
    total += len;
    plaintext.resize(static_cast<size_t>(total));
    EVP_CIPHER_CTX_free(cctx);
    return plaintext;
}

// =================== Ed25519 + JSON pubkeys ===================
static int hexval(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return 10 + (c - 'a');
    if ('A' <= c && c <= 'F') return 10 + (c - 'A');
    return -1;
}
static std::vector<uint8_t> hex_to_bytes(const std::string& hex) {
    std::string h;
    h.reserve(hex.size());
    for (char c : hex) if (!std::isspace((unsigned char)c)) h.push_back(c);
    if (h.size() % 2 != 0) throw std::runtime_error("hex length must be even");
    std::vector<uint8_t> out(h.size() / 2);
    for (size_t i = 0; i < out.size(); ++i) {
        int hi = hexval(h[2*i]);
        int lo = hexval(h[2*i + 1]);
        if (hi < 0 || lo < 0) throw std::runtime_error("invalid hex");
        out[i] = static_cast<uint8_t>((hi << 4) | lo);
    }
    return out;
}

// Tiny JSON extractor for { "name": "hexpub", ... } without external libs.
static std::map<std::string, std::array<uint8_t, 32>>
load_pubkeys_json(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open pubkeys file: " + path);
    std::string s((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());

    std::vector<std::string> quoted;
    quoted.reserve(64);

    for (size_t i = 0; i < s.size(); ) {
        if (s[i] != '"') { ++i; continue; }
        size_t j = i + 1;
        std::string val;
        while (j < s.size()) {
            char c = s[j++];
            if (c == '\\') { if (j < s.size()) val.push_back(s[j++]); continue; }
            if (c == '"') break;
            val.push_back(c);
        }
        quoted.push_back(val);
        i = j;
    }

    std::map<std::string, std::array<uint8_t, 32>> out;
    for (size_t i = 0; i + 1 < quoted.size(); i += 2) {
        const std::string& name = quoted[i];
        const std::string& hex  = quoted[i + 1];
        auto bytes = hex_to_bytes(hex);
        if (bytes.size() != 32) {
            throw std::runtime_error("pubkey for " + name + " must be 32 bytes (64 hex chars)");
        }
        std::array<uint8_t, 32> pk{};
        std::memcpy(pk.data(), bytes.data(), 32);
        out[name] = pk;
    }
    if (out.empty()) throw std::runtime_error("pubkeys.json parsed empty (format issue?)");
    return out;
}

static void append_u64_be(std::vector<uint8_t>& msg, uint64_t v) {
    uint64_t net = htobe64(v);
    uint8_t b[8];
    std::memcpy(b, &net, 8);
    msg.insert(msg.end(), b, b + 8);
}
static void append_string_lenpref(std::vector<uint8_t>& msg, const std::string& s) {
    append_u64_be(msg, static_cast<uint64_t>(s.size()));
    msg.insert(msg.end(), s.begin(), s.end());
}

// EXACT bidder.cpp message format:
static std::vector<uint8_t> build_bidder_msg_exact(const std::string& role,
                                                   const std::string& name,
                                                   uint64_t bid_share,
                                                   uint64_t id_share,
                                                   uint64_t r_bid,
                                                   const std::array<uint8_t,33>& C_bid) {
    std::vector<uint8_t> m;
    const char tag[] = "BIDMSGv1";
    m.insert(m.end(), tag, tag + sizeof(tag) - 1);

    append_string_lenpref(m, role);
    append_string_lenpref(m, name);
    append_u64_be(m, bid_share);
    append_u64_be(m, id_share);
    append_u64_be(m, r_bid);
    m.insert(m.end(), C_bid.begin(), C_bid.end());
    return m;
}

static bool ed25519_verify_msg(const std::array<uint8_t, 32>& pubkey,
                               const std::vector<uint8_t>& msg,
                               const std::array<uint8_t, 64>& sig) {
    EVP_PKEY* pkey = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, nullptr,
                                                 pubkey.data(), pubkey.size());
    if (!pkey) return false;

    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    if (!ctx) { EVP_PKEY_free(pkey); return false; }

    int ok = 0;
    if (EVP_DigestVerifyInit(ctx, nullptr, nullptr, nullptr, pkey) == 1) {
        ok = EVP_DigestVerify(ctx, sig.data(), sig.size(), msg.data(), msg.size());
    }

    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(pkey);
    return ok == 1;
}

// =================== protocol types ===================
struct BeaverShare { uint64_t a, b, c; };
struct CompareTriples {
    BeaverShare t2;
    BeaverShare bid_f_y_minus_x;
    BeaverShare bid_f_x_minus_y;
    BeaverShare id_f_y_minus_x;
    BeaverShare id_f_x_minus_y;
};
struct ClearingTriples {
    BeaverShare cond1_t2;
    BeaverShare ge_forward_t2;
    BeaverShare ge_reverse_t2;
    BeaverShare eq_and;
    BeaverShare final_and;
    BeaverShare k_update;
};
enum class DatasetKind : uint64_t { Buyers = 0, Sellers = 1 };

struct RunConfig {
    DatasetKind kind;
    bool descending;
    std::string label;
    std::vector<uint64_t> bid_shares;
    std::vector<uint64_t> id_shares;
};

struct SortedResult {
    RunConfig run;
    std::vector<uint64_t> bid_shares;
    std::vector<uint64_t> id_shares;

    std::vector<uint64_t> peer_bid_shares;
    std::vector<uint64_t> peer_id_shares;

    std::vector<int64_t> id_totals;
};

int64_t to_signed(uint64_t v) { return static_cast<int64_t>(v); }

// =================== bidder intake (read first, verify later) ===================
struct BidderPacket {
    std::string name;
    uint64_t bid_share;
    uint64_t id_share;
    uint64_t r_bid;
    std::array<uint8_t,33> C_bid;
    std::array<uint8_t,64> sig;
    std::string role; // provided by caller ("buyer"/"seller") to match bidder.cpp
};
struct BidderRecord { uint64_t bid_share; uint64_t id_share; };

static std::vector<BidderPacket>
recv_bidders_packets(uint16_t port, uint64_t expected_n, const std::string& label,
                     const std::string& role, const ElgamalPriv& elg_priv) {
    int listener = create_listener(port);
    std::cout << "P1: waiting for " << expected_n << " " << label
              << " bidders on port " << port << "..." << std::endl;

    std::vector<BidderPacket> pkts;
    pkts.reserve(expected_n);

    for (uint64_t k = 0; k < expected_n; ++k) {
        int sock = accept(listener, nullptr, nullptr);
        if (sock < 0) throw std::runtime_error("accept bidder failed");

        uint64_t blob_len = recv_u64(sock);
        std::vector<uint8_t> blob(static_cast<size_t>(blob_len));
        if (blob_len) recv_bytes(sock, blob.data(), blob.size());

        auto plaintext = elgamal_decrypt(blob, elg_priv);
        auto decoded = decode_plaintext(plaintext);

        BidderPacket p;
        p.role = role;
        p.name = decoded.name;
        p.bid_share = decoded.bid_share;
        p.id_share  = decoded.id_share;
        p.r_bid     = decoded.r_bid;
        p.C_bid     = decoded.C_bid;
        p.sig       = decoded.sig;

        pkts.push_back(p);
        close(sock);
    }

    close(listener);
    return pkts;
}

static std::map<std::string, BidderRecord>
verify_packets_to_records(const std::vector<BidderPacket>& pkts,
                          const std::map<std::string, std::array<uint8_t,32>>& pubkeys) {
    std::map<std::string, BidderRecord> out;

    for (const auto& p : pkts) {
        // Pedersen verify
        bool ped_ok = pedersen_verify(p.bid_share, p.r_bid, p.C_bid);
        if (ped_ok) std::cout << "verification was successfull for share bid of : " << p.name << "\n";
        else        std::cout << "it is not successfull verification for share bid : " << p.name << "\n";

        // Signature verify (EXACT bidder.cpp format)
        bool sig_ok = false;
        auto it = pubkeys.find(p.name);
        if (it != pubkeys.end()) {
            auto msg = build_bidder_msg_exact(p.role, p.name, p.bid_share, p.id_share, p.r_bid, p.C_bid);
            sig_ok = ed25519_verify_msg(it->second, msg, p.sig);
        } else {
            sig_ok = false;
        }

        if (sig_ok) std::cout << "signature of : " << p.name << " is valid\n";
        else        std::cout << "signature of : " << p.name << " is not valid\n";

        out[p.name] = BidderRecord{p.bid_share, p.id_share};
    }

    return out;
}

static RunConfig make_run_from_bidders(DatasetKind kind, bool descending,
                                       const std::map<std::string, BidderRecord>& bidders) {
    RunConfig run;
    run.kind = kind;
    run.descending = descending;
    run.label = (kind == DatasetKind::Buyers) ? "buyer bids" : "seller asks";
    run.label += descending ? " (descending)" : " (ascending)";

    std::vector<std::string> names;
    names.reserve(bidders.size());
    for (const auto& kv : bidders) names.push_back(kv.first);
    std::sort(names.begin(), names.end());

    for (const auto& nm : names) {
        run.bid_shares.push_back(bidders.at(nm).bid_share);
        run.id_shares.push_back(bidders.at(nm).id_share);
    }
    return run;
}

// =================== args ===================
struct Args {
    bool include_buyers = false;
    bool include_sellers = false;
    uint64_t nbuyers = 0;
    uint64_t nsellers = 0;
    std::string pubkeys_path = "pubkeys.json";
    std::string elg_priv_path = "keys/p1.elg.priv";
};

static Args parse_args(int argc, char** argv) {
    Args a;
    for (int i = 1; i < argc; ++i) {
        std::string s(argv[i]);
        if (s == "--buyers") a.include_buyers = true;
        else if (s == "--sellers") a.include_sellers = true;
        else if (s == "--nbuyers") {
            if (i + 1 >= argc) throw std::invalid_argument("missing value for --nbuyers");
            a.nbuyers = std::stoull(argv[++i]);
        } else if (s == "--nsellers") {
            if (i + 1 >= argc) throw std::invalid_argument("missing value for --nsellers");
            a.nsellers = std::stoull(argv[++i]);
        } else if (s == "--pubkeys") {
            if (i + 1 >= argc) throw std::invalid_argument("missing value for --pubkeys");
            a.pubkeys_path = argv[++i];
        } else if (s == "--elg-priv") {
            if (i + 1 >= argc) throw std::invalid_argument("missing value for --elg-priv");
            a.elg_priv_path = argv[++i];
        } else {
            throw std::invalid_argument("Unknown argument: " + s);
        }
    }
    if (!a.include_buyers && !a.include_sellers) a.include_buyers = true;
    return a;
}

} // namespace

int main(int argc, char** argv) {
    try {
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);

        Args args = parse_args(argc, argv);
        ElgamalPriv elg_priv = load_elgamal_priv(args.elg_priv_path);

        // ---- receive bidder packets FIRST (no pubkeys read yet) ----
        std::vector<BidderPacket> buyer_pkts, seller_pkts;

        if (args.include_buyers) {
            if (args.nbuyers == 0) throw std::runtime_error("P1: --nbuyers must be > 0 when --buyers set");
            buyer_pkts = recv_bidders_packets(7001, args.nbuyers, "buyer", "buyer", elg_priv);
        }
        if (args.include_sellers) {
            if (args.nsellers == 0) throw std::runtime_error("P1: --nsellers must be > 0 when --sellers set");
            seller_pkts = recv_bidders_packets(7003, args.nsellers, "seller", "seller", elg_priv);
        }

        // ---- NOW read pubkeys.json (as requested) ----
        auto pubkeys = load_pubkeys_json(args.pubkeys_path);

        // ---- verify pkts -> bidder records ----
        std::vector<RunConfig> runs;
        if (args.include_buyers) {
            auto buyers = verify_packets_to_records(buyer_pkts, pubkeys);
            runs.push_back(make_run_from_bidders(DatasetKind::Buyers, /*descending=*/true, buyers));
        }
        if (args.include_sellers) {
            auto sellers = verify_packets_to_records(seller_pkts, pubkeys);
            runs.push_back(make_run_from_bidders(DatasetKind::Sellers, /*descending=*/false, sellers));
        }
        if (runs.empty()) throw std::runtime_error("No datasets selected for sorting");

        // ---- connect to P0 ----
        int sock_p0 = socket(AF_INET, SOCK_STREAM, 0);
        if (sock_p0 < 0) throw std::runtime_error("socket creation failed");

        sockaddr_in addr_p0{};
        addr_p0.sin_family = AF_INET;
        addr_p0.sin_port = htons(6000);
        addr_p0.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

        if (connect(sock_p0, reinterpret_cast<sockaddr*>(&addr_p0), sizeof(addr_p0)) < 0) {
            throw std::runtime_error("connect to P0 failed");
        }
        std::cout << "P1: connected to P0\n";

        // ---- accept P2 ----
        int listener_p2 = create_listener(6002);
        std::cout << "P1: waiting for P2...\n";
        int sock_p2 = accept(listener_p2, nullptr, nullptr);
        if (sock_p2 < 0) throw std::runtime_error("accept P2 failed");
        std::cout << "P1: P2 connected\n";

        uint64_t dataset_count = recv_u64(sock_p0);
        if (dataset_count != runs.size()) throw std::runtime_error("P1 dataset count mismatch with P0");

        // ---- sorting + reconstruction (IDs only) ----
        std::optional<SortedResult> buyer_result;
        std::optional<SortedResult> seller_result;

        for (size_t run_idx = 0; run_idx < runs.size(); ++run_idx) {
            const RunConfig& run = runs[run_idx];

            std::vector<uint64_t> bid_shares = run.bid_shares;
            std::vector<uint64_t> id_shares  = run.id_shares;
            uint64_t n = bid_shares.size();

            uint64_t dataset_kind_wire = recv_u64(sock_p0);
            uint64_t n_wire = recv_u64(sock_p0);
            uint64_t descending_flag = recv_u64(sock_p0);
            bool descending_wire = descending_flag != 0;

            if (dataset_kind_wire != static_cast<uint64_t>(run.kind))
                throw std::runtime_error("P1 dataset ordering mismatch with P0");
            if (n_wire != n || n_wire != id_shares.size())
                throw std::runtime_error("P1 received unexpected bid count for dataset");
            if (descending_wire != run.descending)
                throw std::runtime_error("P1 mode mismatch with P0");

            std::vector<uint64_t> a_bid_share(n), c_bid_share(n);
            std::vector<uint64_t> a_id_share(n),  c_id_share(n);
            std::vector<uint64_t> b_share(n * n), w_share(n * n);

            recv_u64_vector(sock_p2, a_bid_share);
            recv_u64_vector(sock_p2, c_bid_share);
            recv_u64_vector(sock_p2, a_id_share);
            recv_u64_vector(sock_p2, c_id_share);
            recv_u64_vector(sock_p2, b_share);
            recv_u64_vector(sock_p2, w_share);

            // exchange e_bid
            std::vector<uint64_t> e_bid_local(n);
            for (uint64_t i = 0; i < n; ++i) e_bid_local[i] = sub_wrap(bid_shares[i], a_bid_share[i]);
            std::vector<uint64_t> e_bid_peer(n);
            recv_u64_vector(sock_p0, e_bid_peer);
            send_u64_vector(sock_p0, e_bid_local);
            std::vector<uint64_t> e_bid_total(n);
            for (uint64_t i = 0; i < n; ++i) e_bid_total[i] = add_wrap(e_bid_local[i], e_bid_peer[i]);

            // exchange e_id
            std::vector<uint64_t> e_id_local(n);
            for (uint64_t i = 0; i < n; ++i) e_id_local[i] = sub_wrap(id_shares[i], a_id_share[i]);
            std::vector<uint64_t> e_id_peer(n);
            recv_u64_vector(sock_p0, e_id_peer);
            send_u64_vector(sock_p0, e_id_local);
            std::vector<uint64_t> e_id_total(n);
            for (uint64_t i = 0; i < n; ++i) e_id_total[i] = add_wrap(e_id_local[i], e_id_peer[i]);

            // exchange f
            std::vector<uint64_t> f_local(n * n);
            for (uint64_t idx = 0; idx < n * n; ++idx) f_local[idx] = sub_wrap(w_share[idx], b_share[idx]);
            std::vector<uint64_t> f_peer(n * n);
            recv_u64_vector(sock_p0, f_peer);
            send_u64_vector(sock_p0, f_local);
            std::vector<uint64_t> f_total(n * n);
            for (uint64_t idx = 0; idx < n * n; ++idx) f_total[idx] = add_wrap(f_local[idx], f_peer[idx]);

            // P1 uses include_public_term=false
            bid_shares = apply_shuffle_masks(c_bid_share, a_bid_share, b_share, e_bid_total, f_total, n, false);
            id_shares  = apply_shuffle_masks(c_id_share,  a_id_share,  b_share, e_id_total,  f_total, n, false);

            // bubble sort
            const size_t comparisons = n * (n - 1) / 2;
            const auto schedule = build_bubble_schedule(n);

            uint64_t total_triples = recv_u64(sock_p2);
            if (total_triples != comparisons * 5) throw std::runtime_error("P1 triple count mismatch");

            std::vector<CompareTriples> triples(comparisons);
            std::vector<uint64_t> triple_buffer(total_triples * 3);
            recv_u64_vector(sock_p2, triple_buffer);

            size_t cur = 0;
            for (size_t i = 0; i < comparisons; ++i) {
                auto& t = triples[i];
                t.t2.a = triple_buffer[cur++]; t.t2.b = triple_buffer[cur++]; t.t2.c = triple_buffer[cur++];
                t.bid_f_y_minus_x.a = triple_buffer[cur++]; t.bid_f_y_minus_x.b = triple_buffer[cur++]; t.bid_f_y_minus_x.c = triple_buffer[cur++];
                t.bid_f_x_minus_y.a = triple_buffer[cur++]; t.bid_f_x_minus_y.b = triple_buffer[cur++]; t.bid_f_x_minus_y.c = triple_buffer[cur++];
                t.id_f_y_minus_x.a  = triple_buffer[cur++]; t.id_f_y_minus_x.b  = triple_buffer[cur++]; t.id_f_y_minus_x.c  = triple_buffer[cur++];
                t.id_f_x_minus_y.a  = triple_buffer[cur++]; t.id_f_x_minus_y.b  = triple_buffer[cur++]; t.id_f_x_minus_y.c  = triple_buffer[cur++];
            }

            size_t compare_idx = 0;
            for (const auto& cmp : schedule) {
                uint64_t i = cmp.first;
                uint64_t j = cmp.second;
                CompareTriples& triple = triples[compare_idx++];

                uint64_t diff_share = sub_wrap(bid_shares[i], bid_shares[j]);

                uint64_t r_share = (random_mask31() << 1);
                uint64_t d_local_t2 = sub_wrap(diff_share, triple.t2.a);
                uint64_t e_local_t2 = sub_wrap(r_share, triple.t2.b);

                uint64_t d_peer_t2 = 0, e_peer_t2 = 0;
                recv_u64_pair(sock_p0, d_peer_t2, e_peer_t2);
                send_u64_pair(sock_p0, d_local_t2, e_local_t2);

                uint64_t d_t2 = add_wrap(d_local_t2, d_peer_t2);
                uint64_t e_t2 = add_wrap(e_local_t2, e_peer_t2);

                uint64_t t2_share = triple.t2.c;
                t2_share = add_wrap(t2_share, mul_wrap(d_t2, triple.t2.b));
                t2_share = add_wrap(t2_share, mul_wrap(e_t2, triple.t2.a));
                // no d*e on P1 side (matches your previous P1)

                send_u64(sock_p2, t2_share);
                uint64_t swap_flag_share = recv_u64(sock_p2);

                // bid swap
                uint64_t y_minus_x = sub_wrap(bid_shares[j], bid_shares[i]);

                uint64_t d_local_fyx = sub_wrap(swap_flag_share, triple.bid_f_y_minus_x.a);
                uint64_t e_local_fyx = sub_wrap(y_minus_x, triple.bid_f_y_minus_x.b);

                uint64_t d_peer_fyx = 0, e_peer_fyx = 0;
                recv_u64_pair(sock_p0, d_peer_fyx, e_peer_fyx);
                send_u64_pair(sock_p0, d_local_fyx, e_local_fyx);

                uint64_t d_fyx = add_wrap(d_local_fyx, d_peer_fyx);
                uint64_t e_fyx = add_wrap(e_local_fyx, e_peer_fyx);

                uint64_t product_fyx = triple.bid_f_y_minus_x.c;
                product_fyx = add_wrap(product_fyx, mul_wrap(d_fyx, triple.bid_f_y_minus_x.b));
                product_fyx = add_wrap(product_fyx, mul_wrap(e_fyx, triple.bid_f_y_minus_x.a));

                uint64_t x_minus_y = diff_share;

                uint64_t d_local_fxy = sub_wrap(swap_flag_share, triple.bid_f_x_minus_y.a);
                uint64_t e_local_fxy = sub_wrap(x_minus_y, triple.bid_f_x_minus_y.b);

                uint64_t d_peer_fxy = 0, e_peer_fxy = 0;
                recv_u64_pair(sock_p0, d_peer_fxy, e_peer_fxy);
                send_u64_pair(sock_p0, d_local_fxy, e_local_fxy);

                uint64_t d_fxy = add_wrap(d_local_fxy, d_peer_fxy);
                uint64_t e_fxy = add_wrap(e_local_fxy, e_peer_fxy);

                uint64_t product_fxy = triple.bid_f_x_minus_y.c;
                product_fxy = add_wrap(product_fxy, mul_wrap(d_fxy, triple.bid_f_x_minus_y.b));
                product_fxy = add_wrap(product_fxy, mul_wrap(e_fxy, triple.bid_f_x_minus_y.a));

                bid_shares[i] = add_wrap(bid_shares[i], product_fyx);
                bid_shares[j] = add_wrap(bid_shares[j], product_fxy);

                // ID swap
                uint64_t id_y_minus_x = sub_wrap(id_shares[j], id_shares[i]);

                uint64_t d_local_id_fyx = sub_wrap(swap_flag_share, triple.id_f_y_minus_x.a);
                uint64_t e_local_id_fyx = sub_wrap(id_y_minus_x, triple.id_f_y_minus_x.b);

                uint64_t d_peer_id_fyx = 0, e_peer_id_fyx = 0;
                recv_u64_pair(sock_p0, d_peer_id_fyx, e_peer_id_fyx);
                send_u64_pair(sock_p0, d_local_id_fyx, e_local_id_fyx);

                uint64_t d_id_fyx = add_wrap(d_local_id_fyx, d_peer_id_fyx);
                uint64_t e_id_fyx = add_wrap(e_local_id_fyx, e_peer_id_fyx);

                uint64_t product_id_fyx = triple.id_f_y_minus_x.c;
                product_id_fyx = add_wrap(product_id_fyx, mul_wrap(d_id_fyx, triple.id_f_y_minus_x.b));
                product_id_fyx = add_wrap(product_id_fyx, mul_wrap(e_id_fyx, triple.id_f_y_minus_x.a));

                uint64_t id_x_minus_y = sub_wrap(id_shares[i], id_shares[j]);

                uint64_t d_local_id_fxy = sub_wrap(swap_flag_share, triple.id_f_x_minus_y.a);
                uint64_t e_local_id_fxy = sub_wrap(id_x_minus_y, triple.id_f_x_minus_y.b);

                uint64_t d_peer_id_fxy = 0, e_peer_id_fxy = 0;
                recv_u64_pair(sock_p0, d_peer_id_fxy, e_peer_id_fxy);
                send_u64_pair(sock_p0, d_local_id_fxy, e_local_id_fxy);

                uint64_t d_id_fxy = add_wrap(d_local_id_fxy, d_peer_id_fxy);
                uint64_t e_id_fxy = add_wrap(e_local_id_fxy, e_peer_id_fxy);

                uint64_t product_id_fxy = triple.id_f_x_minus_y.c;
                product_id_fxy = add_wrap(product_id_fxy, mul_wrap(d_id_fxy, triple.id_f_x_minus_y.b));
                product_id_fxy = add_wrap(product_id_fxy, mul_wrap(e_id_fxy, triple.id_f_x_minus_y.a));

                id_shares[i] = add_wrap(id_shares[i], product_id_fyx);
                id_shares[j] = add_wrap(id_shares[j], product_id_fxy);
            }

            // reconstruct: receive peer shares from P0, then send ours
            std::vector<uint64_t> peer_bid(n), peer_id(n);
            recv_u64_vector(sock_p0, peer_bid);
            recv_u64_vector(sock_p0, peer_id);

            send_u64_vector(sock_p0, bid_shares);
            send_u64_vector(sock_p0, id_shares);

            std::vector<int64_t> id_totals(n);
            for (uint64_t i = 0; i < n; ++i)
                id_totals[i] = to_signed(add_wrap(peer_id[i], id_shares[i]));

            SortedResult res;
            res.run = run;
            res.bid_shares = bid_shares;
            res.id_shares  = id_shares;
            res.peer_bid_shares = peer_bid;
            res.peer_id_shares  = peer_id;
            res.id_totals = id_totals;

            if (run.kind == DatasetKind::Buyers) buyer_result = res;
            else seller_result = res;
        }

        // ---- clearing stage ----
        uint64_t clearing_flag = recv_u64(sock_p0);
        send_u64(sock_p2, clearing_flag);

        if (clearing_flag) {
            const auto& buyers  = buyer_result.value();
            const auto& sellers = seller_result.value();

            uint64_t buyer_count  = recv_u64(sock_p0);
            uint64_t seller_count = recv_u64(sock_p0);

            if (buyer_count != buyers.bid_shares.size() || seller_count != sellers.bid_shares.size())
                throw std::runtime_error("P1 clearing sizes mismatch");

            uint64_t total_triples = recv_u64(sock_p2);
            uint64_t clearing_pairs = std::min(buyer_count, seller_count);
            if (total_triples != clearing_pairs * 6)
                throw std::runtime_error("P1 clearing triple count mismatch");

            std::vector<uint64_t> triple_buffer(total_triples * 3);
            recv_u64_vector(sock_p2, triple_buffer);

            std::vector<ClearingTriples> clearing_triples(clearing_pairs);
            size_t cur2 = 0;
            for (uint64_t k = 0; k < clearing_pairs; ++k) {
                auto& t = clearing_triples[k];
                t.cond1_t2.a = triple_buffer[cur2++]; t.cond1_t2.b = triple_buffer[cur2++]; t.cond1_t2.c = triple_buffer[cur2++];
                t.ge_forward_t2.a = triple_buffer[cur2++]; t.ge_forward_t2.b = triple_buffer[cur2++]; t.ge_forward_t2.c = triple_buffer[cur2++];
                t.ge_reverse_t2.a = triple_buffer[cur2++]; t.ge_reverse_t2.b = triple_buffer[cur2++]; t.ge_reverse_t2.c = triple_buffer[cur2++];
                t.eq_and.a = triple_buffer[cur2++]; t.eq_and.b = triple_buffer[cur2++]; t.eq_and.c = triple_buffer[cur2++];
                t.final_and.a = triple_buffer[cur2++]; t.final_and.b = triple_buffer[cur2++]; t.final_and.c = triple_buffer[cur2++];
                t.k_update.a = triple_buffer[cur2++]; t.k_update.b = triple_buffer[cur2++]; t.k_update.c = triple_buffer[cur2++];
            }

            const uint64_t one_share = 0; // P0 has 1
            uint64_t k_share = 0;

            auto run_compare = [&](uint64_t lhs_share, uint64_t rhs_share, const BeaverShare& triple) {
                uint64_t diff_share = sub_wrap(lhs_share, rhs_share);
                uint64_t r_share = (random_mask31() << 1);

                uint64_t d_self = sub_wrap(diff_share, triple.a);
                uint64_t e_self = sub_wrap(r_share, triple.b);

                uint64_t d_peer = 0, e_peer = 0;
                recv_u64_pair(sock_p0, d_peer, e_peer);
                send_u64_pair(sock_p0, d_self, e_self);

                uint64_t d = add_wrap(d_self, d_peer);
                uint64_t e = add_wrap(e_self, e_peer);

                uint64_t product = triple.c;
                product = add_wrap(product, mul_wrap(d, triple.b));
                product = add_wrap(product, mul_wrap(e, triple.a));
                send_u64(sock_p2, product);

                return recv_u64(sock_p2);
            };

            auto beaver_product = [&](uint64_t x_share, uint64_t y_share, const BeaverShare& triple) {
                uint64_t d_self = sub_wrap(x_share, triple.a);
                uint64_t e_self = sub_wrap(y_share, triple.b);

                uint64_t d_peer = 0, e_peer = 0;
                recv_u64_pair(sock_p0, d_peer, e_peer);
                send_u64_pair(sock_p0, d_self, e_self);

                uint64_t d = add_wrap(d_self, d_peer);
                uint64_t e = add_wrap(e_self, e_peer);

                uint64_t product = triple.c;
                product = add_wrap(product, mul_wrap(d, triple.b));
                product = add_wrap(product, mul_wrap(e, triple.a));
                return product;
            };

            for (uint64_t k = 0; k < clearing_pairs; ++k) {
                const auto& t = clearing_triples[k];

                uint64_t ge_bid_vs_ask = run_compare(buyers.bid_shares[k], sellers.bid_shares[k], t.cond1_t2);

                uint64_t neq_flag = one_share;
                if (k > 0) {
                    uint64_t ge_forward = run_compare(buyers.bid_shares[k], buyers.bid_shares[k - 1], t.ge_forward_t2);
                    uint64_t ge_reverse = run_compare(buyers.bid_shares[k - 1], buyers.bid_shares[k], t.ge_reverse_t2);
                    uint64_t eq_share = beaver_product(ge_forward, ge_reverse, t.eq_and);
                    neq_flag = sub_wrap(one_share, eq_share);
                }

                uint64_t final_flag = beaver_product(ge_bid_vs_ask, neq_flag, t.final_and);

                uint64_t delta = sub_wrap(static_cast<uint64_t>(0), k_share);
                uint64_t update = beaver_product(final_flag, delta, t.k_update);
                k_share = add_wrap(k_share, update);
            }

            uint64_t k_peer = recv_u64(sock_p0);
            send_u64(sock_p0, k_share);
            uint64_t k_total = add_wrap(k_share, k_peer);

            if (k_total == 0 || k_total > clearing_pairs) {
                std::cout << "P1: clearing stage found no valid trades\n";
            } else {
                uint64_t winner_count = k_total - 1;

                uint64_t idx = k_total - 1;
                uint64_t Pb = add_wrap(buyers.bid_shares[idx], buyers.peer_bid_shares[idx]);
                uint64_t Ps = add_wrap(sellers.bid_shares[idx], sellers.peer_bid_shares[idx]);

                std::cout << "P1: clearing index K=" << k_total << "\n";
                std::cout << "P1: buyer clearing price Pb=" << Pb << "\n";
                std::cout << "P1: seller clearing price Ps=" << Ps << "\n";

                std::cout << "P1: winning buyers (IDs):\n";
                for (uint64_t i = 0; i < winner_count; ++i)
                    std::cout << "  buyer " << buyers.id_totals[i] << "\n";

                std::cout << "P1: winning sellers (IDs):\n";
                for (uint64_t i = 0; i < winner_count; ++i)
                    std::cout << "  seller " << sellers.id_totals[i] << "\n";
            }
        }

        close(sock_p2);
        close(listener_p2);
        close(sock_p0);
        return 0;

    } catch (const std::exception& ex) {
        std::cerr << "P1 error: " << ex.what() << "\n";
        return 1;
    }
}