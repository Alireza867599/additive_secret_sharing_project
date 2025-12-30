// p0.cpp (UPDATED: bidder signature verify + Pedersen verify + privacy-preserving prints)
//
// Compatible with bidder.cpp message:
//   name(string), bid_share(u64), id_share(u64), r_bid(u64),
//   C_bid(33 compressed), sig(64 Ed25519)
//
// Signature message (MUST match bidder.cpp):
//   "BIDMSGv1" || len(role)||role || len(name)||name || bid_share || id_share || r_bid || C_bid
// with u64 in big-endian.
//
// Buyer port: 7000
// Seller port: 7002
//
// Build:
//   g++ -O2 -std=c++17 p0.cpp -o p0 -lcrypto

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <cctype>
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

#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>   // Ed25519
#include <openssl/obj_mac.h>
#include <openssl/sha.h>

namespace {

static std::vector<uint8_t> read_file_bytes_hex(const std::string& path);

// -------------------- basic wrap arithmetic --------------------
uint64_t add_wrap(uint64_t a, uint64_t b) { return a + b; }
uint64_t sub_wrap(uint64_t a, uint64_t b) { return a - b; }

uint64_t mul_wrap(uint64_t a, uint64_t b) {
    return static_cast<uint64_t>(static_cast<unsigned __int128>(a) * b);
}

// -------------------- randomness helpers --------------------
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

// -------------------- networking send/recv --------------------
void send_all(int fd, const void* data, size_t len) {
    const uint8_t* ptr = static_cast<const uint8_t*>(data);
    while (len > 0) {
        ssize_t sent = send(fd, ptr, len, 0);
        if (sent <= 0) throw std::runtime_error("send failed");
        ptr += sent;
        len -= static_cast<size_t>(sent);
    }
}

void recv_all(int fd, void* data, size_t len) {
    uint8_t* ptr = static_cast<uint8_t*>(data);
    while (len > 0) {
        ssize_t got = recv(fd, ptr, len, MSG_WAITALL);
        if (got <= 0) throw std::runtime_error("recv failed");
        ptr += got;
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
    uint64_t buffer[2] = {htobe64(first), htobe64(second)};
    send_all(fd, buffer, sizeof(buffer));
}

void recv_u64_pair(int fd, uint64_t& first, uint64_t& second) {
    uint64_t buffer[2];
    recv_all(fd, buffer, sizeof(buffer));
    first = be64toh(buffer[0]);
    second = be64toh(buffer[1]);
}

void send_u64_vector(int fd, const std::vector<uint64_t>& values) {
    if (values.empty()) return;
    std::vector<uint64_t> buffer(values.size());
    for (size_t i = 0; i < values.size(); ++i) buffer[i] = htobe64(values[i]);
    send_all(fd, buffer.data(), buffer.size() * sizeof(uint64_t));
}

void recv_u64_vector(int fd, std::vector<uint64_t>& values) {
    if (values.empty()) return;
    std::vector<uint64_t> buffer(values.size());
    recv_all(fd, buffer.data(), buffer.size() * sizeof(uint64_t));
    for (size_t i = 0; i < values.size(); ++i) values[i] = be64toh(buffer[i]);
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
    if (bind(fd, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0) {
        throw std::runtime_error("bind failed");
    }
    if (listen(fd, 128) < 0) throw std::runtime_error("listen failed");
    return fd;
}

// -------------------- string helpers --------------------
std::string recv_string(int fd) {
    uint64_t n = recv_u64(fd);
    std::string s;
    s.resize(static_cast<size_t>(n));
    if (n) recv_all(fd, s.data(), static_cast<size_t>(n));
    return s;
}

void recv_bytes(int fd, uint8_t* out, size_t n) { recv_all(fd, out, n); }

// =============================================================
// Pedersen commitments C = s*G + r*H over secp256k1
// H = SHA256("PEDERSEN_H_V1") mod order * G
// =============================================================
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

static void pedersen_commit(uint64_t share, uint64_t r,
                            std::array<uint8_t, 33>& out_compressed) {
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

static bool pedersen_verify(uint64_t share, uint64_t r,
                            const std::array<uint8_t, 33>& C_recv) {
    auto& ctx = pedersen();
    EC_POINT* tmp = EC_POINT_new(ctx.group);
    if (!tmp) throw std::runtime_error("EC_POINT_new failed");

    bool parse_ok = (EC_POINT_oct2point(ctx.group, tmp, C_recv.data(), C_recv.size(), ctx.bn_ctx) == 1);
    EC_POINT_free(tmp);
    if (!parse_ok) return false;

    std::array<uint8_t, 33> C_exp{};
    pedersen_commit(share, r, C_exp);
    return (C_exp == C_recv);
}

// =============================================================
// ElGamal encryption (ECIES-style over secp256k1) decryption
// =============================================================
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

// =============================================================
// Ed25519 signature verification: pubkeys.json loader + exact message builder
// =============================================================
static int hexval(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return 10 + (c - 'a');
    if ('A' <= c && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static std::vector<uint8_t> hex_to_bytes(const std::string& hex) {
    std::string h;
    h.reserve(hex.size());
    for (char c : hex) if (!std::isspace(static_cast<unsigned char>(c))) h.push_back(c);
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

static std::vector<uint8_t> read_file_bytes_hex(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open hex file: " + path);
    std::string hex((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    return hex_to_bytes(hex);
}

// Tiny JSON extractor: reads quoted strings "key" "value" pairs.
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
            if (c == '\\') {
                if (j < s.size()) val.push_back(s[j++]);
                continue;
            }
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
        if (bytes.size() != 32)
            throw std::runtime_error("pubkey for " + name + " must be 32 bytes (64 hex chars)");
        std::array<uint8_t, 32> pk{};
        std::memcpy(pk.data(), bytes.data(), 32);
        out[name] = pk;
    }

    if (out.empty()) throw std::runtime_error("pubkeys.json parsed empty (format issue?)");
    return out;
}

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

// EXACT same format as bidder.cpp build_to_sign(...)
static std::vector<uint8_t>
build_bidder_message_exact(const std::string& role,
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

static bool ed25519_verify_msg(const std::array<uint8_t, 32>& pubkey,
                               const std::vector<uint8_t>& msg,
                               const std::array<uint8_t, 64>& sig) {
    EVP_PKEY* pkey = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, nullptr,
                                                 pubkey.data(), pubkey.size());
    if (!pkey) return false;

    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    if (!ctx) { EVP_PKEY_free(pkey); return false; }

    bool ok = false;
    if (EVP_DigestVerifyInit(ctx, nullptr, nullptr, nullptr, pkey) == 1) {
        ok = (EVP_DigestVerify(ctx,
                               sig.data(), sig.size(),
                               msg.data(), msg.size()) == 1);
    }

    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(pkey);
    return ok;
}

// -------------------- shuffle/sort helpers --------------------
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

// -------------------- data structs --------------------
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

// PRIVACY: no bid_totals here
struct SortedResult {
    RunConfig run;

    std::vector<uint64_t> bid_shares;       // P0 final shares
    std::vector<uint64_t> peer_bid_shares;  // P1 final shares (kept as shares only)

    std::vector<uint64_t> id_shares;        // P0 final shares
    std::vector<int64_t>  id_totals;        // reconstructed IDs (allowed for output)
};

int64_t to_signed(uint64_t v) { return static_cast<int64_t>(v); }

// -------------------- bidder intake with signature+pedersen verification --------------------
struct BidderWire {
    std::string role; // "buyer" or "seller" (known by port)
    std::string name;
    uint64_t bid_share;
    uint64_t id_share;
    uint64_t r_bid;
    std::array<uint8_t,33> C_bid;
    std::array<uint8_t,64> sig;
};

struct BidderRecord { uint64_t bid_share; uint64_t id_share; };

static std::map<std::string, BidderRecord>
recv_bidders_store_then_verify(uint16_t port, uint64_t expected_n,
                               const std::string& role,
                               const std::string& group_label,
                               const std::string& pubkeys_path,
                               const ElgamalPriv& elg_priv)
{
    int listener = create_listener(port);
    std::cout << "P0: waiting for " << expected_n << " " << group_label
              << " bidders on port " << port << "...\n";

    std::vector<BidderWire> wires;
    wires.reserve(expected_n);

    // 1) receive all bidder messages first
    for (uint64_t k = 0; k < expected_n; ++k) {
        int sock = accept(listener, nullptr, nullptr);
        if (sock < 0) throw std::runtime_error("accept bidder failed");

        uint64_t blob_len = recv_u64(sock);
        std::vector<uint8_t> blob(static_cast<size_t>(blob_len));
        if (blob_len) recv_bytes(sock, blob.data(), blob.size());

        auto plaintext = elgamal_decrypt(blob, elg_priv);
        auto decoded = decode_plaintext(plaintext);

        BidderWire w;
        w.role = role;
        w.name = decoded.name;
        w.bid_share = decoded.bid_share;
        w.id_share  = decoded.id_share;
        w.r_bid     = decoded.r_bid;
        w.C_bid     = decoded.C_bid;
        w.sig       = decoded.sig;

        close(sock);
        wires.push_back(w);
    }
    close(listener);

    // 2) load pubkeys AFTER receiving (avoids early "cannot open pubkeys.json")
    auto pubkeys = load_pubkeys_json(pubkeys_path);

    // 3) verify pedersen + signature; build output
    std::map<std::string, BidderRecord> out;

    for (const auto& w : wires) {
        bool ped_ok = pedersen_verify(w.bid_share, w.r_bid, w.C_bid);
        if (ped_ok)
            std::cout << "P0: Pedersen commitment valid for bid share of : " << w.name << "\n";
        else
            std::cout << "P0: Pedersen commitment INVALID for bid share of : " << w.name << "\n";

        bool sig_ok = false;
        auto it = pubkeys.find(w.name);
        if (it != pubkeys.end()) {
            auto msg = build_bidder_message_exact(
                w.role, w.name, w.bid_share, w.id_share, w.r_bid, w.C_bid
            );
            sig_ok = ed25519_verify_msg(it->second, msg, w.sig);
        } else {
            sig_ok = false;
        }

        if (sig_ok)
            std::cout << "signature of : " << w.name << " is valid\n";
        else
            std::cout << "signature of : " << w.name << " is not valid\n";

        out[w.name] = BidderRecord{w.bid_share, w.id_share};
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

    run.bid_shares.reserve(names.size());
    run.id_shares.reserve(names.size());
    for (const auto& nm : names) {
        run.bid_shares.push_back(bidders.at(nm).bid_share);
        run.id_shares.push_back(bidders.at(nm).id_share);
    }
    return run;
}

// -------------------- args --------------------
struct Args {
    bool include_buyers = false;
    bool include_sellers = false;
    uint64_t nbuyers = 0;
    uint64_t nsellers = 0;
    std::string pubkeys_path = "pubkeys.json";
    std::string elg_priv_path = "keys/p0.elg.priv";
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

        std::vector<RunConfig> runs;

        // P0 bidder intake ports: buyers 7000, sellers 7002
        if (args.include_buyers) {
            if (args.nbuyers == 0) throw std::runtime_error("P0: --nbuyers must be > 0 when --buyers is set");
            auto buyers = recv_bidders_store_then_verify(7000, args.nbuyers, "buyer", "buyer", args.pubkeys_path, elg_priv);
            runs.push_back(make_run_from_bidders(DatasetKind::Buyers, /*descending=*/true, buyers));
        }
        if (args.include_sellers) {
            if (args.nsellers == 0) throw std::runtime_error("P0: --nsellers must be > 0 when --sellers is set");
            auto sellers = recv_bidders_store_then_verify(7002, args.nsellers, "seller", "seller", args.pubkeys_path, elg_priv);
            runs.push_back(make_run_from_bidders(DatasetKind::Sellers, /*descending=*/false, sellers));
        }

        if (runs.empty()) throw std::runtime_error("No datasets selected for sorting");

        // connect with P1/P2
        int listener_p1 = create_listener(6000);
        std::cout << "P0: waiting for P1...\n";
        int sock_p1 = accept(listener_p1, nullptr, nullptr);
        if (sock_p1 < 0) throw std::runtime_error("accept P1 failed");
        std::cout << "P0: P1 connected\n";

        int listener_p2 = create_listener(6001);
        std::cout << "P0: waiting for P2...\n";
        int sock_p2 = accept(listener_p2, nullptr, nullptr);
        if (sock_p2 < 0) throw std::runtime_error("accept P2 failed");
        std::cout << "P0: P2 connected\n";

        send_u64(sock_p1, static_cast<uint64_t>(runs.size()));
        send_u64(sock_p2, static_cast<uint64_t>(runs.size()));

        std::optional<SortedResult> buyer_result;
        std::optional<SortedResult> seller_result;

        for (const RunConfig& run : runs) {
            std::vector<uint64_t> bid_shares = run.bid_shares;
            std::vector<uint64_t> id_shares  = run.id_shares;
            const uint64_t n = bid_shares.size();
            if (id_shares.size() != n) throw std::runtime_error("bid and ID share vectors differ in length");

            send_u64(sock_p1, static_cast<uint64_t>(run.kind));
            send_u64(sock_p1, n);
            send_u64(sock_p1, run.descending ? 1 : 0);

            send_u64(sock_p2, static_cast<uint64_t>(run.kind));
            send_u64(sock_p2, n);
            send_u64(sock_p2, run.descending ? 1 : 0);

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
            send_u64_vector(sock_p1, e_bid_local);
            std::vector<uint64_t> e_bid_peer(n);
            recv_u64_vector(sock_p1, e_bid_peer);
            std::vector<uint64_t> e_bid_total(n);
            for (uint64_t i = 0; i < n; ++i) e_bid_total[i] = add_wrap(e_bid_local[i], e_bid_peer[i]);

            // exchange e_id
            std::vector<uint64_t> e_id_local(n);
            for (uint64_t i = 0; i < n; ++i) e_id_local[i] = sub_wrap(id_shares[i], a_id_share[i]);
            send_u64_vector(sock_p1, e_id_local);
            std::vector<uint64_t> e_id_peer(n);
            recv_u64_vector(sock_p1, e_id_peer);
            std::vector<uint64_t> e_id_total(n);
            for (uint64_t i = 0; i < n; ++i) e_id_total[i] = add_wrap(e_id_local[i], e_id_peer[i]);

            // exchange f
            std::vector<uint64_t> f_local(n * n);
            for (uint64_t idx = 0; idx < n * n; ++idx) f_local[idx] = sub_wrap(w_share[idx], b_share[idx]);
            send_u64_vector(sock_p1, f_local);
            std::vector<uint64_t> f_peer(n * n);
            recv_u64_vector(sock_p1, f_peer);
            std::vector<uint64_t> f_total(n * n);
            for (uint64_t idx = 0; idx < n * n; ++idx) f_total[idx] = add_wrap(f_local[idx], f_peer[idx]);

            bid_shares = apply_shuffle_masks(c_bid_share, a_bid_share, b_share, e_bid_total, f_total, n, true);
            id_shares  = apply_shuffle_masks(c_id_share,  a_id_share,  b_share, e_id_total,  f_total, n, true);

            std::cout << "P0: dataset '" << run.label << "' running secure sort\n";

            const size_t comparisons = n * (n - 1) / 2;
            const auto schedule = build_bubble_schedule(n);

            uint64_t total_triples = recv_u64(sock_p2);
            if (total_triples != comparisons * 5) throw std::runtime_error("P2 triple count mismatch");

            std::vector<CompareTriples> triples(comparisons);
            std::vector<uint64_t> triple_buffer(total_triples * 3);
            recv_u64_vector(sock_p2, triple_buffer);

            size_t triple_cursor = 0;
            for (size_t i = 0; i < comparisons; ++i) {
                CompareTriples& t = triples[i];
                t.t2.a = triple_buffer[triple_cursor++]; t.t2.b = triple_buffer[triple_cursor++]; t.t2.c = triple_buffer[triple_cursor++];
                t.bid_f_y_minus_x.a = triple_buffer[triple_cursor++]; t.bid_f_y_minus_x.b = triple_buffer[triple_cursor++]; t.bid_f_y_minus_x.c = triple_buffer[triple_cursor++];
                t.bid_f_x_minus_y.a = triple_buffer[triple_cursor++]; t.bid_f_x_minus_y.b = triple_buffer[triple_cursor++]; t.bid_f_x_minus_y.c = triple_buffer[triple_cursor++];
                t.id_f_y_minus_x.a  = triple_buffer[triple_cursor++]; t.id_f_y_minus_x.b  = triple_buffer[triple_cursor++]; t.id_f_y_minus_x.c  = triple_buffer[triple_cursor++];
                t.id_f_x_minus_y.a  = triple_buffer[triple_cursor++]; t.id_f_x_minus_y.b  = triple_buffer[triple_cursor++]; t.id_f_x_minus_y.c  = triple_buffer[triple_cursor++];
            }

            size_t compare_idx = 0;
            for (const auto& cmp : schedule) {
                uint64_t i = cmp.first, j = cmp.second;
                CompareTriples& triple = triples[compare_idx++];

                uint64_t x_share = bid_shares[i];
                uint64_t y_share = bid_shares[j];
                uint64_t id_x_share = id_shares[i];
                uint64_t id_y_share = id_shares[j];

                uint64_t diff_share = sub_wrap(x_share, y_share);

                uint64_t r_share = (random_mask31() << 1) | 1ULL;
                uint64_t d_self_t2 = sub_wrap(diff_share, triple.t2.a);
                uint64_t e_self_t2 = sub_wrap(r_share, triple.t2.b);
                send_u64_pair(sock_p1, d_self_t2, e_self_t2);

                uint64_t d_peer_t2 = 0, e_peer_t2 = 0;
                recv_u64_pair(sock_p1, d_peer_t2, e_peer_t2);

                uint64_t d_t2 = add_wrap(d_self_t2, d_peer_t2);
                uint64_t e_t2 = add_wrap(e_self_t2, e_peer_t2);

                uint64_t t2_share = triple.t2.c;
                t2_share = add_wrap(t2_share, mul_wrap(d_t2, triple.t2.b));
                t2_share = add_wrap(t2_share, mul_wrap(e_t2, triple.t2.a));
                t2_share = add_wrap(t2_share, mul_wrap(d_t2, e_t2));

                send_u64(sock_p2, t2_share);
                uint64_t swap_flag_share = recv_u64(sock_p2);

                // bid swap terms
                uint64_t y_minus_x_share = sub_wrap(y_share, x_share);

                uint64_t d_self_fyx = sub_wrap(swap_flag_share, triple.bid_f_y_minus_x.a);
                uint64_t e_self_fyx = sub_wrap(y_minus_x_share, triple.bid_f_y_minus_x.b);
                send_u64_pair(sock_p1, d_self_fyx, e_self_fyx);
                uint64_t d_peer_fyx = 0, e_peer_fyx = 0;
                recv_u64_pair(sock_p1, d_peer_fyx, e_peer_fyx);
                uint64_t d_fyx = add_wrap(d_self_fyx, d_peer_fyx);
                uint64_t e_fyx = add_wrap(e_self_fyx, e_peer_fyx);

                uint64_t swap_share_y_minus_x = triple.bid_f_y_minus_x.c;
                swap_share_y_minus_x = add_wrap(swap_share_y_minus_x, mul_wrap(d_fyx, triple.bid_f_y_minus_x.b));
                swap_share_y_minus_x = add_wrap(swap_share_y_minus_x, mul_wrap(e_fyx, triple.bid_f_y_minus_x.a));
                swap_share_y_minus_x = add_wrap(swap_share_y_minus_x, mul_wrap(d_fyx, e_fyx));

                uint64_t x_minus_y_share = diff_share;
                uint64_t d_self_fxy = sub_wrap(swap_flag_share, triple.bid_f_x_minus_y.a);
                uint64_t e_self_fxy = sub_wrap(x_minus_y_share, triple.bid_f_x_minus_y.b);
                send_u64_pair(sock_p1, d_self_fxy, e_self_fxy);
                uint64_t d_peer_fxy = 0, e_peer_fxy = 0;
                recv_u64_pair(sock_p1, d_peer_fxy, e_peer_fxy);
                uint64_t d_fxy = add_wrap(d_self_fxy, d_peer_fxy);
                uint64_t e_fxy = add_wrap(e_self_fxy, e_peer_fxy);

                uint64_t swap_share_x_minus_y = triple.bid_f_x_minus_y.c;
                swap_share_x_minus_y = add_wrap(swap_share_x_minus_y, mul_wrap(d_fxy, triple.bid_f_x_minus_y.b));
                swap_share_x_minus_y = add_wrap(swap_share_x_minus_y, mul_wrap(e_fxy, triple.bid_f_x_minus_y.a));
                swap_share_x_minus_y = add_wrap(swap_share_x_minus_y, mul_wrap(d_fxy, e_fxy));

                bid_shares[i] = add_wrap(x_share, swap_share_y_minus_x);
                bid_shares[j] = add_wrap(y_share, swap_share_x_minus_y);

                // ID swap terms (still swapped)
                uint64_t id_y_minus_x_share = sub_wrap(id_y_share, id_x_share);

                uint64_t d_self_id_fyx = sub_wrap(swap_flag_share, triple.id_f_y_minus_x.a);
                uint64_t e_self_id_fyx = sub_wrap(id_y_minus_x_share, triple.id_f_y_minus_x.b);
                send_u64_pair(sock_p1, d_self_id_fyx, e_self_id_fyx);
                uint64_t d_peer_id_fyx = 0, e_peer_id_fyx = 0;
                recv_u64_pair(sock_p1, d_peer_id_fyx, e_peer_id_fyx);
                uint64_t d_id_fyx = add_wrap(d_self_id_fyx, d_peer_id_fyx);
                uint64_t e_id_fyx = add_wrap(e_self_id_fyx, e_peer_id_fyx);

                uint64_t swap_id_y_minus_x = triple.id_f_y_minus_x.c;
                swap_id_y_minus_x = add_wrap(swap_id_y_minus_x, mul_wrap(d_id_fyx, triple.id_f_y_minus_x.b));
                swap_id_y_minus_x = add_wrap(swap_id_y_minus_x, mul_wrap(e_id_fyx, triple.id_f_y_minus_x.a));
                swap_id_y_minus_x = add_wrap(swap_id_y_minus_x, mul_wrap(d_id_fyx, e_id_fyx));

                uint64_t id_x_minus_y_share = sub_wrap(id_x_share, id_y_share);
                uint64_t d_self_id_fxy = sub_wrap(swap_flag_share, triple.id_f_x_minus_y.a);
                uint64_t e_self_id_fxy = sub_wrap(id_x_minus_y_share, triple.id_f_x_minus_y.b);
                send_u64_pair(sock_p1, d_self_id_fxy, e_self_id_fxy);
                uint64_t d_peer_id_fxy = 0, e_peer_id_fxy = 0;
                recv_u64_pair(sock_p1, d_peer_id_fxy, e_peer_id_fxy);
                uint64_t d_id_fxy = add_wrap(d_self_id_fxy, d_peer_id_fxy);
                uint64_t e_id_fxy = add_wrap(e_self_id_fxy, e_peer_id_fxy);

                uint64_t swap_id_x_minus_y = triple.id_f_x_minus_y.c;
                swap_id_x_minus_y = add_wrap(swap_id_x_minus_y, mul_wrap(d_id_fxy, triple.id_f_x_minus_y.b));
                swap_id_x_minus_y = add_wrap(swap_id_x_minus_y, mul_wrap(e_id_fxy, triple.id_f_x_minus_y.a));
                swap_id_x_minus_y = add_wrap(swap_id_x_minus_y, mul_wrap(d_id_fxy, e_id_fxy));

                id_shares[i] = add_wrap(id_x_share, swap_id_y_minus_x);
                id_shares[j] = add_wrap(id_y_share, swap_id_x_minus_y);
            }

            // ---- reconstruct IDs only; keep bid totals private ----
            send_u64_vector(sock_p1, bid_shares);
            send_u64_vector(sock_p1, id_shares);

            std::vector<uint64_t> peer_bid_shares(n), peer_id_shares(n);
            recv_u64_vector(sock_p1, peer_bid_shares);
            recv_u64_vector(sock_p1, peer_id_shares);

            std::vector<int64_t> id_totals(n);
            for (uint64_t i = 0; i < n; ++i) {
                id_totals[i] = to_signed(add_wrap(id_shares[i], peer_id_shares[i]));
            }

            SortedResult result;
            result.run = run;
            result.bid_shares = bid_shares;
            result.peer_bid_shares = peer_bid_shares;
            result.id_shares = id_shares;
            result.id_totals = id_totals;

            if (run.kind == DatasetKind::Buyers) buyer_result = result;
            else seller_result = result;
        }

        // -------------------- clearing stage --------------------
        bool do_clearing = buyer_result.has_value() && seller_result.has_value();
        send_u64(sock_p1, do_clearing ? 1 : 0);
        send_u64(sock_p2, do_clearing ? 1 : 0);

        if (do_clearing) {
            const auto& buyers = buyer_result.value();
            const auto& sellers = seller_result.value();
            const uint64_t buyer_count = buyers.bid_shares.size();
            const uint64_t seller_count = sellers.bid_shares.size();
            const uint64_t clearing_pairs = std::min(buyer_count, seller_count);

            send_u64(sock_p1, buyer_count);
            send_u64(sock_p1, seller_count);
            send_u64(sock_p2, buyer_count);
            send_u64(sock_p2, seller_count);

            const uint64_t total_triples = recv_u64(sock_p2);
            if (total_triples != clearing_pairs * 6) throw std::runtime_error("P0 clearing triple count mismatch");

            std::vector<uint64_t> triple_buffer(total_triples * 3);
            recv_u64_vector(sock_p2, triple_buffer);

            std::vector<ClearingTriples> clearing_triples(clearing_pairs);
            size_t cursor = 0;
            for (uint64_t k = 0; k < clearing_pairs; ++k) {
                auto& t = clearing_triples[k];
                t.cond1_t2.a = triple_buffer[cursor++]; t.cond1_t2.b = triple_buffer[cursor++]; t.cond1_t2.c = triple_buffer[cursor++];
                t.ge_forward_t2.a = triple_buffer[cursor++]; t.ge_forward_t2.b = triple_buffer[cursor++]; t.ge_forward_t2.c = triple_buffer[cursor++];
                t.ge_reverse_t2.a = triple_buffer[cursor++]; t.ge_reverse_t2.b = triple_buffer[cursor++]; t.ge_reverse_t2.c = triple_buffer[cursor++];
                t.eq_and.a = triple_buffer[cursor++]; t.eq_and.b = triple_buffer[cursor++]; t.eq_and.c = triple_buffer[cursor++];
                t.final_and.a = triple_buffer[cursor++]; t.final_and.b = triple_buffer[cursor++]; t.final_and.c = triple_buffer[cursor++];
                t.k_update.a = triple_buffer[cursor++]; t.k_update.b = triple_buffer[cursor++]; t.k_update.c = triple_buffer[cursor++];
            }

            uint64_t k_share = 0;
            const uint64_t one_share = 1;

            auto run_compare = [&](uint64_t lhs_share, uint64_t rhs_share, const BeaverShare& triple) {
                uint64_t diff_share = sub_wrap(lhs_share, rhs_share);
                uint64_t r_share = (random_mask31() << 1) | 1ULL;

                uint64_t d_self = sub_wrap(diff_share, triple.a);
                uint64_t e_self = sub_wrap(r_share, triple.b);
                send_u64_pair(sock_p1, d_self, e_self);

                uint64_t d_peer = 0, e_peer = 0;
                recv_u64_pair(sock_p1, d_peer, e_peer);

                uint64_t d = add_wrap(d_self, d_peer);
                uint64_t e = add_wrap(e_self, e_peer);

                uint64_t product = triple.c;
                product = add_wrap(product, mul_wrap(d, triple.b));
                product = add_wrap(product, mul_wrap(e, triple.a));
                product = add_wrap(product, mul_wrap(d, e));

                send_u64(sock_p2, product);
                return recv_u64(sock_p2);
            };

            auto beaver_product = [&](uint64_t x_share, uint64_t y_share, const BeaverShare& triple) {
                uint64_t d_self = sub_wrap(x_share, triple.a);
                uint64_t e_self = sub_wrap(y_share, triple.b);
                send_u64_pair(sock_p1, d_self, e_self);

                uint64_t d_peer = 0, e_peer = 0;
                recv_u64_pair(sock_p1, d_peer, e_peer);

                uint64_t d = add_wrap(d_self, d_peer);
                uint64_t e = add_wrap(e_self, e_peer);

                uint64_t product = triple.c;
                product = add_wrap(product, mul_wrap(d, triple.b));
                product = add_wrap(product, mul_wrap(e, triple.a));
                product = add_wrap(product, mul_wrap(d, e));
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

                uint64_t delta = sub_wrap(static_cast<uint64_t>(k + 1), k_share);
                uint64_t update = beaver_product(final_flag, delta, t.k_update);
                k_share = add_wrap(k_share, update);
            }

            send_u64(sock_p1, k_share);
            uint64_t k_peer = recv_u64(sock_p1);
            uint64_t k_total = add_wrap(k_share, k_peer);

            if (k_total == 0 || k_total > clearing_pairs) {
                std::cout << "P0: clearing stage found no valid trades\n";
            } else {
                uint64_t winner_count = k_total - 1;

                uint64_t idx = k_total - 1;
                uint64_t Pb = add_wrap(buyers.bid_shares[idx], buyers.peer_bid_shares[idx]);
                uint64_t Ps = add_wrap(sellers.bid_shares[idx], sellers.peer_bid_shares[idx]);

                std::cout << "P0: clearing index K=" << k_total << "\n";
                std::cout << "P0: buyer clearing price Pb=" << Pb << "\n";
                std::cout << "P0: seller clearing price Ps=" << Ps << "\n";

                std::cout << "P0: winning buyers (ID):\n";
                for (uint64_t i = 0; i < winner_count; ++i)
                    std::cout << "  buyer " << buyers.id_totals[i] << "\n";

                std::cout << "P0: winning sellers (ID):\n";
                for (uint64_t i = 0; i < winner_count; ++i)
                    std::cout << "  seller " << sellers.id_totals[i] << "\n";
            }
        }

        close(sock_p2);
        close(sock_p1);
        close(listener_p2);
        close(listener_p1);
        return 0;

    } catch (const std::exception& ex) {
        std::cerr << "P0 error: " << ex.what() << "\n";
        return 1;
    }
}

// p1.cpp : // p1.cpp (UPDATED: verify Pedersen commitments + verify Ed25519 signatures with EXACT bidder.cpp message format,
//          then do secure sorting + clearing winner determination; privacy: no bid_totals stored)
//
// Build: g++ -O2 -std=c++17 p1.cpp -o p1 -lcrypto
//
// Run example:
//   ./p1 --buyers --sellers --nbuyers 3 --nsellers 3 --pubkeys pubkeys.json
//
// Ports:
//   bidders->P1: buyers 7001, sellers 7003
//   P1<->P0:     connect to 6000
//   P2->P1:      accept 6002



// p2.cpp :
// p2.cpp  (no change needed for bidder commitment policy)



//bidder.cpp : 
// bidder.cpp (NEW: additive shares + Pedersen commit per share + Ed25519 signature)
//
// To each auctioneer (P0 or P1) we send:
//   name(string), bid_share_i(u64), id_share_i(u64), r_bid_i(u64),
//   C_bid_i(33 bytes compressed), sig_i(64 bytes Ed25519)
//
//   NEW: payload is encrypted per-auctioneer using EC ElGamal (secp256k1) + AES-256-GCM.
//   Public keys expected at:
//      P0: keys/p0.elg.pub   (33-byte compressed secp256k1 point, hex)
//      P1: keys/p1.elg.pub
//
// Buyer ports:  P0=7000, P1=7001
// Seller ports: P0=7002, P1=7003
//
// Keys:
//   - bidder private key expected at: keys/<name>.priv   (hex, 32 bytes = 64 hex chars)
//   - public keys are for auctioneers to verify (pubkeys.json on P0/P1 side)
//
// Build:
//   g++ -O2 -std=c++17 bidder.cpp -o bidder -lcrypto



