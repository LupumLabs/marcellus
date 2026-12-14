#define _POSIX_C_SOURCE 200809L

#include <lean/lean.h>

#if defined(__APPLE__) || defined(__linux__)
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

// FIPS 180-4 SHA-256, matching the Rust Bernstein codec.
enum { SHA256_BYTES = 32, SHA256_BLOCK_BYTES = 64 };

struct sha256 {
    uint32_t state[8];
    uint8_t block[SHA256_BLOCK_BYTES];
    size_t filled;
    uint64_t length;
};

static const struct sha256 initial_sha256 = {
    .state = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u,
    },
};

static const uint32_t round_constants[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u,
};

static uint32_t rotate_right(uint32_t word, unsigned int shift) {
    return (word >> shift) | (word << (32 - shift));
}

static void compress_sha256(uint32_t state[8], const uint8_t block[SHA256_BLOCK_BYTES]) {
    uint32_t words[64];
    for (size_t i = 0; i < 16; ++i) {
        const uint8_t *raw = block + 4 * i;
        words[i] = ((uint32_t)raw[0] << 24) | ((uint32_t)raw[1] << 16) |
                   ((uint32_t)raw[2] << 8) | (uint32_t)raw[3];
    }
    for (size_t i = 16; i < 64; ++i) {
        uint32_t a = words[i - 15], b = words[i - 2];
        uint32_t s0 = rotate_right(a, 7) ^ rotate_right(a, 18) ^ (a >> 3);
        uint32_t s1 = rotate_right(b, 17) ^ rotate_right(b, 19) ^ (b >> 10);
        words[i] = words[i - 16] + s0 + words[i - 7] + s1;
    }

    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (size_t i = 0; i < 64; ++i) {
        uint32_t s1 = rotate_right(e, 6) ^ rotate_right(e, 11) ^ rotate_right(e, 25);
        uint32_t choice = (e & f) ^ (~e & g);
        uint32_t t1 = h + s1 + choice + round_constants[i] + words[i];
        uint32_t s0 = rotate_right(a, 2) ^ rotate_right(a, 13) ^ rotate_right(a, 22);
        uint32_t majority = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + majority;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

static void update_sha256(struct sha256 *digest, const uint8_t *bytes, size_t length) {
    digest->length += length;
    while (length != 0) {
        size_t take = SHA256_BLOCK_BYTES - digest->filled;
        if (length < take) {
            take = length;
        }
        memcpy(digest->block + digest->filled, bytes, take);
        digest->filled += take;
        bytes += take;
        length -= take;
        if (digest->filled == SHA256_BLOCK_BYTES) {
            compress_sha256(digest->state, digest->block);
            digest->filled = 0;
        }
    }
}

static void finish_sha256(struct sha256 digest, uint8_t out[SHA256_BYTES]) {
    // The bounded reader admits at most 1 GiB, so the bit count fits in uint64_t.
    uint64_t bits = digest.length * 8;
    digest.block[digest.filled++] = 0x80;
    if (digest.filled > 56) {
        memset(digest.block + digest.filled, 0, SHA256_BLOCK_BYTES - digest.filled);
        compress_sha256(digest.state, digest.block);
        digest.filled = 0;
    }
    memset(digest.block + digest.filled, 0, 56 - digest.filled);
    for (size_t i = 0; i < 8; ++i) {
        digest.block[56 + i] = (uint8_t)(bits >> (56 - 8 * i));
    }
    compress_sha256(digest.state, digest.block);

    for (size_t i = 0; i < 8; ++i) {
        uint32_t word = digest.state[i];
        out[4 * i] = (uint8_t)(word >> 24);
        out[4 * i + 1] = (uint8_t)(word >> 16);
        out[4 * i + 2] = (uint8_t)(word >> 8);
        out[4 * i + 3] = (uint8_t)word;
    }
}

static int matches_digest(const uint8_t *bytes, size_t size, uint8_t check_trailer,
                          const uint8_t *expected) {
    if (!check_trailer && expected == NULL) {
        return 1;
    }
    struct sha256 digest = initial_sha256;
    uint8_t actual[SHA256_BYTES];
    if (check_trailer) {
        if (size < SHA256_BYTES) {
            return 0;
        }
        const uint8_t *trailer = bytes + size - SHA256_BYTES;
        update_sha256(&digest, bytes, size - SHA256_BYTES);
        // Keep the unpadded prefix state for hashing the whole file.
        finish_sha256(digest, actual);
        if (memcmp(actual, trailer, SHA256_BYTES) != 0) {
            return 0;
        }
        if (expected == NULL) {
            return 1;
        }
        update_sha256(&digest, trailer, SHA256_BYTES);
    } else {
        update_sha256(&digest, bytes, size);
    }
    finish_sha256(digest, actual);
    return memcmp(actual, expected, SHA256_BYTES) == 0;
}

static lean_obj_res replay_io_error(int code, const char *operation, b_lean_obj_arg path) {
    char reason[256];
    char suffix[sizeof(reason) + 2];
    const char *detail = strerror_r(code, reason, sizeof(reason)) == 0
        ? reason : "POSIX I/O failure";
    snprintf(suffix, sizeof(suffix), ": %s", detail);
    lean_object *explanation = lean_string_append(lean_mk_string(operation), path);
    lean_object *message = lean_mk_string(suffix);
    explanation = lean_string_append(explanation, message);
    lean_dec(message);
    return lean_io_result_mk_error(lean_mk_io_error_other_error((uint32_t)code, explanation));
}

static ssize_t read_retry(int fd, void *buffer, size_t size) {
    ssize_t received;
    do {
        received = read(fd, buffer, size);
    } while (received < 0 && errno == EINTR);
    return received;
}

static lean_obj_res read_regular_file(int fd, b_lean_obj_arg path, size_t limit, uint8_t check_trailer,
                                      const uint8_t *expected) {
    struct stat info;
    int inspected;
    do {
        inspected = fstat(fd, &info);
    } while (inspected < 0 && errno == EINTR);
    if (inspected < 0) {
        return replay_io_error(errno, "inspecting replay input ", path);
    }
    if (!S_ISREG(info.st_mode) || info.st_size < 0 || (uintmax_t)info.st_size > limit) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    size_t size = (size_t)info.st_size;
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    uint8_t *buffer = lean_sarray_cptr(bytes);
    size_t offset = 0;
    while (offset < size) {
        size_t count = size - offset;
        if (count > 1024 * 1024) {
            count = 1024 * 1024;
        }
        ssize_t received = read_retry(fd, buffer + offset, count);
        if (received < 0) {
            int code = errno;
            lean_dec(bytes);
            return replay_io_error(code, "reading replay payload ", path);
        }
        if (received == 0) {
            lean_dec(bytes);
            return lean_io_result_mk_ok(lean_box(0));
        }
        offset += (size_t)received;
    }

    // Check for growth without reading past the observed size plus one byte.
    uint8_t extra;
    ssize_t received = read_retry(fd, &extra, 1);
    if (received < 0) {
        int code = errno;
        lean_dec(bytes);
        return replay_io_error(code, "checking replay EOF ", path);
    }
    if (received != 0) {
        lean_dec(bytes);
        return lean_io_result_mk_ok(lean_box(0));
    }

    if (!matches_digest(buffer, size, check_trailer, expected)) {
        lean_dec(bytes);
        return lean_io_result_mk_ok(lean_box(0));
    }

    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return lean_io_result_mk_ok(some);
}
#endif

LEAN_EXPORT lean_obj_res navier_read_replay_file(b_lean_obj_arg path, size_t limit,
                                                uint8_t check_trailer, b_lean_obj_arg expected,
                                                lean_obj_arg world) {
    (void)world;
#if defined(__APPLE__) || defined(__linux__)
    const char *name = lean_string_cstr(path);
    if (memchr(name, '\0', lean_string_size(path) - 1) != NULL) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    size_t expected_size = lean_sarray_size(expected);
    if (expected_size != 0 && expected_size != SHA256_BYTES) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    const uint8_t *expected_digest = expected_size == 0 ? NULL : lean_sarray_cptr(expected);
    int fd;
    do {
        fd = open(name, O_RDONLY | O_NONBLOCK | O_CLOEXEC | O_NOCTTY);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        int code = errno;
        if (code == ENOENT || code == ENOTDIR) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        return replay_io_error(code, "opening replay input ", path);
    }
    lean_object *result = read_regular_file(fd, path, limit, check_trailer, expected_digest);
    close(fd);
    return result;
#else
    (void)path;
    (void)limit;
    (void)check_trailer;
    (void)expected;
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("native replay file input requires Darwin or Linux")));
#endif
}
