#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

// Inject faults into the production C implementation while reading a real file.
static const size_t first_read = 17;
static size_t consumed;
static size_t fixture_size;
static int payload_fault;
static int eof_fault;
static unsigned int payload_faults;
static unsigned int eof_faults;
static unsigned int open_calls;
static unsigned int fstat_calls;
static int interrupt_setup;

static int test_open(const char *name, int flags) {
    if (open_calls++ == 0 && interrupt_setup) {
        errno = EINTR;
        return -1;
    }
    return open(name, flags);
}

static int test_fstat(int fd, struct stat *info) {
    if (fstat_calls++ == 0 && interrupt_setup) {
        errno = EINTR;
        return -1;
    }
    return fstat(fd, info);
}

static ssize_t test_read(int fd, void *buffer, size_t count) {
    int fault = 0;
    if (consumed == first_read && payload_faults++ == 0) {
        fault = payload_fault;
    } else if (consumed == fixture_size && eof_faults++ == 0) {
        fault = eof_fault;
    }
    if (fault != 0) {
        errno = fault;
        return -1;
    }
    if (consumed == 0 && count > first_read) {
        count = first_read;
    }
    ssize_t result = read(fd, buffer, count);
    if (result > 0) {
        consumed += (size_t)result;
    }
    return result;
}

#define open test_open
#define fstat test_fstat
#define read test_read
#include "DefectRecordIO.c"
#undef read
#undef fstat
#undef open

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_Init(uint8_t builtin);
extern lean_obj_res lean_io_error_to_string(lean_obj_arg error);

static int check(const char *name, const char *fixture, int setup, int payload, int eof,
                 const char *phase) {
    consumed = 0;
    payload_faults = eof_faults = 0;
    open_calls = fstat_calls = 0;
    interrupt_setup = setup;
    payload_fault = payload;
    eof_fault = eof;
    lean_object *path = lean_mk_string(fixture);
    lean_object *expected = lean_alloc_sarray(1, 0, 0);
    lean_object *result = navier_read_replay_file(path, fixture_size, 1, expected, lean_io_mk_world());
    int passed = 0;
    if (phase == NULL) {
        if (lean_io_result_is_ok(result)) {
            lean_object *option = lean_io_result_get_value(result);
            // The returned buffer passed the trailer hash after one partial read.
            passed = !lean_is_scalar(option) && consumed == fixture_size &&
                lean_sarray_size(lean_ctor_get(option, 0)) == fixture_size &&
                payload_faults == (payload == EINTR ? 2U : 1U) &&
                eof_faults == (eof == EINTR ? 2U : 1U);
        }
    } else if (lean_io_result_is_error(result)) {
        lean_object *error = lean_io_result_get_error(result);
        lean_inc(error);
        lean_object *message = lean_io_error_to_string(error);
        const char *text = lean_string_cstr(message);
        char code[32];
        snprintf(code, sizeof(code), "error code: %d", EIO);
        passed = strstr(text, phase) != NULL && strstr(text, fixture) != NULL &&
            strstr(text, code) != NULL &&
            consumed == (payload == EIO ? first_read : fixture_size) &&
            payload_faults == 1 &&
            eof_faults == (eof == EIO ? 1U : 0U);
        lean_dec(message);
    }
    lean_dec(result);
    lean_dec(expected);
    lean_dec(path);
    passed &= open_calls == (setup ? 2U : 1U) && fstat_calls == (setup ? 2U : 1U);
    fprintf(passed ? stdout : stderr, "%s: %s\n", name, passed ? "ok" : "failed");
    return passed;
}

int main(int argc, char **argv) {
    struct stat info;
    if (argc != 2 || stat(argv[1], &info) != 0 || !S_ISREG(info.st_mode) ||
        info.st_size <= (off_t)first_read) {
        fprintf(stderr, "usage: %s <Bernstein record fixture>\n", argv[0]);
        return 2;
    }
    fixture_size = (size_t)info.st_size;
    lean_initialize_runtime_module();
    lean_object *initialized = initialize_Init(1);
    if (lean_io_result_is_error(initialized)) {
        lean_io_result_show_error(initialized);
        lean_dec(initialized);
        return 2;
    }
    lean_dec(initialized);
    lean_io_mark_end_initialization();

    int passed = check("retry open and fstat", argv[1], 1, 0, 0, NULL);
    passed &= check("retry after partial payload", argv[1], 0, EINTR, 0, NULL);
    passed &= check("retry EOF probe", argv[1], 0, 0, EINTR, NULL);
    passed &= check("hard payload error retains context", argv[1], 0, EIO, 0, "reading replay payload");
    passed &= check("hard EOF error retains context", argv[1], 0, 0, EIO, "checking replay EOF");
    return passed ? 0 : 1;
}
