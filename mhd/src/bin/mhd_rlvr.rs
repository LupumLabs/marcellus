//! Bounded line-delimited JSON (JSONL) stdio server and CLI verifier/benchmark runner for `mhd::rlvr`.
//!
//! With no arguments, reads one UTF-8 JSON command per line from stdin (up to
//! `MAX_PROTOCOL_LINE_BYTES`), executes it deterministically via [`mhd::rlvr::RlvrSession`],
//! and writes one strict RFC 8259 JSON response line to stdout.
//!
//! Subcommands:
//! - `mhd_rlvr verify [--hex] <path|->`: replay and verify a canonical `MHDRLVR\x02` transcript.
//! - `mhd_rlvr verify-batch [--jsonl] [--threads N] <path|->`: replay a batch of
//!   hex transcripts or audit a `RolloutRecord` JSONL dataset in parallel. Claimed verdicts are
//!   compared without a tolerance.
//! - `mhd_rlvr benchmark [--split ...] [--difficulty ...] [--episodes N] [--policy ...] [--threads T]`:
//!   evaluate a built-in baseline policy across all five task families and print a digest-bound JSON `SuiteReport`.
//!
//! Exit codes for the subcommands: 0 on success, 1 on invalid input or a failed replay, 2 on
//! incorrect usage, and 3 when `verify` or `verify-batch` replays correctly but an episode did not
//! reach its goal. `benchmark` exits 0 whatever the pass rate. The server answers invalid requests
//! with `"ok":false` and keeps running, except that an oversized line running more than 1 MiB past
//! `MAX_PROTOCOL_LINE_BYTES` without a newline receives a `line_too_long` error and closes the
//! stdio session with exit code 0 (discarding any remaining queued input). Otherwise it exits 0 at
//! end of input and 1 only on an I/O error.

use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, BufRead, BufReader, BufWriter, Read, Write},
    path::Path,
    process,
};

use mhd::rlvr::{
    BaselinePolicy, BenchmarkSuite, DatasetAuditReport, Difficulty, EvalSplit,
    MAX_DATASET_LINE_BYTES, MAX_DATASET_RECORDS, MAX_PROTOCOL_LINE_BYTES, MAX_SUITE_EPISODES,
    MAX_TRANSCRIPT_BYTES, PROTOCOL_VERSION, RlvrSession, RolloutRecord, Transcript,
    replay_and_verify, replay_and_verify_parallel,
};

/// Shadows the standard macro, which panics when standard error is closed. The documented exit
/// codes must not depend on that.
macro_rules! eprintln {
    ($($arg:tt)*) => {{
        let _ = writeln!(io::stderr().lock(), $($arg)*);
    }};
}

/// Exact binary transcript cap matching the maximum canonical v2 encoding size.
const MAX_CLI_TRANSCRIPT_BYTES: usize = MAX_TRANSCRIPT_BYTES;
/// Hex transcript cap allowing trailing whitespace (e.g. `\r\n`) around a max-size transcript.
const MAX_CLI_TRANSCRIPT_HEX_BYTES: usize = MAX_TRANSCRIPT_BYTES * 2 + 16;
/// Cumulative byte cap across one `verify-batch` input stream (64 MiB).
const MAX_CLI_BATCH_BYTES: usize = 64 * 1024 * 1024;
/// Maximum surplus bytes drained while resynchronizing after an oversized stdio request line.
const MAX_STDIO_OVERFLOW_DRAIN_BYTES: usize = 1024 * 1024;

#[derive(Debug, Eq, PartialEq)]
enum LineRead {
    Eof,
    Line(usize),
    TooLong,
    TooLongUnframed,
}

fn read_bounded_line_with_limit(
    reader: &mut impl BufRead,
    buf: &mut Vec<u8>,
    max_line_bytes: usize,
    max_overflow_drain: Option<usize>,
) -> io::Result<LineRead> {
    buf.clear();
    let total_cap = max_overflow_drain.map(|drain| max_line_bytes.saturating_add(drain));
    let max_non_nl = total_cap.map(|cap| cap.saturating_add(1));
    let mut saw_any = false;
    let mut overflowed = false;
    let mut consumed_bytes = 0usize;
    let mut payload_bytes = 0usize;
    let mut last_byte: Option<u8> = None;
    loop {
        let available = reader.fill_buf()?;
        if available.is_empty() {
            if !saw_any {
                return Ok(LineRead::Eof);
            }
            let effective = payload_bytes.saturating_sub(usize::from(last_byte == Some(b'\r')));
            if total_cap.is_some_and(|cap| effective > cap) {
                buf.clear();
                return Ok(LineRead::TooLongUnframed);
            }
            if overflowed || effective > max_line_bytes {
                buf.clear();
                return Ok(LineRead::TooLong);
            }
            if last_byte == Some(b'\r') {
                buf.pop();
            }
            return Ok(LineRead::Line(consumed_bytes));
        }
        saw_any = true;
        // Restrict scanning and consumption to the exact remaining byte allowance so the
        // TooLong vs TooLongUnframed decision is independent of BufRead chunk boundaries.
        let window = match max_non_nl {
            Some(limit) => available
                .len()
                .min(limit.saturating_sub(payload_bytes).saturating_add(1)),
            None => available.len(),
        };
        let slice = &available[..window];
        let newline_pos = slice.iter().position(|&b| b == b'\n');
        let payload_len = newline_pos.unwrap_or(window);
        let chunk_len = newline_pos.map_or(window, |pos| pos + 1);
        let payload = &slice[..payload_len];
        if payload_len > 0 {
            last_byte = Some(payload[payload_len - 1]);
        }
        payload_bytes = payload_bytes.saturating_add(payload_len);
        if !overflowed {
            // Allow 1 extra byte for a trailing '\r' before '\n'; check payload length after trimming.
            if buf.len().saturating_add(payload_len) > max_line_bytes.saturating_add(1) {
                overflowed = true;
                buf.clear();
            } else {
                buf.extend_from_slice(payload);
            }
        }
        consumed_bytes = consumed_bytes.saturating_add(chunk_len);
        reader.consume(chunk_len);
        if newline_pos.is_some() {
            let effective = payload_bytes.saturating_sub(usize::from(last_byte == Some(b'\r')));
            if total_cap.is_some_and(|cap| effective > cap) {
                buf.clear();
                return Ok(LineRead::TooLongUnframed);
            }
            if overflowed || effective > max_line_bytes {
                buf.clear();
                return Ok(LineRead::TooLong);
            }
            if last_byte == Some(b'\r') {
                buf.pop();
            }
            return Ok(LineRead::Line(consumed_bytes));
        }
        let effective = payload_bytes.saturating_sub(usize::from(last_byte == Some(b'\r')));
        if total_cap.is_some_and(|cap| effective > cap) {
            buf.clear();
            return Ok(LineRead::TooLongUnframed);
        }
    }
}

fn write_stdout_line(line: &str) -> io::Result<()> {
    let stdout = io::stdout();
    let mut writer = stdout.lock();
    match writeln!(writer, "{line}").and_then(|()| writer.flush()) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        Err(err) => Err(err),
    }
}

fn serve_stdio() -> io::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = BufWriter::new(stdout.lock());
    let mut session = RlvrSession::new();
    let mut raw = Vec::new();

    loop {
        let (response, close_after) = match read_bounded_line_with_limit(
            &mut reader,
            &mut raw,
            MAX_PROTOCOL_LINE_BYTES,
            Some(MAX_STDIO_OVERFLOW_DRAIN_BYTES),
        )? {
            LineRead::Eof => break,
            LineRead::TooLong => (
                r#"{"ok":false,"error":{"kind":"line_too_long","message":"request line exceeds maximum byte limit"}}"#
                    .to_owned(),
                false,
            ),
            LineRead::TooLongUnframed => (
                r#"{"ok":false,"error":{"kind":"line_too_long","message":"request line exceeds maximum byte limit"}}"#
                    .to_owned(),
                true,
            ),
            LineRead::Line(_) => (
                match std::str::from_utf8(&raw) {
                    Ok(text) => session.handle_line(text),
                    Err(_) => {
                        r#"{"ok":false,"error":{"kind":"invalid_utf8","message":"request line is not valid UTF-8"}}"#
                            .to_owned()
                    }
                },
                false,
            ),
        };
        if let Err(err) = writeln!(writer, "{response}").and_then(|()| writer.flush()) {
            if err.kind() == io::ErrorKind::BrokenPipe {
                return Ok(());
            }
            return Err(err);
        }
        if close_after {
            break;
        }
    }
    Ok(())
}

fn read_bounded_bytes(reader: impl Read, max_bytes: usize) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    reader
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed reading input: {e}"))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "transcript input exceeds maximum byte cap ({max_bytes} bytes)"
        ));
    }
    Ok(buf)
}

fn is_json_whitespace_only(s: &str) -> bool {
    s.bytes().all(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
}

fn decode_hex_str(raw: &str) -> Result<Vec<u8>, String> {
    let hex = raw.trim_matches(|c: char| matches!(c, ' ' | '\t' | '\r' | '\n'));
    let bytes = hex.as_bytes();
    if bytes.len() > MAX_TRANSCRIPT_BYTES * 2 {
        return Err(format!(
            "hex transcript payload exceeds maximum byte cap ({} hex chars)",
            MAX_TRANSCRIPT_BYTES * 2
        ));
    }
    if !bytes.len().is_multiple_of(2) {
        return Err("hex transcript must have even length".to_owned());
    }
    let mut out = Vec::new();
    out.try_reserve_exact(bytes.len() / 2)
        .map_err(|_| "allocation failed".to_owned())?;
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err("non-hex character in transcript".to_owned()),
    }
}

fn cmd_verify(args: &[OsString]) -> i32 {
    let mut is_hex = false;
    let mut path: Option<&OsStr> = None;
    let mut after_double_dash = false;
    for arg in args {
        if !after_double_dash && arg == OsStr::new("--") {
            after_double_dash = true;
            continue;
        }
        if !after_double_dash && arg == OsStr::new("--hex") {
            if is_hex {
                eprintln!("duplicate --hex flag");
                return 2;
            }
            is_hex = true;
            continue;
        }
        if !after_double_dash
            && arg != OsStr::new("-")
            && arg.to_str().is_some_and(|s| s.starts_with('-'))
        {
            eprintln!("unknown verify flag: {}", arg.to_string_lossy());
            return 2;
        }
        if path.is_some() {
            eprintln!("verify accepts exactly one transcript path");
            return 2;
        }
        path = Some(arg.as_os_str());
    }
    let Some(path) = path else {
        eprintln!("usage: mhd_rlvr verify [--hex] <path|->");
        return 2;
    };

    let cap = if is_hex {
        MAX_CLI_TRANSCRIPT_HEX_BYTES
    } else {
        MAX_CLI_TRANSCRIPT_BYTES
    };
    let raw = if path == OsStr::new("-") {
        read_bounded_bytes(io::stdin().lock(), cap)
    } else {
        match File::open(Path::new(path)) {
            Ok(file) => read_bounded_bytes(file, cap),
            Err(err) => Err(format!("failed opening {}: {err}", path.to_string_lossy())),
        }
    };
    let raw = match raw {
        Ok(b) => b,
        Err(msg) => {
            eprintln!("mhd_rlvr verify error: {msg}");
            return 1;
        }
    };
    let bytes = if is_hex {
        let text = match std::str::from_utf8(&raw) {
            Ok(s) => s,
            Err(_) => {
                eprintln!("mhd_rlvr verify error: hex transcript is not valid UTF-8");
                return 1;
            }
        };
        match decode_hex_str(text) {
            Ok(b) => b,
            Err(msg) => {
                eprintln!("mhd_rlvr verify error: {msg}");
                return 1;
            }
        }
    } else {
        raw
    };

    let transcript = match Transcript::decode_bytes(&bytes) {
        Ok(t) => t,
        Err(err) => {
            eprintln!("mhd_rlvr verify error: {err}");
            return 1;
        }
    };
    let verdict = match replay_and_verify(&transcript) {
        Ok(v) => v,
        Err(err) => {
            eprintln!("mhd_rlvr verify error: {err}");
            return 1;
        }
    };
    let json = match verdict.to_json() {
        Ok(j) => j,
        Err(err) => {
            eprintln!("mhd_rlvr verify error: {err}");
            return 1;
        }
    };
    if let Err(err) = write_stdout_line(&json) {
        eprintln!("mhd_rlvr verify I/O error: {err}");
        return 1;
    }
    if verdict.verified { 0 } else { 3 }
}

fn read_batch_lines(
    reader: &mut impl BufRead,
    max_line_bytes: usize,
) -> Result<Vec<(usize, String)>, String> {
    let mut lines = Vec::new();
    let mut raw = Vec::new();
    let mut total_bytes = 0usize;
    let mut line_no = 0usize;
    loop {
        match read_bounded_line_with_limit(reader, &mut raw, max_line_bytes, Some(0))
            .map_err(|e| format!("failed reading batch input: {e}"))?
        {
            LineRead::Eof => break,
            LineRead::TooLong | LineRead::TooLongUnframed => {
                return Err(format!(
                    "line {} exceeds maximum byte cap ({max_line_bytes} bytes)",
                    line_no + 1
                ));
            }
            LineRead::Line(n) => {
                line_no += 1;
                total_bytes = total_bytes.saturating_add(n);
                if total_bytes > MAX_CLI_BATCH_BYTES {
                    return Err(format!(
                        "batch input exceeds cumulative byte cap ({MAX_CLI_BATCH_BYTES} bytes)"
                    ));
                }
                let text = std::str::from_utf8(&raw)
                    .map_err(|_| format!("line {line_no} is not valid UTF-8"))?;
                // Skip blank lines containing only RFC 8259 JSON whitespace while preserving
                // exact bytes of non-empty lines so strict parsers reject non-JSON whitespace
                // such as U+00A0 or form feed.
                if is_json_whitespace_only(text) {
                    continue;
                }
                if lines.len() >= MAX_DATASET_RECORDS {
                    return Err(format!(
                        "batch exceeds maximum record count ({MAX_DATASET_RECORDS})"
                    ));
                }
                let mut owned = String::new();
                owned
                    .try_reserve_exact(text.len())
                    .map_err(|_| "allocation failed".to_owned())?;
                owned.push_str(text);
                lines.push((line_no, owned));
            }
        }
    }
    if lines.is_empty() {
        return Err("batch input contains no records".to_owned());
    }
    Ok(lines)
}

fn cmd_verify_batch(args: &[OsString]) -> i32 {
    let mut is_jsonl = false;
    let mut threads: usize = 1;
    let mut path: Option<&OsStr> = None;
    let mut after_double_dash = false;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if !after_double_dash && arg == OsStr::new("--") {
            after_double_dash = true;
            i += 1;
            continue;
        }
        if !after_double_dash && arg == OsStr::new("--jsonl") {
            if is_jsonl {
                eprintln!("duplicate --jsonl flag");
                return 2;
            }
            is_jsonl = true;
            i += 1;
            continue;
        }
        if !after_double_dash && arg == OsStr::new("--threads") {
            let Some(val_os) = args.get(i + 1) else {
                eprintln!("missing value for --threads");
                return 2;
            };
            let Some(val) = val_os.to_str() else {
                eprintln!(
                    "invalid non-UTF-8 value for --threads: {}",
                    val_os.to_string_lossy()
                );
                return 2;
            };
            match val.parse::<usize>() {
                Ok(t) if t >= 1 => threads = t,
                _ => {
                    eprintln!("invalid --threads '{val}' (expected >= 1)");
                    return 2;
                }
            }
            i += 2;
            continue;
        }
        if !after_double_dash
            && arg != OsStr::new("-")
            && arg.to_str().is_some_and(|s| s.starts_with('-'))
        {
            eprintln!("unknown verify-batch flag: {}", arg.to_string_lossy());
            return 2;
        }
        if path.is_some() {
            eprintln!("verify-batch accepts exactly one input path");
            return 2;
        }
        path = Some(arg.as_os_str());
        i += 1;
    }
    let Some(path) = path else {
        eprintln!("usage: mhd_rlvr verify-batch [--jsonl] [--threads N] <path|->");
        return 2;
    };

    let max_line = if is_jsonl {
        MAX_DATASET_LINE_BYTES
    } else {
        MAX_CLI_TRANSCRIPT_HEX_BYTES
    };
    let batch_read_cap = (MAX_CLI_BATCH_BYTES as u64).saturating_add(1);
    let lines = if path == OsStr::new("-") {
        let stdin = io::stdin();
        let mut reader = BufReader::new(stdin.lock().take(batch_read_cap));
        read_batch_lines(&mut reader, max_line)
    } else {
        match File::open(Path::new(path)) {
            Ok(file) => {
                let mut reader = BufReader::new(file.take(batch_read_cap));
                read_batch_lines(&mut reader, max_line)
            }
            Err(err) => Err(format!("failed opening {}: {err}", path.to_string_lossy())),
        }
    };
    let lines = match lines {
        Ok(l) => l,
        Err(msg) => {
            eprintln!("mhd_rlvr verify-batch error: {msg}");
            return 1;
        }
    };

    if is_jsonl {
        let mut records = Vec::new();
        let mut line_numbers = Vec::new();
        if records.try_reserve_exact(lines.len()).is_err()
            || line_numbers.try_reserve_exact(lines.len()).is_err()
        {
            eprintln!("mhd_rlvr verify-batch error: allocation failed");
            return 1;
        }
        // Consume raw line buffers as records are decoded so they do not stay resident during replay.
        for (line_no, line) in lines {
            match RolloutRecord::from_jsonl_line(&line) {
                Ok(rec) => {
                    records.push(rec);
                    line_numbers.push(line_no);
                }
                Err(err) => {
                    eprintln!("mhd_rlvr verify-batch error at line {line_no}: {err}");
                    return 1;
                }
            }
        }
        let audit = match DatasetAuditReport::audit(&records, threads) {
            Ok(a) => a,
            Err(failure) => {
                let at = failure
                    .record
                    .map(|i| format!(" at line {}", line_numbers[i]));
                eprintln!(
                    "mhd_rlvr verify-batch error{}: {failure}",
                    at.unwrap_or_default()
                );
                for field in failure.differing_fields {
                    eprintln!("  differs: {field}");
                }
                return 1;
            }
        };
        let json = match audit.to_json() {
            Ok(j) => j,
            Err(err) => {
                eprintln!("mhd_rlvr verify-batch error: {err}");
                return 1;
            }
        };
        if let Err(err) = write_stdout_line(&json) {
            eprintln!("mhd_rlvr verify-batch I/O error: {err}");
            return 1;
        }
        if audit.verified_count == audit.total {
            0
        } else {
            3
        }
    } else {
        let mut transcripts = Vec::new();
        if transcripts.try_reserve_exact(lines.len()).is_err() {
            eprintln!("mhd_rlvr verify-batch error: allocation failed");
            return 1;
        }
        for (line_no, line) in lines {
            let bytes = match decode_hex_str(&line) {
                Ok(b) => b,
                Err(msg) => {
                    eprintln!("mhd_rlvr verify-batch error at line {line_no}: {msg}");
                    return 1;
                }
            };
            match Transcript::decode_bytes(&bytes) {
                Ok(t) => transcripts.push(t),
                Err(err) => {
                    eprintln!("mhd_rlvr verify-batch error at line {line_no}: {err}");
                    return 1;
                }
            }
        }
        let report = match replay_and_verify_parallel(&transcripts, threads) {
            Ok(r) => r,
            Err(err) => {
                eprintln!("mhd_rlvr verify-batch error: {err}");
                return 1;
            }
        };
        let json = match report.to_json() {
            Ok(j) => j,
            Err(err) => {
                eprintln!("mhd_rlvr verify-batch error: {err}");
                return 1;
            }
        };
        if let Err(err) = write_stdout_line(&json) {
            eprintln!("mhd_rlvr verify-batch I/O error: {err}");
            return 1;
        }
        if report.verified_count == report.total {
            0
        } else {
            3
        }
    }
}

fn cmd_benchmark(args: &[OsString]) -> i32 {
    let mut split = EvalSplit::Test;
    let mut difficulty = Difficulty::Easy;
    let mut episodes_per_family: usize = 1;
    let mut policy = BaselinePolicy::HeuristicClosedLoop;
    let mut threads: usize = 1;

    let mut i = 0;
    while i < args.len() {
        let Some(flag) = args[i].to_str() else {
            eprintln!(
                "invalid non-UTF-8 benchmark flag: {}",
                args[i].to_string_lossy()
            );
            return 2;
        };
        if !matches!(
            flag,
            "--split" | "--difficulty" | "--episodes" | "--policy" | "--threads"
        ) {
            eprintln!("unknown benchmark flag: {flag}");
            return 2;
        }
        let Some(val_os) = args.get(i + 1) else {
            eprintln!("missing value for {flag}");
            return 2;
        };
        let Some(val) = val_os.to_str() else {
            eprintln!(
                "invalid non-UTF-8 value for {flag}: {}",
                val_os.to_string_lossy()
            );
            return 2;
        };
        match flag {
            "--split" => {
                split = match val {
                    "train" => EvalSplit::Train,
                    "validation" => EvalSplit::Validation,
                    "test" => EvalSplit::Test,
                    _ => {
                        eprintln!("invalid --split '{val}' (expected train|validation|test)");
                        return 2;
                    }
                };
            }
            "--difficulty" => {
                difficulty = match val {
                    "easy" => Difficulty::Easy,
                    "medium" => Difficulty::Medium,
                    "hard" => Difficulty::Hard,
                    _ => {
                        eprintln!("invalid --difficulty '{val}' (expected easy|medium|hard)");
                        return 2;
                    }
                };
            }
            "--episodes" => match val.parse::<usize>() {
                Ok(n) if n >= 1 && n.saturating_mul(5) <= MAX_SUITE_EPISODES => {
                    episodes_per_family = n;
                }
                _ => {
                    eprintln!(
                        "invalid --episodes '{val}' (expected 1..={})",
                        MAX_SUITE_EPISODES / 5
                    );
                    return 2;
                }
            },
            "--policy" => {
                policy = match val {
                    "zero_control" => BaselinePolicy::ZeroControl,
                    "heuristic_closed_loop" => BaselinePolicy::HeuristicClosedLoop,
                    _ => {
                        eprintln!(
                            "invalid --policy '{val}' (expected zero_control|heuristic_closed_loop)"
                        );
                        return 2;
                    }
                };
            }
            "--threads" => match val.parse::<usize>() {
                Ok(t) if t >= 1 => threads = t,
                _ => {
                    eprintln!("invalid --threads '{val}' (expected >= 1)");
                    return 2;
                }
            },
            _ => unreachable!("checked flag above"),
        }
        i += 2;
    }

    let suite = match BenchmarkSuite::all_families(split, difficulty, episodes_per_family) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("mhd_rlvr benchmark error: {err}");
            return 1;
        }
    };
    let report = match suite.evaluate_parallel(threads, |env, obs| policy.act(env, obs)) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("mhd_rlvr benchmark error: {err}");
            return 1;
        }
    };
    let json = match report.to_json() {
        Ok(j) => j,
        Err(err) => {
            eprintln!("mhd_rlvr benchmark error: {err}");
            return 1;
        }
    };
    if let Err(err) = write_stdout_line(&json) {
        eprintln!("mhd_rlvr benchmark I/O error: {err}");
        return 1;
    }
    0
}

fn print_help() {
    let _ = write_stdout_line(&format!(
        "mhd_rlvr: bounded JSONL stdio RLVR server and CLI verifier (protocol v{PROTOCOL_VERSION})\n\
         \n\
         Usage:\n\
           mhd_rlvr                             Run JSONL stdio server (max {MAX_PROTOCOL_LINE_BYTES} bytes/line;\n\
                                                disconnects cleanly after {MAX_STDIO_OVERFLOW_DRAIN_BYTES} bytes of unframed overflow)\n\
           mhd_rlvr verify [--hex] <path|->     Replay and verify one canonical transcript\n\
           mhd_rlvr verify-batch [options] <path|->\n\
                                                Parallel batch replay of hex transcripts or JSONL RolloutRecords\n\
             --jsonl                            Parse lines as RolloutRecord JSONL and audit claimed verdicts\n\
             --threads <N>                      Parallel workers (default: 1)\n\
           mhd_rlvr benchmark [options]         Evaluate baseline policy across all 5 task families\n\
             --split <train|validation|test>          (default: test)\n\
             --difficulty <easy|medium|hard>          (default: easy)\n\
             --episodes <1..={max_ep}>                     Episodes per family (default: 1)\n\
             --policy <zero_control|heuristic_closed_loop> (default: heuristic_closed_loop)\n\
             --threads <N>                            Parallel workers (default: 1)\n\
         \n\
         Send {{\"cmd\":\"describe_schema\"}} in stdio mode for commands, task families, and feature dimensions.",
        max_ep = MAX_SUITE_EPISODES / 5
    ));
}

fn main() {
    let args: Vec<OsString> = env::args_os().skip(1).collect();
    if let Some(first) = args.first() {
        match first.to_str() {
            Some("--version" | "-V") if args.len() == 1 => {
                let _ = write_stdout_line(&format!(
                    "mhd_rlvr {} (protocol v{PROTOCOL_VERSION})",
                    env!("CARGO_PKG_VERSION")
                ));
                return;
            }
            Some("--help" | "-h") if args.len() == 1 => {
                print_help();
                return;
            }
            Some("verify") => process::exit(cmd_verify(&args[1..])),
            Some("verify-batch") => process::exit(cmd_verify_batch(&args[1..])),
            Some("benchmark") => process::exit(cmd_benchmark(&args[1..])),
            _ => {
                eprintln!("unknown argument: {} (try --help)", first.to_string_lossy());
                process::exit(2);
            }
        }
    }
    if let Err(err) = serve_stdio() {
        eprintln!("mhd_rlvr I/O error: {err}");
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::{LineRead, read_bounded_line_with_limit};
    use std::io::{self, BufRead, Read};

    struct ChunkedReader<'a> {
        data: &'a [u8],
        pos: usize,
        first_chunk: usize,
        chunk: usize,
        started: bool,
    }

    impl<'a> ChunkedReader<'a> {
        fn new(data: &'a [u8], first_chunk: usize, chunk: usize) -> Self {
            Self {
                data,
                pos: 0,
                first_chunk,
                chunk,
                started: false,
            }
        }
    }

    impl Read for ChunkedReader<'_> {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            let buf = self.fill_buf()?;
            let n = buf.len().min(out.len());
            out[..n].copy_from_slice(&buf[..n]);
            self.consume(n);
            Ok(n)
        }
    }

    impl BufRead for ChunkedReader<'_> {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            if self.pos >= self.data.len() {
                return Ok(&[]);
            }
            let step = if self.started {
                self.chunk
            } else {
                self.first_chunk
            };
            let end = self.data.len().min(self.pos + step);
            Ok(&self.data[self.pos..end])
        }

        fn consume(&mut self, amt: usize) {
            self.started = true;
            self.pos = (self.pos + amt).min(self.data.len());
        }
    }

    #[test]
    fn overflow_drain_boundary_is_independent_of_bufread_chunking() {
        let max_line = 16;
        let drain_cap = 8;
        let total_cap = max_line + drain_cap;
        let partitions = [(1, 1), (3, 7), (4, 8), (8, 8), (15, 16), (64, 64)];

        for (first, chunk) in partitions {
            // Exactly at max_line with CRLF succeeds and strips '\r'.
            let mut exact = vec![b'a'; max_line];
            exact.extend_from_slice(b"\r\nok\n");
            let mut r = ChunkedReader::new(&exact, first, chunk);
            let mut buf = Vec::new();
            assert_eq!(
                read_bounded_line_with_limit(&mut r, &mut buf, max_line, Some(drain_cap)).unwrap(),
                LineRead::Line(max_line + 2)
            );
            assert_eq!(buf.len(), max_line);
            assert_eq!(
                read_bounded_line_with_limit(&mut r, &mut buf, max_line, Some(drain_cap)).unwrap(),
                LineRead::Line(3)
            );
            assert_eq!(buf, b"ok");

            // At total_cap (LF and CRLF): returns TooLong and preserves the following request.
            for ending in [b"\n".as_slice(), b"\r\n".as_slice()] {
                let mut at_cap = vec![b'x'; total_cap];
                at_cap.extend_from_slice(ending);
                at_cap.extend_from_slice(b"next\n");
                let mut r = ChunkedReader::new(&at_cap, first, chunk);
                assert_eq!(
                    read_bounded_line_with_limit(&mut r, &mut buf, max_line, Some(drain_cap))
                        .unwrap(),
                    LineRead::TooLong
                );
                assert_eq!(
                    read_bounded_line_with_limit(&mut r, &mut buf, max_line, Some(drain_cap))
                        .unwrap(),
                    LineRead::Line(5)
                );
                assert_eq!(buf, b"next");
            }

            // One byte above total_cap (LF, CRLF, or unframed): always returns TooLongUnframed.
            for ending in [b"\n".as_slice(), b"\r\n".as_slice(), b"zzzzzz".as_slice()] {
                let mut over = vec![b'y'; total_cap + 1];
                over.extend_from_slice(ending);
                let mut r = ChunkedReader::new(&over, first, chunk);
                assert_eq!(
                    read_bounded_line_with_limit(&mut r, &mut buf, max_line, Some(drain_cap))
                        .unwrap(),
                    LineRead::TooLongUnframed
                );
            }
        }

        // Open-pipe test: exactly total_cap + 1 non-CR bytes must return TooLongUnframed
        // immediately without invoking fill_buf() again.
        struct PanicAfterSlice<'a>(&'a [u8], usize);
        impl Read for PanicAfterSlice<'_> {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                unreachable!()
            }
        }
        impl BufRead for PanicAfterSlice<'_> {
            fn fill_buf(&mut self) -> io::Result<&[u8]> {
                assert!(
                    self.1 < self.0.len(),
                    "unexpected blocking fill_buf() after non-CR overflow was already certain"
                );
                Ok(&self.0[self.1..])
            }
            fn consume(&mut self, amt: usize) {
                self.1 += amt;
            }
        }
        let open_over = vec![b'z'; total_cap + 1];
        let mut open_r = PanicAfterSlice(&open_over, 0);
        let mut buf = Vec::new();
        assert_eq!(
            read_bounded_line_with_limit(&mut open_r, &mut buf, max_line, Some(drain_cap)).unwrap(),
            LineRead::TooLongUnframed
        );
    }
}
