//! End-to-end subprocess stdio integration tests for the `mhd_rlvr` JSONL server.

use std::{
    ffi::OsStr,
    io::Write,
    process::{Command, Stdio},
    thread,
};

use mhd::rlvr::MAX_PROTOCOL_LINE_BYTES;

fn run_mhd_rlvr_os_args<I, S>(args: I, stdin_payload: &[u8]) -> (i32, String, String)
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut child = Command::new(env!("CARGO_BIN_EXE_mhd_rlvr"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn mhd_rlvr binary");
    let mut stdin = child.stdin.take().expect("piped stdin");
    // Write stdin on a scoped thread while concurrently draining stdout/stderr to prevent pipe deadlock.
    let (write_res, out) = thread::scope(|scope| {
        let writer = scope.spawn(move || -> std::io::Result<()> {
            stdin.write_all(stdin_payload)?;
            stdin.flush()?;
            drop(stdin);
            Ok(())
        });
        let output = child.wait_with_output().expect("wait for mhd_rlvr");
        let wres = writer.join().expect("stdin writer thread did not panic");
        (wres, output)
    });
    if let Err(err) = write_res {
        assert_eq!(
            err.kind(),
            std::io::ErrorKind::BrokenPipe,
            "unexpected stdin write error: {err}"
        );
    }
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).expect("utf8 stdout"),
        String::from_utf8(out.stderr).expect("utf8 stderr"),
    )
}

fn run_mhd_rlvr_args(args: &[&str], stdin_payload: &[u8]) -> (i32, String, String) {
    run_mhd_rlvr_os_args(args, stdin_payload)
}

fn run_mhd_rlvr(stdin_payload: &[u8]) -> (i32, String, String) {
    run_mhd_rlvr_args(&[], stdin_payload)
}

#[test]
fn mhd_rlvr_stdio_server_executes_full_lifecycle_and_rejects_oversized_and_non_utf8_lines() {
    let mut payload = Vec::new();
    // 1. Schema discovery + create via split seed + fork + parallel step_batch + verdict + transcript export + close.
    payload.extend_from_slice(b"{\"id\":1,\"cmd\":\"describe_schema\"}\n");
    payload.extend_from_slice(
        b"{\"id\":\"c1\",\"cmd\":\"create\",\"kind\":\"stokes_shear_control\",\"difficulty\":\"easy\",\"split\":\"test\",\"index\":0,\"include_features\":true}\n",
    );
    payload.extend_from_slice(b"{\"id\":2,\"cmd\":\"fork\",\"env_id\":1,\"count\":2}\n");
    payload.extend_from_slice(
        b"{\"id\":3,\"cmd\":\"step_batch\",\"env_ids\":[2,3],\"actions\":[{\"kind\":\"stokes_step\",\"timestep\":0.15,\"induction\":[0,1,0],\"anderson_depth\":2},{\"kind\":\"stokes_step\",\"timestep\":0.15,\"induction\":[0,1,0],\"anderson_depth\":0}],\"max_threads\":2,\"include_features\":true}\n",
    );
    payload.extend_from_slice(
        b"{\"id\":4,\"cmd\":\"step\",\"env_id\":1,\"normalized_action\":[0.5,0.0,0.5,0.0,0.0],\"include_features\":true}\n",
    );
    payload.extend_from_slice(b"{\"id\":5,\"cmd\":\"export_transcript\",\"env_id\":2}\n");
    payload.extend_from_slice(b"{\"id\":6,\"cmd\":\"list_envs\"}\n");
    payload.extend_from_slice(b"{\"id\":7,\"cmd\":\"close\",\"env_id\":3}\n");
    // 2. Hostile oversized line (> MAX_PROTOCOL_LINE_BYTES) is drained cleanly without OOM or crash.
    payload.extend(std::iter::repeat_n(b'a', MAX_PROTOCOL_LINE_BYTES + 64));
    payload.push(b'\n');
    // 3. Invalid UTF-8 line returns structured invalid_utf8 error and keeps session alive.
    payload.extend_from_slice(&[0xff, 0xfe, b'\n']);
    // 4. Empty and whitespace-only lines each receive a structured error response (1-to-1 framing).
    payload.extend_from_slice(b"\n");
    payload.extend_from_slice(b"   \t  \n");
    // 5. Subsequent command still succeeds cleanly with preserved alignment.
    payload.extend_from_slice(b"{\"id\":8,\"cmd\":\"list_envs\"}\n");

    let (code, stdout, stderr) = run_mhd_rlvr(&payload);
    assert_eq!(code, 0, "stderr: {stderr}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 13, "stdout:\n{stdout}");

    assert!(lines[0].contains("\"ok\":true") && lines[0].contains("\"protocol_version\":2"));
    assert!(
        lines[0].contains("\"curriculum_create\"")
            && lines[0].contains("\"score_group\"")
            && lines[0].contains("\"evaluate_baseline\"")
    );
    assert!(lines[1].contains("\"ok\":true") && lines[1].contains("\"id\":\"c1\""));
    assert!(lines[1].contains("\"env_id\":1") && lines[1].contains("\"features\":["));
    assert!(lines[2].contains("\"ok\":true") && lines[2].contains("\"env_ids\":[2,3]"));
    assert!(lines[3].contains("\"ok\":true") && lines[3].contains("\"results\":["));
    assert!(lines[4].contains("\"ok\":true") && lines[4].contains("\"verdict\":\"certified\""));
    assert!(lines[5].contains("\"ok\":true") && lines[5].contains("\"transcript_hex\":\""));
    assert!(lines[6].contains("\"env_ids\":[1,2,3]"));
    assert!(lines[7].contains("\"closed\":3"));
    assert!(lines[8].contains("\"ok\":false") && lines[8].contains("\"kind\":\"line_too_long\""));
    assert!(lines[9].contains("\"ok\":false") && lines[9].contains("\"kind\":\"invalid_utf8\""));
    assert!(lines[10].contains("\"ok\":false") && lines[10].contains("\"kind\":\"invalid_json\""));
    assert!(lines[11].contains("\"ok\":false") && lines[11].contains("\"kind\":\"invalid_json\""));
    assert!(
        lines[12].contains("\"ok\":true")
            && lines[12].contains("\"id\":8")
            && lines[12].contains("\"env_ids\":[1,2]")
    );

    // Extract exported transcript_hex from line 5 and feed it into a brand-new server process
    // to prove cross-process replay verification.
    let marker = "\"transcript_hex\":\"";
    let start = lines[5].find(marker).expect("transcript_hex field") + marker.len();
    let end = lines[5][start..].find('"').expect("closing quote") + start;
    let transcript_hex = &lines[5][start..end];
    let verify_cmd = format!(
        "{{\"id\":\"v\",\"cmd\":\"verify_transcript\",\"transcript_hex\":\"{transcript_hex}\"}}\n"
    );
    let (vcode, vout, verr) = run_mhd_rlvr(verify_cmd.as_bytes());
    assert_eq!(vcode, 0, "stderr: {verr}");
    assert!(
        vout.contains("\"ok\":true")
            && vout.contains("\"id\":\"v\"")
            && vout.contains("\"steps_accepted\":1"),
        "unexpected verify output: {vout}"
    );
}

#[test]
fn mhd_rlvr_cli_verify_and_benchmark_subcommands_enforce_exit_codes_and_json_output() {
    use mhd::rlvr::{Action, BaselinePolicy, Difficulty, RlvrEnv, SolverProposal, TaskKind};

    // Build one verified and one unverified canonical transcript.
    let mut good_env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 7).unwrap();
    let obs = good_env.observation().unwrap();
    let act = BaselinePolicy::HeuristicClosedLoop.act(&good_env, &obs);
    let out = good_env.step(act).unwrap();
    assert!(out.done && good_env.verdict().verified);
    let good_bytes = good_env.transcript().unwrap().encode_bytes().unwrap();
    let good_hex: String = good_bytes.iter().map(|b| format!("{b:02x}")).collect();

    let mut bad_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let _ = bad_env
        .step(Action::AdaptiveStep {
            timestep: -1.0,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert!(!bad_env.verdict().verified);
    let bad_bytes = bad_env.transcript().unwrap().encode_bytes().unwrap();

    // `verify -` on binary verified transcript exits 0 with strict JSON EpisodeVerdict.
    let (code, stdout, stderr) = run_mhd_rlvr_args(&["verify", "-"], &good_bytes);
    assert_eq!(code, 0, "stderr: {stderr}");
    assert!(stdout.contains("\"verified\":true") && stdout.contains("\"verdict\":\"certified\""));

    // `verify --hex -` on hex verified transcript (with trailing newline) exits 0.
    let (hcode, hstdout, hstderr) = run_mhd_rlvr_args(
        &["verify", "--hex", "-"],
        format!("{good_hex}\n").as_bytes(),
    );
    assert_eq!(hcode, 0, "stderr: {hstderr}");
    assert_eq!(hstdout, stdout);

    // `verify -` on valid unverified transcript exits 3 with JSON EpisodeVerdict on stdout.
    let (ucode, ustdout, ustderr) = run_mhd_rlvr_args(&["verify", "-"], &bad_bytes);
    assert_eq!(ucode, 3, "stderr: {ustderr}");
    assert!(ustdout.contains("\"verified\":false"));

    // `verify --hex -` on tampered hex exits 1 with diagnostic on stderr.
    let mut tampered_hex = good_hex.clone();
    tampered_hex.replace_range(0..2, "00");
    let (tcode, _, tstderr) = run_mhd_rlvr_args(&["verify", "--hex", "-"], tampered_hex.as_bytes());
    assert_eq!(tcode, 1);
    assert!(!tstderr.is_empty());

    // `benchmark` evaluates all 5 families in parallel and prints strict JSON SuiteReport.
    let (bcode, bstdout, bstderr) = run_mhd_rlvr_args(
        &[
            "benchmark",
            "--split",
            "test",
            "--difficulty",
            "easy",
            "--episodes",
            "1",
            "--policy",
            "heuristic_closed_loop",
            "--threads",
            "2",
        ],
        &[],
    );
    assert_eq!(bcode, 0, "stderr: {bstderr}");
    assert!(bstdout.contains("\"split\":\"test\""));
    assert!(bstdout.contains("\"total_episodes\":5"));
    assert!(bstdout.contains("\"verified_episodes\":5"));

    // Invalid CLI flags exit 2.
    let (ecode, _, _) = run_mhd_rlvr_args(&["benchmark", "--split", "bogus"], &[]);
    assert_eq!(ecode, 2);
    let (vbad, _, _) = run_mhd_rlvr_args(&["verify", "--bogus", "-"], &[]);
    assert_eq!(vbad, 2);

    // Maximum-size canonical library transcript (4096 max-width MaterialProfile actions =
    // MAX_TRANSCRIPT_BYTES) must be accepted by both binary and hex CLI verify, while an
    // over-limit payload (MAX_TRANSCRIPT_BYTES + 1) is rejected cleanly.
    use mhd::rlvr::{MAX_DESIGN_CELLS, MAX_TRANSCRIPT_ACTIONS, MAX_TRANSCRIPT_BYTES};
    let mut max_env =
        RlvrEnv::from_seed(TaskKind::MaterialWaveDesign, Difficulty::Easy, 3).unwrap();
    let max_action = Action::MaterialProfile {
        hall_coefficients: vec![0.5; MAX_DESIGN_CELLS],
        timestep: 0.01,
    };
    for _ in 0..MAX_TRANSCRIPT_ACTIONS {
        let _ = max_env.step(max_action.clone()).unwrap();
    }
    let max_bytes = max_env.transcript().unwrap().encode_bytes().unwrap();
    assert_eq!(max_bytes.len(), MAX_TRANSCRIPT_BYTES);

    let (mcode, mstdout, mstderr) = run_mhd_rlvr_args(&["verify", "-"], &max_bytes);
    assert_eq!(mcode, 3, "stderr: {mstderr}");
    assert!(mstdout.contains("\"steps_attempted\":4096"));

    let mut max_hex = String::with_capacity(max_bytes.len() * 2 + 2);
    for &b in &max_bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut max_hex, "{b:02x}");
    }
    max_hex.push_str("\r\n");
    let (mhcode, mhstdout, mhstderr) =
        run_mhd_rlvr_args(&["verify", "--hex", "-"], max_hex.as_bytes());
    assert_eq!(mhcode, 3, "stderr: {mhstderr}");
    assert_eq!(mhstdout, mstdout);

    let over_limit = vec![0u8; MAX_TRANSCRIPT_BYTES + 1];
    let (ocode, _, ostderr) = run_mhd_rlvr_args(&["verify", "-"], &over_limit);
    assert_eq!(ocode, 1);
    assert!(
        ostderr.contains("maximum byte cap"),
        "unexpected over-limit stderr: {ostderr}"
    );
}

#[test]
fn mhd_rlvr_keeps_its_exit_codes_when_standard_error_is_closed() {
    for (args, code) in [
        (["verify", "-"].as_slice(), 1),
        (&["verify-batch", "-"], 1),
        (&["benchmark", "--threads", "0"], 2),
        (&["bogus"], 2),
    ] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let mut child = Command::new(env!("CARGO_BIN_EXE_mhd_rlvr"))
            .args(args)
            .stdin(Stdio::piped())
            .stdout(writer.try_clone().unwrap())
            .stderr(writer)
            .spawn()
            .unwrap();
        // The commands that reject their arguments never read this.
        let _ = child.stdin.take().unwrap().write_all(b"zz");
        assert_eq!(child.wait().unwrap().code(), Some(code), "{args:?}");
    }
}

#[test]
fn mhd_rlvr_cli_verify_batch_audits_hex_and_jsonl_datasets_and_catches_forged_verdicts() {
    use mhd::rlvr::{
        Action, BaselinePolicy, Difficulty, EvalSplit, RlvrEnv, RolloutRecord, SolverProposal,
        SplitOrigin, TaskKind, derive_split_seed,
    };

    let origin = SplitOrigin {
        split: EvalSplit::Test,
        index: 0,
    };
    let good_seed = derive_split_seed(
        origin.split,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        origin.index,
    );
    let mut good_env = RlvrEnv::from_seed(
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        good_seed,
    )
    .unwrap();
    let obs = good_env.observation().unwrap();
    let act = BaselinePolicy::HeuristicClosedLoop.act(&good_env, &obs);
    let _ = good_env.step(act).unwrap();
    let good_rec = RolloutRecord::from_env(&good_env, Some(origin)).unwrap();
    let good_jsonl = good_rec.to_jsonl_line().unwrap();
    let good_bytes = good_rec.transcript.encode_bytes().unwrap();
    let good_hex: String = good_bytes.iter().map(|b| format!("{b:02x}")).collect();

    let mut bad_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let _ = bad_env
        .step(Action::AdaptiveStep {
            timestep: -1.0,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    let bad_rec = RolloutRecord::from_env(&bad_env, None).unwrap();
    let bad_jsonl = bad_rec.to_jsonl_line().unwrap();
    let bad_bytes = bad_rec.transcript.encode_bytes().unwrap();
    let bad_hex: String = bad_bytes.iter().map(|b| format!("{b:02x}")).collect();

    // All-verified hex batch exits 0.
    let hex_ok_in = format!("{good_hex}\n\n{good_hex}\n");
    let (code, stdout, stderr) = run_mhd_rlvr_args(
        &["verify-batch", "--threads", "2", "-"],
        hex_ok_in.as_bytes(),
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    assert!(stdout.contains("\"total\":2") && stdout.contains("\"verified_count\":2"));

    // Mixed hex batch (1 verified, 1 unverified) exits 3 with full report.
    let hex_mix_in = format!("{good_hex}\n{bad_hex}\n");
    let (mcode, mstdout, mstderr) = run_mhd_rlvr_args(
        &["verify-batch", "--threads", "2", "-"],
        hex_mix_in.as_bytes(),
    );
    assert_eq!(mcode, 3, "stderr: {mstderr}");
    assert!(mstdout.contains("\"total\":2") && mstdout.contains("\"verified_count\":1"));

    // All-verified JSONL RolloutRecord audit exits 0.
    let jsonl_ok_in = format!("{good_jsonl}\n{good_jsonl}\n");
    let (jcode, jstdout, jstderr) = run_mhd_rlvr_args(
        &["verify-batch", "--jsonl", "--threads", "2", "-"],
        jsonl_ok_in.as_bytes(),
    );
    assert_eq!(jcode, 0, "stderr: {jstderr}");
    assert!(
        jstdout.contains("\"schema_version\":1")
            && jstdout.contains("\"total\":2")
            && jstdout.contains("\"verified_count\":2")
    );

    // Mixed JSONL audit exits 3.
    let jsonl_mix_in = format!("{good_jsonl}\n{bad_jsonl}\n");
    let (jmcode, jmstdout, jmstderr) = run_mhd_rlvr_args(
        &["verify-batch", "--jsonl", "--threads", "2", "-"],
        jsonl_mix_in.as_bytes(),
    );
    assert_eq!(jmcode, 3, "stderr: {jmstderr}");
    assert!(jmstdout.contains("\"total\":2") && jmstdout.contains("\"verified_count\":1"));

    // Forged claimed verdict in JSONL (tampered total_work_credits with intact transcript_hex)
    // must fail closed with exit 1!
    let forged_jsonl = good_jsonl.replacen(
        &format!(
            "\"total_work_credits\":{}",
            good_rec.verdict.total_work_credits
        ),
        &format!(
            "\"total_work_credits\":{}",
            good_rec.verdict.total_work_credits.saturating_add(1)
        ),
        1,
    );
    assert_ne!(forged_jsonl, good_jsonl);
    let (fcode, _, fstderr) =
        run_mhd_rlvr_args(&["verify-batch", "--jsonl", "-"], forged_jsonl.as_bytes());
    assert_eq!(fcode, 1, "expected forged verdict rejection");
    assert!(
        fstderr.contains("claimed verdict does not match replayed verdict"),
        "unexpected stderr: {fstderr}"
    );
    // The report names the first bad line, counting blank ones, and the fields that differ.
    let batch =
        format!("{good_jsonl}\n\n{bad_jsonl}\n{forged_jsonl}\n{good_jsonl}\n{forged_jsonl}\n");
    let (code, stdout, stderr) =
        run_mhd_rlvr_args(&["verify-batch", "--jsonl", "-"], batch.as_bytes());
    assert_eq!((code, stdout.as_str()), (1, ""));
    assert!(stderr.contains("error at line 4: "), "{stderr}");
    let fields: Vec<_> = stderr
        .lines()
        .filter_map(|l| l.strip_prefix("  differs: "))
        .collect();
    assert_eq!(fields, ["total_work_credits"]);

    // The reason belongs to that line, even if a later record fails in replay.
    let digest = good_rec.transcript.digest.to_string();
    let flipped = if digest.starts_with('0') { "1" } else { "0" };
    let bad_digest = good_jsonl.replace(&digest, &format!("{flipped}{}", &digest[1..]));
    assert_ne!(bad_digest, good_jsonl);
    for (batch, line, reason) in [
        (
            [&forged_jsonl, &good_jsonl, &bad_digest],
            1,
            "claimed verdict",
        ),
        (
            [&good_jsonl, &bad_digest, &forged_jsonl],
            2,
            "digest mismatch",
        ),
    ] {
        for threads in ["1", "2", "8"] {
            let (code, _, stderr) = run_mhd_rlvr_args(
                &["verify-batch", "--jsonl", "--threads", threads, "-"],
                batch.map(String::as_str).join("\n").as_bytes(),
            );
            assert_eq!(code, 1);
            assert!(
                stderr.contains(&format!("error at line {line}: ")),
                "{stderr}"
            );
            assert!(stderr.contains(reason), "{stderr}");
        }
    }

    // Non-JSON whitespace (U+00A0 NBSP or form feed \x0c) prefixing a JSONL record must fail
    // closed in verify-batch --jsonl, matching RolloutRecord::from_jsonl_line.
    let nbsp_jsonl = format!("\u{00a0}{good_jsonl}\n");
    let (ncode, _, nstderr) =
        run_mhd_rlvr_args(&["verify-batch", "--jsonl", "-"], nbsp_jsonl.as_bytes());
    assert_eq!(ncode, 1, "expected NBSP JSONL rejection, stderr: {nstderr}");

    let ff_jsonl = format!("\n\x0c{good_jsonl}\n");
    let (ffcode, _, ffstderr) =
        run_mhd_rlvr_args(&["verify-batch", "--jsonl", "-"], ff_jsonl.as_bytes());
    assert_eq!(
        ffcode, 1,
        "expected form-feed JSONL rejection, stderr: {ffstderr}"
    );
    // Physical line number (line 2 after blank line 1) is preserved in diagnostics.
    assert!(
        ffstderr.contains("line 2"),
        "expected physical line 2 in stderr, got: {ffstderr}"
    );

    // Empty batch exits 1; invalid flag exits 2.
    let (ecode, _, _) = run_mhd_rlvr_args(&["verify-batch", "-"], b"\n  \n");
    assert_eq!(ecode, 1);
    let (bad_flag, _, _) = run_mhd_rlvr_args(&["verify-batch", "--threads", "0", "-"], b"");
    assert_eq!(bad_flag, 2);
}

#[test]
fn mhd_rlvr_cli_verify_batch_jsonl_reports_exact_line_and_fields_on_malformed_logs() {
    use mhd::rlvr::{
        BaselinePolicy, Difficulty, EvalSplit, RlvrEnv, RolloutRecord, SplitOrigin, TaskKind,
        derive_split_seed,
    };

    let origin = SplitOrigin {
        split: EvalSplit::Test,
        index: 2,
    };
    let seed = derive_split_seed(
        origin.split,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        origin.index,
    );
    let mut env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, seed).unwrap();
    let obs = env.observation().unwrap();
    let act = BaselinePolicy::HeuristicClosedLoop.act(&env, &obs);
    let _ = env.step(act).unwrap();
    let rec = RolloutRecord::from_env(&env, Some(origin)).unwrap();
    let good = rec.to_jsonl_line().unwrap();

    // Malformed lines placed on physical line 3 (after line 1 valid + line 2 blank, CRLF).
    let truncated_json = good.as_bytes()[..good.len() / 2].to_vec();
    let odd_hex = good
        .replacen("\"transcript_hex\":\"", "\"transcript_hex\":\"a", 1)
        .into_bytes();
    let mut invalid_utf8 = good.as_bytes().to_vec();
    invalid_utf8[5] = 0xff;
    let extra_key = format!("{},\"extra\":1}}", &good[..good.len() - 1]).into_bytes();
    let bad_split = good
        .replacen("\"split\":\"test\"", "\"split\":\"train\"", 1)
        .into_bytes();

    for (label, bad_line, expected_err) in [
        ("truncated_json", truncated_json, "error at line 3: "),
        ("odd_hex", odd_hex, "error at line 3: "),
        ("invalid_utf8", invalid_utf8, "line 3 is not valid UTF-8"),
        ("extra_key", extra_key, "error at line 3: "),
        ("bad_split", bad_split, "error at line 3: "),
    ] {
        let mut payload = Vec::new();
        payload.extend_from_slice(good.as_bytes());
        payload.extend_from_slice(b"\r\n\r\n");
        payload.extend_from_slice(&bad_line);
        payload.extend_from_slice(b"\r\n");
        payload.extend_from_slice(good.as_bytes());
        payload.extend_from_slice(b"\r\n");
        for threads in ["1", "2"] {
            let (code, stdout, stderr) = run_mhd_rlvr_args(
                &["verify-batch", "--jsonl", "--threads", threads, "-"],
                &payload,
            );
            assert_eq!(code, 1, "{label} threads={threads} stderr={stderr}");
            assert!(stdout.is_empty(), "{label} stdout={stdout}");
            assert!(
                stderr.contains(expected_err),
                "{label} threads={threads} stderr={stderr}"
            );
        }
    }

    // Multi-field forged verdict on physical line 4 after CRLF and blank line reports exact fields.
    let mut forged = rec.clone();
    forged.verdict.total_work_credits += 1;
    forged.verdict.terminal_objective.progress =
        forged.verdict.terminal_objective.progress.next_up();
    forged.verdict.terminal_objective.work_credits += 1;
    forged.verdict.worst_certified_error = forged.verdict.worst_certified_error.next_up();
    let forged_line = forged.to_jsonl_line().unwrap();
    let batch = format!("{good}\r\n\r\n{good}\r\n{forged_line}\r\n{good}\r\n");
    for threads in ["1", "2"] {
        let (code, stdout, stderr) = run_mhd_rlvr_args(
            &["verify-batch", "--jsonl", "--threads", threads, "-"],
            batch.as_bytes(),
        );
        assert_eq!(code, 1, "threads={threads} stderr={stderr}");
        assert!(stdout.is_empty(), "stdout={stdout}");
        assert!(
            stderr.contains("error at line 4: "),
            "threads={threads} stderr={stderr}"
        );
        let fields: Vec<_> = stderr
            .lines()
            .filter_map(|l| l.strip_prefix("  differs: "))
            .collect();
        assert_eq!(
            fields,
            [
                "total_work_credits",
                "terminal_objective.progress",
                "terminal_objective.work_credits",
                "worst_certified_error",
            ],
            "threads={threads} stderr={stderr}"
        );
    }
}

#[test]
fn mhd_rlvr_stdio_terminates_unframed_overflow_stream_without_hanging() {
    // 2 MiB with no newline exceeds MAX_PROTOCOL_LINE_BYTES + MAX_STDIO_OVERFLOW_DRAIN_BYTES (1 MiB);
    // the server must emit line_too_long and close the session instead of draining indefinitely.
    let mut payload = vec![b'x'; 2 * 1024 * 1024];
    payload.extend_from_slice(b"\n{\"id\":99,\"cmd\":\"describe_schema\"}\n");
    let (code, stdout, stderr) = run_mhd_rlvr(&payload);
    assert_eq!(code, 0, "stderr: {stderr}");
    let lines: Vec<_> = stdout.lines().collect();
    assert_eq!(lines.len(), 1, "expected single error line, got: {stdout}");
    assert!(lines[0].contains("\"kind\":\"line_too_long\""), "{stdout}");
}

#[cfg(unix)]
#[test]
fn mhd_rlvr_cli_verify_handles_non_utf8_unix_paths_without_panicking() {
    use std::{
        ffi::OsString,
        fs::{self, DirBuilder, OpenOptions},
        io::{ErrorKind, Write as _},
        os::unix::{
            ffi::OsStringExt,
            fs::{DirBuilderExt, OpenOptionsExt},
        },
        path::PathBuf,
        time::{SystemTime, UNIX_EPOCH},
    };

    use mhd::rlvr::{BaselinePolicy, Difficulty, RlvrEnv, TaskKind};

    struct TempDirGuard(PathBuf);
    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let mut env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 7).unwrap();
    let obs = env.observation().unwrap();
    let act = BaselinePolicy::HeuristicClosedLoop.act(&env, &obs);
    let _ = env.step(act).unwrap();
    let bytes = env.transcript().unwrap().encode_bytes().unwrap();

    // Create an exclusively owned 0700 temporary directory so no pre-existing entry or symlink
    // in the shared temp root can be modified or deleted.
    let base = std::env::temp_dir();
    let pid = std::process::id();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let mut dir_path = None;
    for attempt in 0u32..64 {
        let candidate = base.join(format!("mhd_rlvr_cli_{pid}_{nanos}_{attempt}"));
        match DirBuilder::new().mode(0o700).create(&candidate) {
            Ok(()) => {
                dir_path = Some(TempDirGuard(candidate));
                break;
            }
            Err(err) if err.kind() == ErrorKind::AlreadyExists => continue,
            Err(err) => panic!("failed creating private temp dir: {err}"),
        }
    }
    let dir = dir_path.expect("allocated unique private temp directory");

    let mut raw_name = b"transcript_".to_vec();
    raw_name.push(0xff);
    raw_name.extend_from_slice(b".bin");
    let path = dir.0.join(OsString::from_vec(raw_name));

    let create_res = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&path);
    match create_res {
        Ok(mut file) => {
            file.write_all(&bytes).expect("write transcript fixture");
            file.sync_all().expect("sync transcript fixture");
            drop(file);
            let (code, stdout, stderr) =
                run_mhd_rlvr_os_args([OsStr::new("verify"), path.as_os_str()], &[]);
            assert_eq!(code, 0, "stderr: {stderr}");
            assert!(stdout.contains("\"verified\":true"));
        }
        Err(err) => {
            // Filesystems such as macOS APFS reject non-UTF-8 filenames at creation (EILSEQ /
            // EINVAL); verify the binary still accepts the non-UTF-8 OsString argument without
            // panicking and reports a clean open error (exit 1, never panic 101).
            let raw_errno = err.raw_os_error();
            assert!(
                err.kind() == ErrorKind::InvalidInput || matches!(raw_errno, Some(84 | 92)),
                "unexpected error creating non-UTF-8 filename inside private dir: {err} (raw: {raw_errno:?})"
            );
            let (code, _, stderr) =
                run_mhd_rlvr_os_args([OsStr::new("verify"), path.as_os_str()], &[]);
            assert_eq!(code, 1, "expected clean open error, stderr: {stderr}");
            assert!(!stderr.contains("panicked"), "stderr: {stderr}");
        }
    }
}
