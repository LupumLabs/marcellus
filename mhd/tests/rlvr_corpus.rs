//! Adversarial trust-boundary corpus suite for `mhd::rlvr`.
//!
//! Exercises hostile, malformed, boundary-size, and tampered inputs across every public
//! parsing and verification surface: binary `Transcript::decode_bytes`, strict JSON
//! `Action::from_json`, `RolloutRecord::from_jsonl_line`, `compare_suite_reports`, and the
//! stateful `RlvrSession::handle_line` protocol machine.

use mhd::rlvr::{
    Action, BaselinePolicy, BenchmarkSuite, Difficulty, EvalSplit, MAX_COIL_DRIVES,
    MAX_DATASET_LINE_BYTES, MAX_DESIGN_CELLS, MAX_JSON_BYTES, MAX_JSON_DEPTH,
    MAX_PROTOCOL_LINE_BYTES, MAX_SESSION_CURRICULA, MAX_SESSION_ENVS, MAX_TRANSCRIPT_ACTIONS,
    RlvrEnv, RlvrError, RlvrSession, RolloutRecord, SolverProposal, SplitOrigin, TaskKind,
    Transcript, compare_suite_reports, derive_split_seed, replay_and_verify,
};

#[test]
fn transcript_binary_decoder_rejects_all_malformed_and_bit_flipped_corpus_inputs() {
    // 1. Truncated headers (0..54 bytes) and bad magic/versions.
    for len in 0..54 {
        let buf = vec![0u8; len];
        assert!(matches!(
            Transcript::decode_bytes(&buf),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }
    for bad_magic in [*b"MHDRLVR\x01", *b"MHDRLVR\x03", *b"\0\0\0\0\0\0\0\0"] {
        let mut buf = vec![0u8; 54];
        buf[..8].copy_from_slice(&bad_magic);
        assert!(matches!(
            Transcript::decode_bytes(&buf),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }

    // Build a valid canonical header helper (54 bytes, 0 actions).
    let make_header = |kind: u8, diff: u8, action_count: u32| {
        let mut buf = Vec::with_capacity(64);
        buf.extend_from_slice(b"MHDRLVR\x02");
        buf.push(kind);
        buf.push(diff);
        buf.extend_from_slice(&7u64.to_le_bytes());
        buf.extend_from_slice(&[0xab; 32]);
        buf.extend_from_slice(&action_count.to_le_bytes());
        buf
    };

    // 2. Invalid TaskKind tags (5..=255) and Difficulty tags (3..=255).
    for kind in 5u8..=255 {
        let buf = make_header(kind, 0, 0);
        assert!(matches!(
            Transcript::decode_bytes(&buf),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }
    for diff in 3u8..=255 {
        let buf = make_header(0, diff, 0);
        assert!(matches!(
            Transcript::decode_bytes(&buf),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }

    // 3. Oversized action counts (checked specifically for cap rejection, not EOF) and trailing garbage.
    for count in [(MAX_TRANSCRIPT_ACTIONS as u32) + 1, u32::MAX] {
        let buf = make_header(0, 0, count);
        assert!(matches!(
            Transcript::decode_bytes(&buf),
            Err(RlvrError::InvalidTranscript("action count exceeds cap"))
        ));
    }
    let mut trailing = make_header(0, 0, 0);
    trailing.push(0x00);
    assert!(matches!(
        Transcript::decode_bytes(&trailing),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // 4. Nonfinite IEEE-754 float bit patterns rejected in AdaptiveStep, MaterialProfile, StokesStep.
    let nonfinite_bits = [
        f64::NAN.to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff0_0000_0000_0001u64, // signaling NaN
    ];
    for bits in nonfinite_bits {
        // AdaptiveStep with nonfinite timestep
        let mut b = make_header(0, 0, 1);
        b.push(0); // AdaptiveStep
        b.extend_from_slice(&bits.to_le_bytes()); // timestep
        b.push(0); // Picard
        b.extend_from_slice(&1.0f64.to_le_bytes()); // relaxation
        assert!(matches!(
            Transcript::decode_bytes(&b),
            Err(RlvrError::InvalidTranscript(_))
        ));

        // StokesStep with nonfinite induction component
        let mut s = make_header(4, 0, 1);
        s.push(4); // StokesStep
        s.extend_from_slice(&0.1f64.to_le_bytes());
        s.extend_from_slice(&0.0f64.to_le_bytes());
        s.extend_from_slice(&bits.to_le_bytes());
        s.extend_from_slice(&0.0f64.to_le_bytes());
        s.push(0);
        assert!(matches!(
            Transcript::decode_bytes(&s),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }

    // 5. Invalid action tags, invalid boolean flag, oversized coil drives, oversized design cells.
    for bad_tag in [5u8, 127, 255] {
        let mut b = make_header(0, 0, 1);
        b.push(bad_tag);
        assert!(matches!(
            Transcript::decode_bytes(&b),
            Err(RlvrError::InvalidTranscript(_))
        ));
    }
    let mut bad_bool = make_header(2, 0, 1);
    bad_bool.push(2); // BranchWitness
    bad_bool.extend_from_slice(&4u32.to_le_bytes());
    bad_bool.push(2); // invalid bool
    assert!(matches!(
        Transcript::decode_bytes(&bad_bool),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Complete at-cap control vs cap-plus-one payload for DrivenStep (wire width is u8 for drive count).
    let build_driven_wire = |drive_count: u8| {
        let mut buf = make_header(1, 0, 1);
        buf.push(1); // DrivenStep
        buf.extend_from_slice(&0.04f64.to_le_bytes());
        buf.push(0); // Picard
        buf.extend_from_slice(&1.0f64.to_le_bytes());
        buf.push(drive_count);
        for _ in 0..drive_count {
            buf.push(0); // axis
            buf.extend_from_slice(&[1u8, 0, 0]); // wavevector i8x3
            buf.extend_from_slice(&0.1f64.to_le_bytes()); // amplitude
            buf.extend_from_slice(&0.0f64.to_le_bytes()); // phase_rad
        }
        buf
    };
    let ok_drives = build_driven_wire(MAX_COIL_DRIVES as u8);
    assert!(Transcript::decode_bytes(&ok_drives).is_ok());
    let bad_drives = build_driven_wire((MAX_COIL_DRIVES as u8) + 1);
    assert!(matches!(
        Transcript::decode_bytes(&bad_drives),
        Err(RlvrError::InvalidTranscript("coil drive count exceeds cap"))
    ));

    // Complete at-cap control vs cap-plus-one payload for MaterialProfile (wire width is u32).
    let build_cells_wire = |cell_count: u32| {
        let mut buf = make_header(3, 0, 1);
        buf.push(3); // MaterialProfile
        buf.extend_from_slice(&0.01f64.to_le_bytes());
        buf.extend_from_slice(&cell_count.to_le_bytes());
        for _ in 0..cell_count {
            buf.extend_from_slice(&0.5f64.to_le_bytes());
        }
        buf
    };
    let ok_cells = build_cells_wire(MAX_DESIGN_CELLS as u32);
    assert!(Transcript::decode_bytes(&ok_cells).is_ok());
    let bad_cells = build_cells_wire((MAX_DESIGN_CELLS as u32) + 1);
    assert!(matches!(
        Transcript::decode_bytes(&bad_cells),
        Err(RlvrError::InvalidTranscript(
            "material profile length exceeds cap"
        ))
    ));

    // 6. Flipping EVERY single byte offset in a real verified encoded transcript must be caught
    //    by either decode_bytes or replay_and_verify (digest mismatch).
    let mut env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 7).unwrap();
    let _ = env
        .step(Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        })
        .unwrap();
    let canonical = env.transcript().unwrap().encode_bytes().unwrap();
    for offset in 0..canonical.len() {
        let mut flipped = canonical.clone();
        flipped[offset] ^= 0x01;
        match Transcript::decode_bytes(&flipped) {
            Err(_) => {}
            Ok(t) => {
                assert!(
                    replay_and_verify(&t).is_err(),
                    "single-bit flip at offset {offset} escaped both decoder and digest verification"
                );
            }
        }
    }
}

#[test]
fn action_json_parser_rejects_adversarial_corpus_and_respects_all_caps() {
    let deep_arrays = format!(
        "{}{}",
        "[".repeat(MAX_JSON_DEPTH + 2),
        "]".repeat(MAX_JSON_DEPTH + 2)
    );
    let deep_objects = format!(
        "{}0{}",
        "{\"a\":".repeat(MAX_JSON_DEPTH + 2),
        "}".repeat(MAX_JSON_DEPTH + 2)
    );
    let oversized_input = " ".repeat(MAX_JSON_BYTES + 1);
    let too_many_cells = format!(
        "{{\"kind\":\"material_profile\",\"timestep\":0.01,\"hall_coefficients\":[{}]}}",
        ["0.5"; MAX_DESIGN_CELLS + 1].join(",")
    );
    let too_many_drives = format!(
        "{{\"kind\":\"driven_step\",\"timestep\":0.04,\"solver\":{{\"kind\":\"picard\"}},\"relaxation\":1.0,\"drives\":[{}]}}",
        ["{\"axis\":0,\"wavevector\":[1,0,0],\"amplitude\":0.1,\"phase_rad\":0.0}";
            MAX_COIL_DRIVES + 1]
            .join(",")
    );

    let hostile_cases: Vec<&str> = vec![
        "",
        "   ",
        "null",
        "[]",
        "42",
        "\"branch_witness\"",
        &deep_arrays,
        &deep_objects,
        &oversized_input,
        &too_many_cells,
        &too_many_drives,
        // Duplicate object key
        r#"{"kind":"branch_witness","slabs":4,"slabs":4,"attach_point":true}"#,
        // Unknown extra field
        r#"{"kind":"branch_witness","slabs":4,"attach_point":true,"extra":1}"#,
        // Trailing token
        r#"{"kind":"branch_witness","slabs":4,"attach_point":true} 1"#,
        // Non-JSON whitespace (NBSP, form feed, vertical tab)
        "\u{00a0}{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}",
        "\x0c{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}",
        "\x0b{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}",
        // Numeric edge cases & invalid RFC 8259 numbers
        r#"{"kind":"adaptive_step","timestep":1e309,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":-1e309,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":+0.01,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":.01,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":01,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":1.,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":1e,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":NaN,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        r#"{"kind":"adaptive_step","timestep":Infinity,"solver":{"kind":"picard"},"relaxation":1.0}"#,
        // Lone UTF-16 surrogates & unescaped control characters in strings
        "{\"kind\":\"\\uD800\"}",
        "{\"kind\":\"\\uDC00\"}",
        "{\"kind\":\"branch_witness\n\"}",
        "{\"kind\":\"branch_witness\x01\"}",
        // Out-of-range integer fields (u8 / i8 overflow)
        r#"{"kind":"adaptive_step","timestep":0.01,"solver":{"kind":"newton","krylov_dim":256},"relaxation":1.0}"#,
        r#"{"kind":"driven_step","timestep":0.04,"solver":{"kind":"picard"},"relaxation":1.0,"drives":[{"axis":256,"wavevector":[1,0,0],"amplitude":0.1,"phase_rad":0.0}]}"#,
        r#"{"kind":"driven_step","timestep":0.04,"solver":{"kind":"picard"},"relaxation":1.0,"drives":[{"axis":0,"wavevector":[128,0,0],"amplitude":0.1,"phase_rad":0.0}]}"#,
        r#"{"kind":"stokes_step","timestep":0.1,"induction":[0,1],"anderson_depth":0}"#,
        r#"{"kind":"stokes_step","timestep":0.1,"induction":[0,1,0],"anderson_depth":256}"#,
    ];

    for case in hostile_cases {
        assert!(
            Action::from_json(case).is_err(),
            "hostile Action JSON unexpectedly accepted: {case:?}"
        );
    }

    // Domain-invalid u8 values (such as axis=3) parse as valid JSON Actions and are refused
    // structurally by RlvrEnv::step with VerdictKind::InvalidAction.
    let bad_axis = Action::from_json(
        r#"{"kind":"driven_step","timestep":0.04,"solver":{"kind":"picard"},"relaxation":1.0,"drives":[{"axis":3,"wavevector":[1,0,0],"amplitude":0.1,"phase_rad":0.0}]}"#,
    )
    .unwrap();
    let mut env = RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 3).unwrap();
    let out = env.step(bad_axis).unwrap();
    assert_eq!(out.verdict, mhd::rlvr::VerdictKind::InvalidAction);
}

#[test]
fn rollout_record_and_suite_comparison_reject_forged_and_mismatched_inputs() {
    let origin = SplitOrigin {
        split: EvalSplit::Test,
        index: 0,
    };
    let seed = derive_split_seed(
        origin.split,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        origin.index,
    );
    let mut env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, seed).unwrap();
    let _ = env
        .step(Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        })
        .unwrap();
    let rec = RolloutRecord::from_env(&env, Some(origin)).unwrap();
    let good_line = rec.to_jsonl_line().unwrap();

    // Mutate individual fields in the JSONL record and verify strict rejection.
    let bad_version = good_line.replacen("\"schema_version\":1", "\"schema_version\":2", 1);
    let bad_seed_str =
        good_line.replacen(&format!("\"seed_str\":\"{seed}\""), "\"seed_str\":\"0\"", 1);
    let bad_split = good_line.replacen("\"split\":\"test\"", "\"split\":\"train\"", 1);
    let bad_kind = good_line.replacen(
        "\"task_kind\":\"branch_witness_synthesis\"",
        "\"task_kind\":\"adaptive_whistler\"",
        1,
    );
    let bad_verdict_cancelled =
        good_line.replacen("\"verdict\":\"certified\"", "\"verdict\":\"cancelled\"", 1);
    let bad_steps = good_line.replacen("\"steps_refused\":0", "\"steps_refused\":1", 1);
    let bad_neg_err = good_line.replacen(
        &format!(
            "\"worst_certified_error\":{}",
            rec.verdict.worst_certified_error
        ),
        "\"worst_certified_error\":-0.001",
        1,
    );
    let trailing_rec = format!("{good_line} 0");
    let nbsp_rec = format!("\u{00a0}{good_line}");
    let huge_rec = " ".repeat(MAX_DATASET_LINE_BYTES + 1);

    for bad in [
        bad_version.as_str(),
        bad_seed_str.as_str(),
        bad_split.as_str(),
        bad_kind.as_str(),
        bad_verdict_cancelled.as_str(),
        bad_steps.as_str(),
        bad_neg_err.as_str(),
        trailing_rec.as_str(),
        nbsp_rec.as_str(),
        huge_rec.as_str(),
    ] {
        assert!(
            RolloutRecord::from_jsonl_line(bad).is_err(),
            "hostile RolloutRecord JSONL unexpectedly accepted"
        );
    }

    // Suite comparison: forward, reverse (regression), self, credit-only improvement, and
    // neither-verified / undefined-credit-ratio cases.
    let test_suite = BenchmarkSuite::all_families(EvalSplit::Test, Difficulty::Easy, 1).unwrap();
    let val_suite =
        BenchmarkSuite::all_families(EvalSplit::Validation, Difficulty::Easy, 1).unwrap();
    let zero_report = test_suite
        .evaluate_parallel(2, |e, o| BaselinePolicy::ZeroControl.act(e, o))
        .unwrap();
    let heur_report = test_suite
        .evaluate_parallel(2, |e, o| BaselinePolicy::HeuristicClosedLoop.act(e, o))
        .unwrap();
    let val_report = val_suite
        .evaluate_parallel(2, |e, o| BaselinePolicy::HeuristicClosedLoop.act(e, o))
        .unwrap();

    // Forward comparison: ZeroControl -> HeuristicClosedLoop.
    let cmp = compare_suite_reports(&zero_report, &heur_report).unwrap();
    assert_eq!(cmp.split, EvalSplit::Test);
    assert_eq!(cmp.total_episodes, 5);
    assert_eq!(cmp.baseline_verified, zero_report.verified_episodes);
    assert_eq!(cmp.candidate_verified, 5);
    assert_eq!(cmp.lost_verified, 0);
    assert_eq!(cmp.neither_verified, 0);
    assert_eq!(cmp.both_verified, zero_report.verified_episodes);
    assert_eq!(cmp.gained_verified, 5 - zero_report.verified_episodes);
    assert!(cmp.gained_verified > 0);
    assert!(!cmp.has_regressions());
    assert!(cmp.is_strict_improvement());
    let cmp_json = cmp.to_json().unwrap();
    assert!(cmp_json.contains("\"split\":\"test\""));
    assert!(cmp_json.contains("\"has_regressions\":false"));
    assert!(cmp_json.contains("\"is_strict_improvement\":true"));
    assert!(cmp_json.contains(&cmp.comparison_digest.to_hex()));

    // Reverse comparison: HeuristicClosedLoop -> ZeroControl detects verified regressions.
    let rev = compare_suite_reports(&heur_report, &zero_report).unwrap();
    assert_eq!(rev.gained_verified, 0);
    assert_eq!(rev.lost_verified, cmp.gained_verified);
    assert_eq!(rev.both_verified, cmp.both_verified);
    assert_eq!(rev.neither_verified, 0);
    assert!(rev.pass_rate_delta < 0.0);
    assert!(rev.has_regressions());
    assert!(!rev.is_strict_improvement());

    // Self comparison: zero regressions, zero gains, ratio == 1.0, not a strict improvement.
    let self_cmp = compare_suite_reports(&heur_report, &heur_report).unwrap();
    assert_eq!(self_cmp.gained_verified, 0);
    assert_eq!(self_cmp.lost_verified, 0);
    assert_eq!(self_cmp.both_verified, 5);
    assert_eq!(self_cmp.neither_verified, 0);
    assert_eq!(self_cmp.pass_rate_delta, 0.0);
    assert_eq!(self_cmp.both_verified_credit_ratio, Some(1.0));
    assert!(!self_cmp.has_regressions());
    assert!(!self_cmp.is_strict_improvement());

    // Credit-only strict improvement: both policies verify AdaptiveWhistler Easy, but taking
    // larger certified steps (dt=0.01 vs dt=0.0025) uses strictly fewer work credits.
    let whistler_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![mhd::rlvr::SuiteTaskSpec {
            kind: TaskKind::AdaptiveWhistler,
            difficulty: Difficulty::Easy,
            count: 1,
        }],
    )
    .unwrap();
    let slow_whistler = whistler_suite
        .evaluate(|_, _| Action::AdaptiveStep {
            timestep: 0.0025,
            solver: SolverProposal::Newton { krylov_dim: 4 },
            relaxation: 1.0,
        })
        .unwrap();
    let fast_whistler = whistler_suite
        .evaluate(|_, _| Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Newton { krylov_dim: 4 },
            relaxation: 1.0,
        })
        .unwrap();
    let credit_cmp = compare_suite_reports(&slow_whistler, &fast_whistler).unwrap();
    assert_eq!(credit_cmp.gained_verified, 0);
    assert_eq!(credit_cmp.lost_verified, 0);
    assert_eq!(credit_cmp.both_verified, 1);
    assert!(credit_cmp.both_verified_candidate_credits < credit_cmp.both_verified_baseline_credits);
    assert!(credit_cmp.both_verified_credit_ratio.unwrap() < 1.0);
    assert!(!credit_cmp.has_regressions());
    assert!(credit_cmp.is_strict_improvement());

    // Neither-verified & undefined credit ratio (`None`): both policies fail MaterialWaveDesign.
    let mat_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![mhd::rlvr::SuiteTaskSpec {
            kind: TaskKind::MaterialWaveDesign,
            difficulty: Difficulty::Easy,
            count: 1,
        }],
    )
    .unwrap();
    let fail_mat = mat_suite
        .evaluate(|e, o| BaselinePolicy::ZeroControl.act(e, o))
        .unwrap();
    let neither_cmp = compare_suite_reports(&fail_mat, &fail_mat).unwrap();
    assert_eq!(neither_cmp.both_verified, 0);
    assert_eq!(neither_cmp.neither_verified, 1);
    assert_eq!(neither_cmp.both_verified_credit_ratio, None);
    assert!(!neither_cmp.has_regressions());
    assert!(!neither_cmp.is_strict_improvement());

    // Comparing reports from different splits fails closed.
    assert!(matches!(
        compare_suite_reports(&zero_report, &val_report),
        Err(RlvrError::InvalidTask)
    ));

    // Tampering with episode verdict invalidates suite_digest -> DigestMismatch.
    let mut tampered_ep = heur_report.clone();
    tampered_ep.episodes[0].verdict.total_work_credits = tampered_ep.episodes[0]
        .verdict
        .total_work_credits
        .saturating_add(1);
    assert!(matches!(
        compare_suite_reports(&zero_report, &tampered_ep),
        Err(RlvrError::DigestMismatch { .. })
    ));

    // Tampering with aggregate pass_rate while keeping suite_digest intact -> InvalidTask.
    let mut tampered_summary = heur_report.clone();
    tampered_summary.pass_rate = 0.0;
    assert!(matches!(
        compare_suite_reports(&zero_report, &tampered_summary),
        Err(RlvrError::InvalidTask)
    ));

    // Externally constructed reports with impossible episode verdicts (0 steps, credits > budget,
    // out-of-range progress, negative target_error, or oversized families vec) must fail closed
    // even before digest comparison.
    let mut zero_steps_rep = fail_mat.clone();
    zero_steps_rep.episodes[0].verdict.steps_attempted = 0;
    zero_steps_rep.episodes[0].verdict.steps_accepted = 0;
    zero_steps_rep.episodes[0].verdict.steps_refused = 0;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &zero_steps_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut over_budget_rep = fail_mat.clone();
    over_budget_rep.episodes[0].verdict.total_work_credits = u64::MAX;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &over_budget_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut bad_progress_rep = fail_mat.clone();
    bad_progress_rep.episodes[0]
        .verdict
        .terminal_objective
        .progress = 1.5;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &bad_progress_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut neg_target_err_rep = fail_mat.clone();
    neg_target_err_rep.episodes[0]
        .verdict
        .terminal_objective
        .target_error = -0.1;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &neg_target_err_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut over_steps_rep = fail_mat.clone();
    over_steps_rep.episodes[0].verdict.steps_attempted = 10_000;
    over_steps_rep.episodes[0].verdict.steps_accepted = 0;
    over_steps_rep.episodes[0].verdict.steps_refused = 10_000;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &over_steps_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut neg_margin_rep = fail_mat.clone();
    neg_margin_rep.episodes[0]
        .verdict
        .terminal_objective
        .certificate_margin = -0.1;
    assert!(matches!(
        compare_suite_reports(&fail_mat, &neg_margin_rep),
        Err(RlvrError::InvalidTask)
    ));

    let mut oversized_families = fail_mat.clone();
    oversized_families.families = vec![fail_mat.families[0]; 32];
    assert!(matches!(
        compare_suite_reports(&fail_mat, &oversized_families),
        Err(RlvrError::InvalidTask)
    ));
}

#[test]
fn session_protocol_fuzz_corpus_preserves_invariants_and_never_panics() {
    let mut sess = RlvrSession::new();

    // Correlation ID boundary checks: 128-byte string accepted, 129-byte rejected, u64::MAX accepted.
    let id128 = "x".repeat(128);
    let id129 = "x".repeat(129);
    assert!(
        sess.handle_line(&format!("{{\"id\":\"{id128}\",\"cmd\":\"list_envs\"}}"))
            .contains("\"ok\":true")
    );
    assert!(
        sess.handle_line(&format!("{{\"id\":\"{id129}\",\"cmd\":\"list_envs\"}}"))
            .contains("\"ok\":false")
    );
    assert!(
        sess.handle_line(r#"{"id":18446744073709551615,"cmd":"list_envs"}"#)
            .contains("\"id\":18446744073709551615")
    );
    assert!(
        sess.handle_line(r#"{"id":-1,"cmd":"list_envs"}"#)
            .contains("\"ok\":false")
    );
    assert!(
        sess.handle_line(r#"{"id":1.5,"cmd":"list_envs"}"#)
            .contains("\"ok\":false")
    );
    let over_line = " ".repeat(MAX_PROTOCOL_LINE_BYTES + 1);
    assert!(sess.handle_line(&over_line).contains("line_too_long"));

    // Deterministic XorShift64 state-machine fuzz sequence across all session commands.
    let mut rng = 0x9e37_79b9_7f4a_7c15u64;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    let kinds = [
        "adaptive_whistler",
        "resistive_control",
        "branch_witness_synthesis",
        "material_wave_design",
        "stokes_shear_control",
    ];
    let mut last_hex = String::new();

    for step in 0..140u64 {
        let r = next_u64();
        let env_id = (r % 12) + 1;
        let cid = ((r >> 8) % 4) + 1;
        let kind = kinds[(r as usize) % kinds.len()];
        let line = match (r >> 16) % 21 {
            0 => format!(
                "{{\"id\":{step},\"cmd\":\"create\",\"kind\":\"{kind}\",\"difficulty\":\"easy\",\"split\":\"train\",\"index\":{}}}",
                r % 64
            ),
            1 => format!("{{\"cmd\":\"reset\",\"env_id\":{env_id}}}"),
            2 => format!(
                "{{\"cmd\":\"fork\",\"env_id\":{env_id},\"count\":{}}}",
                (r % 3)
            ),
            3 => format!(
                "{{\"cmd\":\"step\",\"env_id\":{env_id},\"action\":{{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}}}}"
            ),
            4 => {
                format!("{{\"cmd\":\"step\",\"env_id\":{env_id},\"normalized_action\":[0.0,0.0]}}")
            }
            5 => format!(
                "{{\"cmd\":\"step_batch\",\"env_ids\":[{env_id},{}],\"actions\":[{{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}},{{\"kind\":\"branch_witness\",\"slabs\":0,\"attach_point\":false}}],\"max_threads\":2}}",
                (env_id % 12) + 1
            ),
            6 => format!("{{\"cmd\":\"verdict\",\"env_id\":{env_id}}}"),
            7 => format!("{{\"cmd\":\"export_transcript\",\"env_id\":{env_id}}}"),
            8 => format!("{{\"cmd\":\"export_record\",\"env_id\":{env_id}}}"),
            9 => format!("{{\"cmd\":\"verify_transcript\",\"transcript_hex\":\"{last_hex}\"}}"),
            10 => format!(
                "{{\"cmd\":\"verify_transcript_batch\",\"transcripts_hex\":[\"{last_hex}\"],\"max_threads\":2}}"
            ),
            11 => format!(
                "{{\"cmd\":\"baseline_action\",\"env_id\":{env_id},\"policy\":\"heuristic_closed_loop\"}}"
            ),
            12 => r#"{"cmd":"curriculum_create","split":"train","window_size":2,"promote_min_verified":2,"demote_max_verified":0}"#.to_owned(),
            13 => format!(
                "{{\"cmd\":\"curriculum_next\",\"curriculum_id\":{cid},\"kind\":\"{kind}\"}}"
            ),
            14 => format!(
                "{{\"cmd\":\"curriculum_record\",\"curriculum_id\":{cid},\"env_id\":{env_id}}}"
            ),
            15 => format!("{{\"cmd\":\"curriculum_status\",\"curriculum_id\":{cid}}}"),
            16 => format!("{{\"cmd\":\"curriculum_close\",\"curriculum_id\":{cid}}}"),
            17 => format!(
                "{{\"cmd\":\"score_group\",\"env_ids\":[{env_id}],\"scheme\":\"binary_verified\",\"advantage_mode\":\"grpo\"}}"
            ),
            18 => format!("{{\"cmd\":\"close\",\"env_id\":{env_id}}}"),
            19 => r#"{"cmd":"list_envs"}"#.to_owned(),
            _ => r#"{"cmd":"describe_schema"}"#.to_owned(),
        };

        let resp = sess.handle_line(&line);
        assert!(
            resp.starts_with('{') && resp.ends_with('}'),
            "non-object response at step {step}: {resp}"
        );
        assert!(
            resp.contains("\"ok\":true") || resp.contains("\"ok\":false"),
            "missing ok flag at step {step}: {resp}"
        );
        assert!(sess.len() <= MAX_SESSION_ENVS);
        assert!(sess.curriculum_len() <= MAX_SESSION_CURRICULA);

        if let Some(pos) = resp.find("\"transcript_hex\":\"") {
            let start = pos + "\"transcript_hex\":\"".len();
            if let Some(end_rel) = resp[start..].find('"') {
                last_hex = resp[start..start + end_rel].to_owned();
            }
        }
    }

    // Exercise evaluate_baseline and a full clean create -> step -> verdict -> close lifecycle
    // directly on the fuzzed session to confirm continued usability after hostile traffic.
    let eval_resp = sess.handle_line(
        r#"{"cmd":"evaluate_baseline","split":"test","policy":"heuristic_closed_loop","specs":[{"kind":"branch_witness_synthesis","difficulty":"easy","count":1}]}"#,
    );
    assert!(
        eval_resp.contains("\"ok\":true") && eval_resp.contains("\"verified_episodes\":1"),
        "fuzzed session failed evaluate_baseline: {eval_resp}"
    );
    let post_create = sess.handle_line(
        r#"{"cmd":"create","kind":"branch_witness_synthesis","difficulty":"easy","seed":99}"#,
    );
    assert!(
        post_create.contains("\"ok\":true"),
        "create failed: {post_create}"
    );
    let id_marker = "\"env_id\":";
    let id_start = post_create.find(id_marker).unwrap() + id_marker.len();
    let id_end = post_create[id_start..]
        .find(|c: char| !c.is_ascii_digit())
        .unwrap()
        + id_start;
    let new_env_id: u64 = post_create[id_start..id_end].parse().unwrap();
    let post_step = sess.handle_line(&format!(
        "{{\"cmd\":\"step\",\"env_id\":{new_env_id},\"action\":{{\"kind\":\"branch_witness\",\"slabs\":4,\"attach_point\":true}}}}"
    ));
    assert!(post_step.contains("\"ok\":true") && post_step.contains("\"done\":true"));
    let post_verdict =
        sess.handle_line(&format!("{{\"cmd\":\"verdict\",\"env_id\":{new_env_id}}}"));
    assert!(post_verdict.contains("\"ok\":true") && post_verdict.contains("\"verified\":true"));
    assert!(
        sess.handle_line(&format!("{{\"cmd\":\"close\",\"env_id\":{new_env_id}}}"))
            .contains("\"ok\":true")
    );
}
