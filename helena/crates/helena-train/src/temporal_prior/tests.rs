use std::num::NonZeroU32;
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use std::path::Path;

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use helena::AnyLatent;
use helena::{
    Continuous, Error, Fingerprint, FrameSeq, Latent, SampleRate, TimeBase, provenance::sha256_hex,
};
use rand::SeedableRng;
use rand::rngs::StdRng;

use super::{TemporalPriorCorpus, TemporalPriorSequence, TemporalPriorSplit};

fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(32).unwrap(),
    )
}

fn synth_latent(frames: usize, dim: usize, phase_offset: f32, tb: TimeBase) -> Latent<Continuous> {
    let mut values = Vec::with_capacity(frames * dim);
    for t in 0..frames {
        let tf = t as f32;
        for c in 0..dim {
            let freq = 0.09 + 0.02 * (c as f32);
            let v = (tf * freq + phase_offset + 0.3 * (c as f32)).sin() * 0.6;
            values.push(v);
        }
    }
    Latent::<Continuous>::new(FrameSeq::new(frames, dim, values).unwrap(), tb)
}

fn mk_seq(
    id: &str,
    sess: &str,
    split: TemporalPriorSplit,
    latent: Latent<Continuous>,
) -> TemporalPriorSequence {
    TemporalPriorSequence::new(id, sess, split, latent).unwrap()
}

#[test]
fn corpus_enforces_session_disjointness_clock_bounds_and_export_verification() {
    let tb = clock();
    let other_tb = TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(64).unwrap(),
    );
    let ckpt_meta_fp: Fingerprint = sha256_hex(b"ckpt-meta").parse().unwrap();
    let weights_fp: Fingerprint = sha256_hex(b"ckpt-weights").parse().unwrap();
    let codec_fp = Fingerprint::combine(&[ckpt_meta_fp, weights_fp]);

    // Whitespace / noncanonical identifiers fail closed so `"sess-a "` cannot evade disjointness.
    assert!(matches!(
        TemporalPriorSequence::new(
            "s1",
            "sess-a ",
            TemporalPriorSplit::Train,
            synth_latent(32, 4, 0.0, tb),
        ),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorSequence::new(
            " s1",
            "sess-a",
            TemporalPriorSplit::Train,
            synth_latent(32, 4, 0.0, tb),
        ),
        Err(Error::Validation(_))
    ));

    // Constructor invariants: zero frames, dim > MAX_PRIOR_LATENT_DIM, empty/single-split
    // corpora, duplicate sequence IDs, and mixed latent dimensions all fail closed.
    let zero_frame = Latent::<Continuous>::new(FrameSeq::new(0, 4, Vec::new()).unwrap(), tb);
    assert!(matches!(
        TemporalPriorSequence::new("zero", "sess-a", TemporalPriorSplit::Train, zero_frame),
        Err(Error::Validation(_))
    ));
    let wide_dim = helena_model::MAX_PRIOR_LATENT_DIM + 1;
    let over_dim = Latent::<Continuous>::new(
        FrameSeq::new(2, wide_dim, vec![0.0; 2 * wide_dim]).unwrap(),
        tb,
    );
    assert!(matches!(
        TemporalPriorSequence::new("wide", "sess-a", TemporalPriorSplit::Train, over_dim),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(codec_fp, Vec::new(), None),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![mk_seq(
                "t1",
                "sess-a",
                TemporalPriorSplit::Train,
                synth_latent(16, 4, 0.0, tb)
            )],
            None,
        ),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![mk_seq(
                "e1",
                "sess-b",
                TemporalPriorSplit::Eval,
                synth_latent(16, 4, 0.0, tb)
            )],
            None,
        ),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![
                mk_seq(
                    "dup",
                    "sess-a",
                    TemporalPriorSplit::Train,
                    synth_latent(16, 4, 0.0, tb)
                ),
                mk_seq(
                    "dup",
                    "sess-b",
                    TemporalPriorSplit::Eval,
                    synth_latent(16, 4, 0.5, tb)
                ),
            ],
            None,
        ),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![
                mk_seq(
                    "t1",
                    "sess-a",
                    TemporalPriorSplit::Train,
                    synth_latent(16, 4, 0.0, tb)
                ),
                mk_seq(
                    "e1",
                    "sess-b",
                    TemporalPriorSplit::Eval,
                    synth_latent(16, 8, 0.5, tb)
                ),
            ],
            None,
        ),
        Err(Error::Shape { .. })
    ));

    // In-memory aggregate element ceiling accepts exact boundary (16 == 16) and
    // rejects exceeding it by one element (16 > 15).
    let exact_seqs = || {
        vec![
            mk_seq(
                "t1",
                "sess-a",
                TemporalPriorSplit::Train,
                synth_latent(4, 2, 0.0, tb),
            ),
            mk_seq(
                "e1",
                "sess-b",
                TemporalPriorSplit::Eval,
                synth_latent(4, 2, 0.5, tb),
            ),
        ]
    };
    assert!(
        TemporalPriorCorpus::from_sequences_with_element_limit(codec_fp, exact_seqs(), None, 16)
            .is_ok()
    );
    let over_cap =
        TemporalPriorCorpus::from_sequences_with_element_limit(codec_fp, exact_seqs(), None, 15)
            .unwrap_err();
    assert!(
        matches!(over_cap, Error::Validation(ref msg) if msg.contains("temporal prior corpus exceeds element ceiling")),
        "expected in-memory element ceiling error, got {over_cap:?}"
    );

    // Shared session, clock mismatch, and out-of-bound latent fail closed.
    let overlap = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "s1",
                "shared",
                TemporalPriorSplit::Train,
                synth_latent(32, 4, 0.0, tb),
            ),
            mk_seq(
                "s2",
                "shared",
                TemporalPriorSplit::Eval,
                synth_latent(32, 4, 0.5, tb),
            ),
        ],
        None,
    );
    assert!(matches!(overlap, Err(Error::Validation(_))));

    let bad_clock = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "s1",
                "sess-a",
                TemporalPriorSplit::Train,
                synth_latent(32, 4, 0.0, tb),
            ),
            mk_seq(
                "s2",
                "sess-b",
                TemporalPriorSplit::Eval,
                synth_latent(32, 4, 0.5, other_tb),
            ),
        ],
        None,
    );
    assert!(matches!(bad_clock, Err(Error::ClockMismatch { .. })));

    let out_of_bound = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "s1",
                "sess-a",
                TemporalPriorSplit::Train,
                synth_latent(32, 4, 0.0, tb),
            ),
            mk_seq(
                "s2",
                "sess-b",
                TemporalPriorSplit::Eval,
                synth_latent(32, 4, 0.5, tb),
            ),
        ],
        Some(0.1),
    );
    assert!(matches!(out_of_bound, Err(Error::Validation(_))));

    // Default MAX_PRIOR_LOSS_INPUT_ABS ceiling accepts exact boundary (1e6), rejects
    // values above it with `None`, and rejects caller-supplied bounds above it.
    let limit = helena_model::MAX_PRIOR_LOSS_INPUT_ABS;
    let at_limit = Latent::<Continuous>::new(
        FrameSeq::new(2, 2, vec![limit, -limit, 0.0, 1.0]).unwrap(),
        tb,
    );
    let over_limit = Latent::<Continuous>::new(
        FrameSeq::new(2, 2, vec![limit + 1.0, 0.0, 0.0, 0.0]).unwrap(),
        tb,
    );
    assert!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![
                mk_seq(
                    "ok-tr",
                    "sess-a",
                    TemporalPriorSplit::Train,
                    at_limit.clone()
                ),
                mk_seq(
                    "ok-ev",
                    "sess-b",
                    TemporalPriorSplit::Eval,
                    at_limit.clone()
                ),
            ],
            None,
        )
        .is_ok()
    );
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![
                mk_seq("hi-tr", "sess-a", TemporalPriorSplit::Train, over_limit),
                mk_seq(
                    "hi-ev",
                    "sess-b",
                    TemporalPriorSplit::Eval,
                    at_limit.clone()
                ),
            ],
            None,
        ),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        TemporalPriorCorpus::from_sequences(
            codec_fp,
            vec![
                mk_seq(
                    "cb-tr",
                    "sess-a",
                    TemporalPriorSplit::Train,
                    at_limit.clone()
                ),
                mk_seq("cb-ev", "sess-b", TemporalPriorSplit::Eval, at_limit),
            ],
            Some(limit + 1.0),
        ),
        Err(Error::Validation(_))
    ));

    // Published CLI vae-export-latents schema (`training` / `held_out`) round-trip
    // and tamper rejections (codec provenance, recording custody, report consistency,
    // manifest, sequence, symlinks, path aliases, canonical content dedup, element cap).
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    {
        let root = tempfile::tempdir().unwrap();
        let seq_dir = root.path().join("sequences");
        std::fs::create_dir(&seq_dir).unwrap();

        let train_bytes =
            serde_json::to_vec(&AnyLatent::from(synth_latent(40, 4, 0.1, tb))).unwrap();
        let eval_bytes =
            serde_json::to_vec(&AnyLatent::from(synth_latent(40, 4, 1.1, tb))).unwrap();
        std::fs::write(seq_dir.join("000_train.json"), &train_bytes).unwrap();
        std::fs::write(seq_dir.join("001_eval.json"), &eval_bytes).unwrap();

        let train_hex = sha256_hex(&train_bytes)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let eval_hex = sha256_hex(&eval_bytes)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let codec_hex = codec_fp
            .to_string()
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let evidence_hex = sha256_hex(b"evidence")
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let raw_a = sha256_hex(b"audio-a-raw");
        let norm_a = sha256_hex(b"audio-a-norm");
        let raw_b = sha256_hex(b"audio-b-raw");
        let norm_b = sha256_hex(b"audio-b-norm");

        let write_export_with_report = |manifest: &serde_json::Value,
                                        mutate_report: &dyn Fn(&mut serde_json::Value)|
         -> (Vec<u8>, Vec<u8>, Vec<u8>) {
            let manifest_bytes = serde_json::to_vec_pretty(manifest).unwrap();
            let manifest_fp_str = sha256_hex(&manifest_bytes);
            let manifest_hex = manifest_fp_str.strip_prefix("sha256:").unwrap().to_owned();
            let seq_arr = manifest["sequences"].as_array().unwrap();
            let report_seqs: Vec<serde_json::Value> = seq_arr
                .iter()
                .enumerate()
                .map(|(idx, s)| {
                    let audio_path = if idx == 0 {
                        "recordings/a.flac"
                    } else {
                        "recordings/b.flac"
                    };
                    serde_json::json!({
                        "id": s["id"],
                        "source": s["source"],
                        "session": s["session"],
                        "population": s["population"],
                        "audio_path": audio_path,
                        "start_frame": 0,
                        "frames": 1_280,
                        "path": s["path"],
                        "fingerprint": format!("sha256:{}", s["sha256"].as_str().unwrap())
                    })
                })
                .collect();
            let mut report = serde_json::json!({
                "method": "vae_continuous_latent_export_v1",
                "region_coordinate_space": "experiment_sample_rate_frames_after_resampling",
                "checkpoint_metadata_fingerprint": ckpt_meta_fp.to_string(),
                "weights_fingerprint": weights_fp.to_string(),
                "manifest_fingerprint": manifest_fp_str,
                "codec_artifact_fingerprint": format!("sha256:{codec_hex}"),
                "codec_evidence_fingerprint": format!("sha256:{evidence_hex}"),
                "sample_rate": 48_000,
                "channels": 2,
                "latent_stride": 32,
                "audio_frames_per_sequence": 1_280,
                "latent_frames_per_sequence": 40,
                "latent_dim": 4,
                "total_latent_values": seq_arr.len() * 40 * 4,
                "input_audio": [
                    {
                        "path": "recordings/a.flac",
                        "fingerprint": raw_a,
                        "normalized_fingerprint": norm_a,
                        "source_sample_rate": 48_000,
                        "source_channels": 2,
                        "source_frames": 4_096,
                        "normalized_frames": 4_096
                    },
                    {
                        "path": "recordings/b.flac",
                        "fingerprint": raw_b,
                        "normalized_fingerprint": norm_b,
                        "source_sample_rate": 48_000,
                        "source_channels": 2,
                        "source_frames": 4_096,
                        "normalized_frames": 4_096
                    }
                ],
                "sequences": report_seqs
            });
            mutate_report(&mut report);
            let report_bytes = serde_json::to_vec_pretty(&report).unwrap();
            let report_hex = sha256_hex(&report_bytes)
                .strip_prefix("sha256:")
                .unwrap()
                .to_owned();
            let completion = serde_json::json!({
                "schema_version": 1,
                "manifest": "latent-history-manifest.json",
                "manifest_sha256": manifest_hex,
                "report": "latent-export-report.json",
                "report_sha256": report_hex
            });
            let completion_bytes = serde_json::to_vec(&completion).unwrap();
            std::fs::write(
                root.path().join("latent-history-manifest.json"),
                &manifest_bytes,
            )
            .unwrap();
            std::fs::write(root.path().join("latent-export-report.json"), &report_bytes).unwrap();
            std::fs::write(root.path().join("completed"), &completion_bytes).unwrap();
            (manifest_bytes, report_bytes, completion_bytes)
        };
        let write_consistent_export =
            |manifest: &serde_json::Value| write_export_with_report(manifest, &|_| {});

        let manifest = serde_json::json!({
            "schema_version": 1,
            "codec_artifact_sha256": codec_hex,
            "codec_evidence_sha256": evidence_hex,
            "sequences": [
                {
                    "id": "seq-train",
                    "source": "src-a",
                    "session": "sess-a",
                    "population": "training",
                    "path": "sequences/000_train.json",
                    "sha256": train_hex
                },
                {
                    "id": "seq-eval",
                    "source": "src-b",
                    "session": "sess-b",
                    "population": "held_out",
                    "path": "sequences/001_eval.json",
                    "sha256": eval_hex
                }
            ]
        });
        let (manifest_bytes, report_bytes, completion_bytes) = write_consistent_export(&manifest);

        let loaded =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0)).unwrap();
        assert_eq!(loaded.total_frames(TemporalPriorSplit::Train), 40);
        assert_eq!(loaded.total_frames(TemporalPriorSplit::Eval), 40);
        assert_eq!(loaded.latent_dim(), 4);
        assert_eq!(
            loaded.sequences(TemporalPriorSplit::Train)[0].session_id(),
            "sess-a"
        );
        assert_eq!(
            loaded.sequences(TemporalPriorSplit::Eval)[0].session_id(),
            "sess-b"
        );

        let load_err = |dir: &Path| {
            assert!(TemporalPriorCorpus::load_from_export_dir(dir, &codec_fp, Some(4.0)).is_err());
        };

        // Invalid max_abs_latent fails before opening nonexistent directories.
        let missing_dir = root.path().join("does-not-exist");
        assert!(matches!(
            TemporalPriorCorpus::load_from_export_dir(&missing_dir, &codec_fp, Some(f32::NAN)),
            Err(Error::Validation(_))
        ));

        // Declared-total preflight rejects oversized export (320 > 100) before reading sequences,
        // and exact sequence-count boundary (2 <= 2 succeeds, 2 > 1 fails) is enforced.
        assert!(
            TemporalPriorCorpus::load_from_export_dir_with_limits(
                root.path(),
                &codec_fp,
                Some(4.0),
                super::MAX_CORPUS_ELEMENTS,
                2,
            )
            .is_ok()
        );
        std::fs::remove_file(seq_dir.join("001_eval.json")).unwrap();
        let seq_cap_err = TemporalPriorCorpus::load_from_export_dir_with_limits(
            root.path(),
            &codec_fp,
            Some(4.0),
            super::MAX_CORPUS_ELEMENTS,
            1,
        )
        .unwrap_err();
        assert!(
            matches!(seq_cap_err, Error::Validation(ref msg) if msg.contains("exceeding maximum 1")),
            "expected sequence-count ceiling error, got {seq_cap_err:?}"
        );
        let cap_err = TemporalPriorCorpus::load_from_export_dir_with_limits(
            root.path(),
            &codec_fp,
            Some(4.0),
            100,
            super::MAX_EXPORT_SEQUENCES,
        )
        .unwrap_err();
        assert!(
            matches!(cap_err, Error::Validation(ref msg) if msg.contains("latent export exceeds corpus element ceiling")),
            "expected preflight element-cap error, got {cap_err:?}"
        );
        std::fs::write(seq_dir.join("001_eval.json"), &eval_bytes).unwrap();

        // Real public MAX_EXPORT_SEQUENCES + 1 (4,097) compact manifest fits under 1 MiB
        // with total_latent_values = 4,097 << MAX_CORPUS_ELEMENTS and fails closed on
        // sequence count before opening any sequence file.
        {
            let big_dir = tempfile::tempdir().unwrap();
            let n = super::MAX_EXPORT_SEQUENCES + 1;
            let zero_hex = "0".repeat(64);
            let zero_fp = format!("sha256:{zero_hex}");
            let m_seqs: Vec<serde_json::Value> = (0..n)
                .map(|i| {
                    serde_json::json!({
                        "id": format!("s{i}"),
                        "source": "a",
                        "session": "s",
                        "population": "training",
                        "path": format!("sequences/s{i}"),
                        "sha256": zero_hex
                    })
                })
                .collect();
            let big_manifest = serde_json::json!({
                "schema_version": 1,
                "codec_artifact_sha256": codec_hex,
                "codec_evidence_sha256": evidence_hex,
                "sequences": m_seqs
            });
            let big_manifest_bytes = serde_json::to_vec(&big_manifest).unwrap();
            assert!(big_manifest_bytes.len() < (1 << 20));
            let big_manifest_fp = sha256_hex(&big_manifest_bytes);
            let big_manifest_hex = big_manifest_fp.strip_prefix("sha256:").unwrap().to_owned();
            let r_seqs: Vec<serde_json::Value> = (0..n)
                .map(|i| {
                    serde_json::json!({
                        "id": format!("s{i}"),
                        "source": "a",
                        "session": "s",
                        "population": "training",
                        "audio_path": "a.flac",
                        "start_frame": (i as u64) * 32,
                        "frames": 32,
                        "path": format!("sequences/s{i}"),
                        "fingerprint": zero_fp
                    })
                })
                .collect();
            let big_report = serde_json::json!({
                "method": "vae_continuous_latent_export_v1",
                "region_coordinate_space": "experiment_sample_rate_frames_after_resampling",
                "checkpoint_metadata_fingerprint": ckpt_meta_fp.to_string(),
                "weights_fingerprint": weights_fp.to_string(),
                "manifest_fingerprint": big_manifest_fp,
                "codec_artifact_fingerprint": format!("sha256:{codec_hex}"),
                "codec_evidence_fingerprint": format!("sha256:{evidence_hex}"),
                "sample_rate": 48_000,
                "channels": 2,
                "latent_stride": 32,
                "audio_frames_per_sequence": 32,
                "latent_frames_per_sequence": 1,
                "latent_dim": 1,
                "total_latent_values": n,
                "input_audio": [{
                    "path": "a.flac",
                    "fingerprint": raw_a,
                    "normalized_fingerprint": norm_a,
                    "source_sample_rate": 48_000,
                    "source_channels": 2,
                    "source_frames": n * 32,
                    "normalized_frames": n * 32
                }],
                "sequences": r_seqs
            });
            let big_report_bytes = serde_json::to_vec(&big_report).unwrap();
            let big_report_hex = sha256_hex(&big_report_bytes)
                .strip_prefix("sha256:")
                .unwrap()
                .to_owned();
            let big_comp = serde_json::json!({
                "schema_version": 1,
                "manifest": "latent-history-manifest.json",
                "manifest_sha256": big_manifest_hex,
                "report": "latent-export-report.json",
                "report_sha256": big_report_hex
            });
            std::fs::write(
                big_dir.path().join("latent-history-manifest.json"),
                &big_manifest_bytes,
            )
            .unwrap();
            std::fs::write(
                big_dir.path().join("latent-export-report.json"),
                &big_report_bytes,
            )
            .unwrap();
            std::fs::write(
                big_dir.path().join("completed"),
                serde_json::to_vec(&big_comp).unwrap(),
            )
            .unwrap();
            let big_err =
                TemporalPriorCorpus::load_from_export_dir(big_dir.path(), &codec_fp, Some(4.0))
                    .unwrap_err();
            assert!(
                matches!(big_err, Error::Validation(ref msg) if msg.contains("exceeding maximum 4096")),
                "expected MAX_EXPORT_SEQUENCES preflight rejection, got {big_err:?}"
            );
        }

        // Wrong expected codec fingerprint fails closed.
        let wrong_codec: Fingerprint = sha256_hex(b"other-codec").parse().unwrap();
        assert!(
            TemporalPriorCorpus::load_from_export_dir(root.path(), &wrong_codec, Some(4.0))
                .is_err()
        );

        // Missing report and isolated digest-binding rejections (valid JSON with
        // trailing whitespace for completion->report and completion->manifest, plus
        // valid mismatched report.manifest_fingerprint with updated report digest).
        let report_path = root.path().join("latent-export-report.json");
        let manifest_path = root.path().join("latent-history-manifest.json");
        std::fs::remove_file(&report_path).unwrap();
        load_err(root.path());
        let mut ws_report = report_bytes.clone();
        ws_report.push(b'\n');
        std::fs::write(&report_path, &ws_report).unwrap();
        let rep_dig_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(rep_dig_err, Error::Validation(ref msg) if msg.contains("latent export report digest")),
            "expected report digest mismatch, got {rep_dig_err:?}"
        );
        std::fs::write(&report_path, &report_bytes).unwrap();

        let mut ws_manifest = manifest_bytes.clone();
        ws_manifest.push(b'\n');
        std::fs::write(&manifest_path, &ws_manifest).unwrap();
        let man_dig_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(man_dig_err, Error::Validation(ref msg) if msg.contains("latent export manifest digest")),
            "expected manifest digest mismatch, got {man_dig_err:?}"
        );
        std::fs::write(&manifest_path, &manifest_bytes).unwrap();

        let bogus_manifest_fp = sha256_hex(b"other-manifest");
        let _ = write_export_with_report(&manifest, &move |r| {
            r["manifest_fingerprint"] = serde_json::json!(bogus_manifest_fp);
        });
        let rep_man_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(rep_man_err, Error::Validation(ref msg) if msg.contains("report manifest_fingerprint")),
            "expected report->manifest fingerprint mismatch, got {rep_man_err:?}"
        );
        let _ = write_consistent_export(&manifest);

        let mut tampered_seq = train_bytes.clone();
        tampered_seq.push(b' ');
        std::fs::write(seq_dir.join("000_train.json"), &tampered_seq).unwrap();
        load_err(root.path());
        std::fs::write(seq_dir.join("000_train.json"), &train_bytes).unwrap();

        #[cfg(unix)]
        {
            let outside = tempfile::tempdir().unwrap();
            for (name, path, payload) in [
                ("ext-report.json", &report_path, report_bytes.as_slice()),
                (
                    "ext-seq.json",
                    &seq_dir.join("000_train.json"),
                    train_bytes.as_slice(),
                ),
                (
                    "ext-manifest.json",
                    &root.path().join("latent-history-manifest.json"),
                    manifest_bytes.as_slice(),
                ),
            ] {
                let ext = outside.path().join(name);
                std::fs::write(&ext, payload).unwrap();
                std::fs::remove_file(path).unwrap();
                std::os::unix::fs::symlink(&ext, path).unwrap();
                load_err(root.path());
                std::fs::remove_file(path).unwrap();
                std::fs::write(path, payload).unwrap();
            }
            let link_parent = tempfile::tempdir().unwrap();
            let sym_dir = link_parent.path().join("sym-export");
            std::os::unix::fs::symlink(root.path(), &sym_dir).unwrap();
            load_err(&sym_dir);
        }

        // Oversized completion record fails closed.
        let mut big_completion = completion_bytes.clone();
        big_completion.resize(2048, b' ');
        std::fs::write(root.path().join("completed"), &big_completion).unwrap();
        load_err(root.path());
        std::fs::write(root.path().join("completed"), &completion_bytes).unwrap();

        // Noncanonical path aliases of the eval file (with distinct content and valid digest)
        // isolate canonical path validation rather than duplicate-content rejection.
        for alias in ["sequences/./001_eval.json", "sequences//001_eval.json"] {
            let mut alias_manifest = manifest.clone();
            alias_manifest["sequences"][1]["path"] = serde_json::json!(alias);
            let _ = write_consistent_export(&alias_manifest);
            let err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
            assert!(
                matches!(err, Error::Validation(ref msg) if msg.contains("canonical")),
                "expected canonical path validation error for {alias:?}, got {err:?}"
            );
        }

        // Duplicate canonical path fails with duplicate-path validation error.
        let mut dup_path = manifest.clone();
        dup_path["sequences"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "id": "seq-dup-path",
                "source": "src-a",
                "session": "sess-a",
                "population": "training",
                "path": "sequences/000_train.json",
                "sha256": train_hex
            }));
        let _ = write_consistent_export(&dup_path);
        let dup_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(dup_err, Error::Validation(ref msg) if msg.contains("duplicate sequence path")),
            "expected duplicate path validation error, got {dup_err:?}"
        );

        // One session assigned to conflicting sources across distinct recordings fails closed.
        let extra_bytes =
            serde_json::to_vec(&AnyLatent::from(synth_latent(40, 4, 2.2, tb))).unwrap();
        std::fs::write(seq_dir.join("002_extra.json"), &extra_bytes).unwrap();
        let extra_hex = sha256_hex(&extra_bytes)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let raw_c = sha256_hex(b"audio-c-raw");
        let norm_c = sha256_hex(b"audio-c-norm");
        let mut conflict_src = manifest.clone();
        conflict_src["sequences"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "id": "seq-extra",
                "source": "src-conflict",
                "session": "sess-a",
                "population": "training",
                "path": "sequences/002_extra.json",
                "sha256": extra_hex
            }));
        let _ = write_export_with_report(&conflict_src, &move |r| {
            r["input_audio"]
                .as_array_mut()
                .unwrap()
                .push(serde_json::json!({
                    "path": "recordings/c.flac",
                    "fingerprint": raw_c,
                    "normalized_fingerprint": norm_c,
                    "source_sample_rate": 48_000,
                    "source_channels": 2,
                    "source_frames": 4_096,
                    "normalized_frames": 4_096
                }));
            r["sequences"][2]["audio_path"] = serde_json::json!("recordings/c.flac");
        });
        let src_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(src_err, Error::Validation(ref msg) if msg.contains("multiple sources")),
            "expected session-to-source conflict error, got {src_err:?}"
        );

        // Overlapping recording regions on the same training recording fail closed.
        let mut overlap_reg = manifest.clone();
        overlap_reg["sequences"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "id": "seq-overlap",
                "source": "src-a",
                "session": "sess-a",
                "population": "training",
                "path": "sequences/002_extra.json",
                "sha256": extra_hex
            }));
        let _ = write_export_with_report(&overlap_reg, &|r| {
            r["sequences"][2]["audio_path"] = serde_json::json!("recordings/a.flac");
            r["sequences"][2]["start_frame"] = serde_json::json!(640);
        });
        let ov_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(ov_err, Error::Validation(ref msg) if msg.contains("overlapping recording regions")),
            "expected overlapping regions error, got {ov_err:?}"
        );
        std::fs::remove_file(seq_dir.join("002_extra.json")).unwrap();

        let mut bad_pop = manifest.clone();
        bad_pop["sequences"][0]["population"] = serde_json::json!("train");
        let _ = write_consistent_export(&bad_pop);
        load_err(root.path());

        // Non-overlapping excerpts from the SAME recording assigned to opposite splits
        // isolate `recording_owner` enforcement (adjacent [0..1280) and [1280..2560)).
        let _ = write_export_with_report(&manifest, &|r| {
            r["sequences"][1]["audio_path"] = serde_json::json!("recordings/a.flac");
            r["sequences"][1]["start_frame"] = serde_json::json!(1_280);
        });
        let rec_owner_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(rec_owner_err, Error::Validation(ref msg) if msg.contains("inconsistent source/session/population")),
            "expected recording ownership error for disjoint excerpts across splits, got {rec_owner_err:?}"
        );

        // Distinct recordings with identical source & session across opposite splits
        // isolate export session-disjointness (passes recording ownership & content dedup).
        let mut shared_sess_manifest = manifest.clone();
        shared_sess_manifest["sequences"][1]["source"] = serde_json::json!("src-a");
        shared_sess_manifest["sequences"][1]["session"] = serde_json::json!("sess-a");
        let _ = write_consistent_export(&shared_sess_manifest);
        let shared_sess_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(shared_sess_err, Error::Validation(ref msg) if msg.contains("share recording session")),
            "expected export shared-session rejection, got {shared_sess_err:?}"
        );

        // Internally consistent report declarations that disagree with decoded sequence
        // clock (sample_rate, stride) and latent_dim isolate the decoded-sequence checks.
        let _ = write_export_with_report(&manifest, &|r| {
            r["sample_rate"] = serde_json::json!(44_100);
            r["input_audio"][0]["source_sample_rate"] = serde_json::json!(44_100);
            r["input_audio"][1]["source_sample_rate"] = serde_json::json!(44_100);
        });
        let rate_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(rate_err, Error::Validation(ref msg) if msg.contains("clock (")),
            "expected decoded sample_rate mismatch, got {rate_err:?}"
        );

        let _ = write_export_with_report(&manifest, &|r| {
            r["latent_stride"] = serde_json::json!(64);
            r["audio_frames_per_sequence"] = serde_json::json!(2_560);
            r["sequences"][0]["frames"] = serde_json::json!(2_560);
            r["sequences"][1]["frames"] = serde_json::json!(2_560);
        });
        let stride_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(stride_err, Error::Validation(ref msg) if msg.contains("clock (")),
            "expected decoded latent_stride mismatch, got {stride_err:?}"
        );

        let _ = write_export_with_report(&manifest, &|r| {
            r["latent_dim"] = serde_json::json!(8);
            r["total_latent_values"] = serde_json::json!(2 * 40 * 8);
        });
        let dim_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(dim_err, Error::Validation(ref msg) if msg.contains("disagreeing with report latent_dim")),
            "expected decoded latent_dim mismatch, got {dim_err:?}"
        );

        // Isolated recording-fingerprint deduplication tests: duplicate raw fingerprint
        // (distinct normalized fingerprint) and duplicate normalized fingerprint (distinct
        // raw fingerprint, non-overlapping regions) each fail with their own guard.
        let raw_a_copy = raw_a.clone();
        let _ = write_export_with_report(&manifest, &move |r| {
            r["input_audio"][1]["fingerprint"] = serde_json::json!(raw_a_copy);
            r["sequences"][1]["start_frame"] = serde_json::json!(1_280);
        });
        let dup_raw_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(dup_raw_err, Error::Validation(ref msg) if msg.contains("duplicate raw fingerprint")),
            "expected duplicate raw fingerprint error, got {dup_raw_err:?}"
        );

        let norm_a_copy = norm_a.clone();
        let _ = write_export_with_report(&manifest, &move |r| {
            r["input_audio"][1]["normalized_fingerprint"] = serde_json::json!(norm_a_copy);
            r["sequences"][1]["start_frame"] = serde_json::json!(1_280);
        });
        let dup_norm_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(dup_norm_err, Error::Validation(ref msg) if msg.contains("duplicate normalized_fingerprint")),
            "expected duplicate normalized_fingerprint error, got {dup_norm_err:?}"
        );

        // Digest-consistent report contradictions (including channel provenance) fail closed:
        let wrong_evidence = sha256_hex(b"other-evidence");
        let wrong_weights = sha256_hex(b"other-weights");
        for mutate in [
            Box::new(|r: &mut serde_json::Value| {
                r.as_object_mut().unwrap().remove("weights_fingerprint");
            }) as Box<dyn Fn(&mut serde_json::Value)>,
            Box::new(|r| {
                r.as_object_mut().unwrap().remove("channels");
            }),
            Box::new(|r| r["channels"] = serde_json::json!(0)),
            Box::new(|r| r["channels"] = serde_json::json!(3)),
            Box::new(|r| r["input_audio"][0]["source_channels"] = serde_json::json!(1)),
            Box::new(move |r: &mut serde_json::Value| {
                r["weights_fingerprint"] = serde_json::json!(wrong_weights);
            }),
            Box::new(move |r: &mut serde_json::Value| {
                r["codec_evidence_fingerprint"] = serde_json::json!(wrong_evidence);
            }),
            Box::new(|r| r["region_coordinate_space"] = serde_json::json!("source_frames")),
            Box::new(|r| r["input_audio"][0]["source_frames"] = serde_json::json!(1_000)),
            Box::new(|r| r["sequences"][0]["source"] = serde_json::json!("wrong-source")),
            Box::new(|r| r["total_latent_values"] = serde_json::json!(999)),
            // Aliased relative recording path (`recordings/./a.flac`) assigned to opposite split.
            Box::new(|r| {
                r["input_audio"][1]["path"] = serde_json::json!("recordings/./a.flac");
                r["sequences"][1]["audio_path"] = serde_json::json!("recordings/./a.flac");
            }),
            // Audio duration disagrees with latent_frames_per_sequence * latent_stride.
            Box::new(|r| r["audio_frames_per_sequence"] = serde_json::json!(1_024)),
            // Excerpt end exceeds recording normalized_frames.
            Box::new(|r| r["sequences"][0]["start_frame"] = serde_json::json!(3_500)),
            // Sequence referencing an audio_path absent from input_audio.
            Box::new(|r| {
                r["sequences"][1]["audio_path"] = serde_json::json!("recordings/unknown.flac");
            }),
        ] {
            let _ = write_export_with_report(&manifest, mutate.as_ref());
            load_err(root.path());
        }
        let _ = write_consistent_export(&manifest);

        // Identical canonical latent content with DISTINCT serialized JSON bytes
        // (pretty-printed + `-0.0` vs `+0.0`) and valid recomputed digest fails closed.
        let mut train_pos_zero = synth_latent(40, 4, 0.1, tb)
            .into_parts()
            .0
            .values()
            .to_vec();
        train_pos_zero[0] = 0.0_f32;
        let mut train_neg_zero = train_pos_zero.clone();
        train_neg_zero[0] = -0.0_f32;
        let z_pos_bytes = serde_json::to_vec(&AnyLatent::from(Latent::<Continuous>::new(
            FrameSeq::new(40, 4, train_pos_zero).unwrap(),
            tb,
        )))
        .unwrap();
        let z_neg_pretty = serde_json::to_vec_pretty(&AnyLatent::from(Latent::<Continuous>::new(
            FrameSeq::new(40, 4, train_neg_zero).unwrap(),
            tb,
        )))
        .unwrap();
        assert_ne!(z_pos_bytes, z_neg_pretty);
        let z_pos_hex = sha256_hex(&z_pos_bytes)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        let z_neg_hex = sha256_hex(&z_neg_pretty)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        assert_ne!(z_pos_hex, z_neg_hex);
        std::fs::write(seq_dir.join("000_train.json"), &z_pos_bytes).unwrap();
        std::fs::write(seq_dir.join("002_copy.json"), &z_neg_pretty).unwrap();
        let mut dup_content = manifest.clone();
        dup_content["sequences"][0]["sha256"] = serde_json::json!(z_pos_hex);
        dup_content["sequences"][1]["path"] = serde_json::json!("sequences/002_copy.json");
        dup_content["sequences"][1]["sha256"] = serde_json::json!(z_neg_hex);
        let _ = write_consistent_export(&dup_content);
        let dup_content_err =
            TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
                .unwrap_err();
        assert!(
            matches!(dup_content_err, Error::Validation(ref msg) if msg.contains("duplicate canonical latent content")),
            "expected canonical content dedup error across distinct bytes/-0.0, got {dup_content_err:?}"
        );
        std::fs::write(seq_dir.join("000_train.json"), &train_bytes).unwrap();
        std::fs::remove_file(seq_dir.join("002_copy.json")).unwrap();

        // Discrete `"tokens"` payload is rejected at the variant tag before decoding
        // any token grid (even with a valid digest and otherwise valid export).
        let tokens_payload = br#"{"tokens":{"repr":{"codebooks":[[],[],[],[]]},"time_base":{"rate":48000,"stride":32}}}"#;
        let tokens_hex = sha256_hex(tokens_payload)
            .strip_prefix("sha256:")
            .unwrap()
            .to_owned();
        std::fs::write(seq_dir.join("003_tokens.json"), tokens_payload).unwrap();
        let mut tok_manifest = manifest.clone();
        tok_manifest["sequences"][1]["path"] = serde_json::json!("sequences/003_tokens.json");
        tok_manifest["sequences"][1]["sha256"] = serde_json::json!(tokens_hex);
        let _ = write_consistent_export(&tok_manifest);
        let tok_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(tok_err, Error::Validation(ref msg) if msg.contains("valid continuous latent")),
            "expected continuous-only variant rejection for tokens payload, got {tok_err:?}"
        );
        std::fs::remove_file(seq_dir.join("003_tokens.json")).unwrap();

        // Path traversal fails with canonical path validation (not missing-file Io).
        let mut bad_manifest = manifest;
        bad_manifest["sequences"][0]["path"] = serde_json::json!("../escape.json");
        let _ = write_consistent_export(&bad_manifest);
        let trav_err = TemporalPriorCorpus::load_from_export_dir(root.path(), &codec_fp, Some(4.0))
            .unwrap_err();
        assert!(
            matches!(trav_err, Error::Validation(ref msg) if msg.contains("canonical")),
            "expected canonical path validation error for traversal, got {trav_err:?}"
        );
    }
}

#[test]
fn sample_batch_skips_short_sequences_hits_last_start_and_weights_uniformly() {
    let tb = clock();
    let codec_fp: Fingerprint = sha256_hex(b"sample-batch-test").parse().unwrap();
    // Window length = seq_blocks (2) * block_frames (2) = 4 frames.
    // seq-short: 3 frames -> 0 eligible starts (skipped).
    // seq-one:   4 frames -> 1 eligible start (start 0 -> value 10.0).
    // seq-four:  7 frames -> 4 eligible starts (starts 0..=3 -> values 20.0..=23.0).
    // Total starts = 5: 1/5 from seq-one (10.0), 4/5 from seq-four (20..23).
    let make_ramp = |frames: usize, base: f32| {
        let vals: Vec<f32> = (0..frames).map(|t| base + t as f32).collect();
        Latent::<Continuous>::new(FrameSeq::new(frames, 1, vals).unwrap(), tb)
    };
    let corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq("short", "s1", TemporalPriorSplit::Train, make_ramp(3, 1.0)),
            mk_seq("one", "s1", TemporalPriorSplit::Train, make_ramp(4, 10.0)),
            mk_seq("four", "s1", TemporalPriorSplit::Train, make_ramp(7, 20.0)),
            mk_seq("eval", "s2", TemporalPriorSplit::Eval, make_ramp(8, 30.0)),
        ],
        Some(100.0),
    )
    .unwrap();
    assert_eq!(
        corpus
            .eligible_window_count(TemporalPriorSplit::Train, 2, 2)
            .unwrap(),
        5
    );

    let dev = helena_model::cpu_device();
    let mut rng = StdRng::seed_from_u64(12345);
    let batch = corpus
        .sample_batch(TemporalPriorSplit::Train, 2, 2, 2_000, &mut rng, &dev)
        .unwrap();
    let data = batch.into_data().try_into_vec::<f32>().unwrap();
    let mut counts = [0usize; 5]; // [10.0, 20.0, 21.0, 22.0, 23.0]
    for win in data.as_chunks::<4>().0 {
        let first = win[0];
        assert_eq!(win[1], first + 1.0);
        assert_eq!(win[2], first + 2.0);
        assert_eq!(win[3], first + 3.0);
        match first as i32 {
            10 => counts[0] += 1,
            20 => counts[1] += 1,
            21 => counts[2] += 1,
            22 => counts[3] += 1,
            23 => counts[4] += 1,
            other => panic!("unexpected start value {other} (short sequence leaked?)"),
        }
    }
    // Every eligible start (including final start 23.0) is sampled near 400 +/- 80.
    for (idx, &c) in counts.iter().enumerate() {
        assert!(
            (300..=500).contains(&c),
            "start bucket {idx} count {c} outside uniform expectation around 400"
        );
    }
}

#[test]
fn for_each_non_overlapping_batch_preserves_order_boundaries_truncation_and_errors() {
    let tb = clock();
    let codec_fp: Fingerprint = sha256_hex(b"non-overlapping-test").parse().unwrap();
    let make_ramp = |frames: usize, base: f32| {
        let vals: Vec<f32> = (0..frames).map(|t| base + t as f32).collect();
        Latent::<Continuous>::new(FrameSeq::new(frames, 1, vals).unwrap(), tb)
    };
    // Window length = seq_blocks (2) * block_frames (2) = 4 frames.
    // Eval sequences:
    //   ev-short: 3 frames -> 0 windows (skipped)
    //   ev-a:     9 frames -> 2 windows [10..14], [14..18] (tail frame 18 discarded, no cross-seq bleed)
    //   ev-b:     5 frames -> 1 window  [30..34] (tail frame 34 discarded)
    // Total = 3 windows; batch_size = 2 -> shapes [2, 2, 2, 1] then [1, 2, 2, 1].
    let corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq("tr", "s-tr", TemporalPriorSplit::Train, make_ramp(8, 0.0)),
            mk_seq(
                "ev-short",
                "s-ev",
                TemporalPriorSplit::Eval,
                make_ramp(3, 1.0),
            ),
            mk_seq("ev-a", "s-ev", TemporalPriorSplit::Eval, make_ramp(9, 10.0)),
            mk_seq("ev-b", "s-ev", TemporalPriorSplit::Eval, make_ramp(5, 30.0)),
        ],
        Some(100.0),
    )
    .unwrap();
    let dev = helena_model::cpu_device();

    let mut shapes = Vec::new();
    let mut windows = Vec::new();
    let count = corpus
        .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 2, 2, 2, 10, &dev, |batch| {
            shapes.push(batch.dims());
            let vals = batch.into_data().try_into_vec::<f32>().unwrap();
            for w in vals.as_chunks::<4>().0 {
                windows.push(*w);
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(count, 3);
    assert_eq!(shapes, vec![[2, 2, 2, 1], [1, 2, 2, 1]]);
    assert_eq!(
        windows,
        vec![
            [10.0, 11.0, 12.0, 13.0],
            [14.0, 15.0, 16.0, 17.0],
            [30.0, 31.0, 32.0, 33.0],
        ]
    );

    // `max_windows = 2` truncates strictly after 2 windows without emitting the third.
    let mut trunc_windows = Vec::new();
    let trunc_count = corpus
        .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 2, 2, 2, 2, &dev, |batch| {
            let vals = batch.into_data().try_into_vec::<f32>().unwrap();
            trunc_windows.extend_from_slice(vals.as_chunks::<4>().0);
            Ok(())
        })
        .unwrap();
    assert_eq!(trunc_count, 2);
    assert_eq!(
        trunc_windows,
        vec![[10.0, 11.0, 12.0, 13.0], [14.0, 15.0, 16.0, 17.0]]
    );

    // Callback error stops immediately on the first batch without invoking the second.
    let mut calls = 0usize;
    let err = corpus
        .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 2, 2, 2, 10, &dev, |_batch| {
            calls += 1;
            Err(Error::validation("stop on first batch"))
        })
        .unwrap_err();
    assert!(matches!(err, Error::Validation(_)));
    assert_eq!(calls, 1);

    // Asymmetric multichannel layout `[batch, seq_blocks=2, block_frames=3, latent_dim=2]`
    // verifies exact axis order (no block/sequence/channel transposition) for both APIs.
    let mut asym_vals = Vec::with_capacity(6 * 2);
    for t in 0..6 {
        asym_vals.push((t * 10 + 1) as f32);
        asym_vals.push((t * 10 + 2) as f32);
    }
    let asym_lat = Latent::<Continuous>::new(FrameSeq::new(6, 2, asym_vals.clone()).unwrap(), tb);
    let asym_corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq("tr", "s-tr", TemporalPriorSplit::Train, asym_lat.clone()),
            mk_seq("ev", "s-ev", TemporalPriorSplit::Eval, asym_lat),
        ],
        Some(100.0),
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(7);
    let sampled = asym_corpus
        .sample_batch(TemporalPriorSplit::Train, 3, 2, 1, &mut rng, &dev)
        .unwrap();
    assert_eq!(sampled.dims(), [1, 2, 3, 2]);
    assert_eq!(
        sampled.into_data().try_into_vec::<f32>().unwrap(),
        asym_vals
    );

    let mut streamed_dims = None;
    let mut streamed_vals = None;
    let streamed_n = asym_corpus
        .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 3, 2, 1, 4, &dev, |b| {
            streamed_dims = Some(b.dims());
            streamed_vals = Some(b.into_data().try_into_vec::<f32>().unwrap());
            Ok(())
        })
        .unwrap();
    assert_eq!(streamed_n, 1);
    assert_eq!(streamed_dims, Some([1, 2, 3, 2]));
    assert_eq!(streamed_vals.as_deref(), Some(asym_vals.as_slice()));

    // Fail-closed limits: zero dimensions, overflow, workload ceiling, and ineligible split.
    assert!(
        asym_corpus
            .eligible_window_count(TemporalPriorSplit::Train, 0, 2)
            .is_err()
    );
    assert!(
        asym_corpus
            .eligible_window_count(TemporalPriorSplit::Train, 2, 0)
            .is_err()
    );
    assert!(
        asym_corpus
            .eligible_window_count(TemporalPriorSplit::Train, usize::MAX, 2)
            .is_err()
    );
    assert!(
        asym_corpus
            .sample_batch(TemporalPriorSplit::Train, 3, 2, 0, &mut rng, &dev)
            .is_err()
    );
    assert!(
        asym_corpus
            .sample_batch(TemporalPriorSplit::Train, 0, 2, 1, &mut rng, &dev)
            .is_err()
    );
    assert!(
        asym_corpus
            .sample_batch(TemporalPriorSplit::Train, 3, 2, 10_000_000, &mut rng, &dev)
            .is_err()
    );
    assert!(
        asym_corpus
            .sample_batch(TemporalPriorSplit::Train, 4, 2, 1, &mut rng, &dev)
            .is_err()
    );
    assert!(
        asym_corpus
            .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 3, 2, 0, 1, &dev, |_| Ok(()))
            .is_err()
    );
    assert!(
        asym_corpus
            .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 3, 2, 1, 0, &dev, |_| Ok(()))
            .is_err()
    );
    assert!(
        asym_corpus
            .for_each_non_overlapping_batch(
                TemporalPriorSplit::Eval,
                3,
                2,
                10_000_000,
                1,
                &dev,
                |_| Ok(())
            )
            .is_err()
    );
    assert!(
        asym_corpus
            .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 4, 2, 1, 1, &dev, |_| Ok(()))
            .is_err()
    );

    // Device float-dtype gate admits F32 & F64 and rejects low-precision F16/BF16 defaults.
    // Genuine F64 batching + uninitialized-device rejection checks live in the isolated
    // `tests/temporal_prior_corpus_f64.rs` integration test process.
    assert!(super::corpus::require_full_precision_float_dtype(burn::tensor::DType::F32).is_ok());
    assert!(super::corpus::require_full_precision_float_dtype(burn::tensor::DType::F64).is_ok());
    assert!(matches!(
        super::corpus::require_full_precision_float_dtype(burn::tensor::DType::F16),
        Err(Error::Validation(ref msg)) if msg.contains("F32 or F64")
    ));
    assert!(matches!(
        super::corpus::require_full_precision_float_dtype(burn::tensor::DType::BF16),
        Err(Error::Validation(ref msg)) if msg.contains("F32 or F64")
    ));
}
