use super::*;

use crate::VaeParams;
use crate::checkpoint::{CheckpointMeta, stage_weights};
use crate::vae::{
    CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, DecoderCarrierConfig,
    DecoderCarrierLevel, DecoderFineDetailConfig, DecoderFineDetailHead, DecoderLatentSkipGain,
    ResidualMaximumAmplitude, ResidualProbeCheckpointMeta, VAE_META_FILE, Vae, VaeCheckpointMeta,
    VaeConfig, load_residual_probe, load_vae,
};

fn recipe(hex: &str) -> helena::RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{hex}"))).unwrap()
}

fn source_weights(tag: &str) -> helena::Fingerprint {
    helena::Fingerprint::of(tag).unwrap()
}

fn source_meta(config: VaeConfig, step: u64, weights_file: &str) -> VaeCheckpointMeta {
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", step, recipe(&"a".repeat(64)), weights_file)
            .unwrap(),
        config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}

#[test]
fn checkpoint_round_trips_through_keyed_weights_and_versioned_sidecar() {
    assert_checkpoint_roundtrip(matched_config());
}

#[test]
fn residual_probe_checkpoint_round_trips_with_source_identity() {
    let device = crate::cpu_device();
    device.seed(5);
    let config = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(4)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1]);
    let decoder = config.try_init_active_output(&device).unwrap();
    let input = signal(1, 2, 3);
    let expected = decoder.forward(input.clone()).unwrap();
    assert!(expected.clone().abs().max().into_scalar::<f32>() > 1e-6);

    let source_recipe = recipe(&"a".repeat(64));
    let source_vae = source_meta(matched_config(), 41, "weights-41.helw");
    let probe_recipe = recipe(&"b".repeat(64));
    let dir = tempfile::tempdir().unwrap();
    let saved = ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &decoder,
        source_vae,
        source_weights("source"),
        "probe",
        7,
        probe_recipe,
    )
    .unwrap();
    assert_eq!(saved.provenance.step, 7);

    let (loaded, decoder) = load_residual_probe(dir.path(), &probe_recipe, &device).unwrap();
    assert_eq!(loaded.provenance.step, 7);
    assert_eq!(loaded.source_vae.provenance.run_id, "source");
    assert_eq!(loaded.source_vae.provenance.step, 41);
    assert!(max_abs_diff(decoder.forward(input).unwrap(), expected) <= 1e-6);
    assert!(load_residual_probe(dir.path(), &source_recipe, &device).is_err());
}

#[test]
fn residual_probe_weights_cannot_overwrite_same_step_source_weights() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let source_config = matched_config();
    let source_vae = source_config.try_init(&device).unwrap();
    let (encoder, source_decoder, _) = source_vae.into_parts();
    let source_params = VaeParams::from_parts(encoder, source_decoder);
    let source_weights = stage_weights(dir.path(), &source_params, 7).unwrap();
    let source_recipe = recipe(&"a".repeat(64));
    let source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, source_recipe, source_weights).unwrap(),
        config: source_config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    source_meta.save(dir.path().join(VAE_META_FILE)).unwrap();
    let source_path = source_meta.provenance.resolve_weights(dir.path()).unwrap();
    let source_bytes = std::fs::read(&source_path).unwrap();
    let source_fingerprint = source_meta
        .provenance
        .weights_fingerprint(dir.path())
        .unwrap();

    let residual_config = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let residual = residual_config.try_init(&device).unwrap();
    let probe = ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &residual,
        source_meta,
        source_fingerprint,
        "probe",
        7,
        recipe(&"b".repeat(64)),
    )
    .unwrap();

    assert!(
        probe
            .provenance
            .weights_file
            .to_string_lossy()
            .starts_with("residual-probe-weights-")
    );
    assert_eq!(std::fs::read(&source_path).unwrap(), source_bytes);
    assert!(load_vae(dir.path(), &source_recipe, &device).is_ok());
    assert!(probe.verify_source_checkpoint(dir.path()).is_ok());

    device.seed(99);
    let replacement = matched_config().try_init(&device).unwrap();
    let (encoder, decoder, _) = replacement.into_parts();
    crate::save_weights(&VaeParams::from_parts(encoder, decoder), &source_path).unwrap();
    assert!(probe.verify_source_checkpoint(dir.path()).is_err());
}

#[test]
fn residual_probe_source_verification_preserves_precision_sensitive_covariance_weight() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let source_config = matched_config();
    let source_vae = source_config.try_init(&device).unwrap();
    let (encoder, source_decoder, _) = source_vae.into_parts();
    let source_params = VaeParams::from_parts(encoder, source_decoder);
    let source_weights = stage_weights(dir.path(), &source_params, 7).unwrap();
    let precise_weight = 1.0_f32.next_down();
    let mut source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe(&"a".repeat(64)), source_weights)
            .unwrap(),
        config: source_config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: Some(
            crate::VaeLatentSpread::new(0.05, 0.25)
                .unwrap()
                .with_covariance_weight(precise_weight)
                .unwrap(),
        ),
        free_bits: None,
        logvar_clamp: None,
    };
    source_meta.save(dir.path().join(VAE_META_FILE)).unwrap();
    let source_fingerprint = source_meta
        .provenance
        .weights_fingerprint(dir.path())
        .unwrap();

    let residual_config = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let residual = residual_config.try_init(&device).unwrap();
    let probe_recipe = recipe(&"b".repeat(64));
    ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &residual,
        source_meta.clone(),
        source_fingerprint,
        "probe",
        7,
        probe_recipe,
    )
    .unwrap();

    let reloaded = ResidualProbeCheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(
        reloaded
            .source_vae
            .latent_spread
            .unwrap()
            .covariance_weight()
            .unwrap()
            .to_bits(),
        precise_weight.to_bits()
    );
    assert!(reloaded.verify_source_checkpoint(dir.path()).is_ok());

    source_meta.latent_spread = Some(
        crate::VaeLatentSpread::new(0.05, 0.25)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    source_meta.save(dir.path().join(VAE_META_FILE)).unwrap();
    assert!(reloaded.verify_source_checkpoint(dir.path()).is_err());
}

#[test]
fn residual_probe_preserves_and_checks_synth_excitation() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let mut source_config = matched_config();
    source_config.synth = source_config
        .synth
        .with_excitation(crate::NoiseBandExcitation::IndependentPerBand);
    let source_vae = source_config.try_init(&device).unwrap();
    let (encoder, source_decoder, _) = source_vae.into_parts();
    let source_params = VaeParams::from_parts(encoder, source_decoder);
    let source_weights = stage_weights(dir.path(), &source_params, 7).unwrap();
    let mut source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe(&"a".repeat(64)), source_weights)
            .unwrap(),
        config: source_config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    source_meta.save(dir.path().join(VAE_META_FILE)).unwrap();
    let source_fingerprint = source_meta
        .provenance
        .weights_fingerprint(dir.path())
        .unwrap();

    let residual_config = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let residual = residual_config.try_init(&device).unwrap();
    ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &residual,
        source_meta.clone(),
        source_fingerprint,
        "probe",
        7,
        recipe(&"b".repeat(64)),
    )
    .unwrap();

    let reloaded = ResidualProbeCheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(
        reloaded.source_vae.config.synth.excitation,
        crate::NoiseBandExcitation::IndependentPerBand
    );
    assert!(reloaded.verify_source_checkpoint(dir.path()).is_ok());

    // Embedded sidecar must use the legacy-rejecting tagged synth format (missing
    // top-level `sample_rate`) so older probe readers cannot silently drop excitation.
    let probe_json: serde_json::Value = serde_json::from_slice(
        &std::fs::read(dir.path().join(crate::RESIDUAL_PROBE_META_FILE)).unwrap(),
    )
    .unwrap();
    let embedded_synth = probe_json
        .pointer("/meta/source_vae/config/synth")
        .expect("embedded synth object");
    assert_eq!(embedded_synth["excitation"], "independent_per_band");
    assert!(
        embedded_synth.get("sample_rate").is_none(),
        "tagged synth wire format must omit top-level sample_rate so legacy readers fail closed"
    );

    // Ambiguous flat independent sidecars and numeric excitation tags (standalone or
    // embedded) must fail closed.
    let flat_synth = {
        let mut flat = embedded_synth["synth"].clone();
        flat["excitation"] = serde_json::json!("independent_per_band");
        flat
    };
    let numeric_tag_synth = serde_json::json!({
        "excitation": 0,
        "synth": embedded_synth["synth"].clone(),
    });
    let long_ctrl_key = format!("bad\n\x1b[31m{}", "x".repeat(4_096));
    let mut nested_unknown_synth = embedded_synth.clone();
    nested_unknown_synth["synth"][&long_ctrl_key] = serde_json::json!(1);
    let mut nested_bad_num_synth = embedded_synth.clone();
    nested_bad_num_synth["synth"]["sample_rate"] = serde_json::json!(&long_ctrl_key);
    let bad_synth_string = serde_json::json!({
        "excitation": "independent_per_band",
        "synth": long_ctrl_key,
    });
    let orig_vae: serde_json::Value =
        serde_json::from_slice(&std::fs::read(dir.path().join(VAE_META_FILE)).unwrap()).unwrap();
    for bad_synth in [
        flat_synth,
        numeric_tag_synth,
        nested_unknown_synth,
        nested_bad_num_synth,
        bad_synth_string,
    ] {
        let mut bad_vae = orig_vae.clone();
        *bad_vae.pointer_mut("/meta/config/synth").unwrap() = bad_synth.clone();
        let bad_vae_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            bad_vae_dir.path().join(VAE_META_FILE),
            serde_json::to_vec(&bad_vae).unwrap(),
        )
        .unwrap();
        let vae_err = VaeCheckpointMeta::load_from_dir(bad_vae_dir.path())
            .unwrap_err()
            .to_string();
        assert!(
            vae_err.len() < 256 && !vae_err.chars().any(char::is_control),
            "standalone checkpoint error must stay bounded and control-free: {vae_err:?}"
        );

        let mut bad_probe = probe_json.clone();
        *bad_probe
            .pointer_mut("/meta/source_vae/config/synth")
            .unwrap() = bad_synth;
        let bad_probe_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            bad_probe_dir.path().join(crate::RESIDUAL_PROBE_META_FILE),
            serde_json::to_vec(&bad_probe).unwrap(),
        )
        .unwrap();
        let probe_err = ResidualProbeCheckpointMeta::load_from_dir(bad_probe_dir.path())
            .unwrap_err()
            .to_string();
        assert!(
            probe_err.len() < 256 && !probe_err.chars().any(char::is_control),
            "embedded probe error must stay bounded and control-free: {probe_err:?}"
        );
    }

    // Duplicate excitation keys in raw standalone checkpoint JSON must fail closed
    // before serde_json::Value normalization can collapse them.
    let dup_raw = std::fs::read_to_string(dir.path().join(VAE_META_FILE))
        .unwrap()
        .replace(
            "\"excitation\": \"independent_per_band\"",
            "\"excitation\": \"shared\", \"excitation\": \"independent_per_band\"",
        );
    let dup_dir = tempfile::tempdir().unwrap();
    std::fs::write(dup_dir.path().join(VAE_META_FILE), dup_raw).unwrap();
    assert!(VaeCheckpointMeta::load_from_dir(dup_dir.path()).is_err());

    // Legacy 8-element positional synth array inside a schema-2 VAE sidecar loads as Shared.
    let mut seq_vae = orig_vae;
    *seq_vae.pointer_mut("/meta/config/synth").unwrap() = serde_json::json!([
        source_meta.config.synth.sample_rate,
        source_meta.config.synth.channels,
        source_meta.config.synth.bands,
        source_meta.config.synth.filter_taps,
        source_meta.config.synth.hop,
        source_meta.config.synth.noise_len,
        source_meta.config.synth.low_hz,
        source_meta.config.synth.seed
    ]);
    let seq_dir = tempfile::tempdir().unwrap();
    std::fs::write(
        seq_dir.path().join(VAE_META_FILE),
        serde_json::to_vec(&seq_vae).unwrap(),
    )
    .unwrap();
    let loaded_seq = VaeCheckpointMeta::load_from_dir(seq_dir.path()).unwrap();
    assert_eq!(
        loaded_seq.config.synth.excitation,
        crate::NoiseBandExcitation::Shared
    );

    source_meta.config.synth = source_meta
        .config
        .synth
        .with_excitation(crate::NoiseBandExcitation::Shared);
    source_meta.save(dir.path().join(VAE_META_FILE)).unwrap();
    assert!(reloaded.verify_source_checkpoint(dir.path()).is_err());
}

#[test]
fn residual_probe_save_validates_before_writing() {
    let device = crate::cpu_device();
    let config = CausalResidualDecoderConfig::new(
        2,
        vec![CausalResidualDecoderStageConfig::new(4, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let decoder = config.try_init(&device).unwrap();
    let source = source_meta(matched_config(), 1, "weights-1.helw");
    let dir = tempfile::tempdir().unwrap();

    assert!(
        ResidualProbeCheckpointMeta::save_decoder(
            dir.path(),
            &decoder,
            source,
            source_weights("source"),
            "probe",
            1,
            recipe(&"b".repeat(64)),
        )
        .is_err()
    );
    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[test]
fn residual_probe_sidecar_derives_config_from_decoder() {
    let device = crate::cpu_device();
    let config = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let decoder = config.try_init(&device).unwrap();
    let source = source_meta(matched_config(), 1, "weights-1.helw");
    let dir = tempfile::tempdir().unwrap();
    let probe_recipe = recipe(&"b".repeat(64));

    let first = ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &decoder,
        source.clone(),
        source_weights("source"),
        "probe",
        1,
        probe_recipe,
    )
    .unwrap();
    let first_path = first.provenance.resolve_weights(dir.path()).unwrap();
    let first_bytes = std::fs::read(&first_path).unwrap();
    let active = config.try_init_active_output(&device).unwrap();
    let second = ResidualProbeCheckpointMeta::save_decoder(
        dir.path(),
        &active,
        source,
        source_weights("source"),
        "probe",
        1,
        probe_recipe,
    )
    .unwrap();

    assert_eq!(first.config.max_abs, decoder.config().max_abs);
    assert_eq!(first.config.max_abs.get(), 0.25);
    assert_ne!(
        first.provenance.weights_file,
        second.provenance.weights_file
    );
    assert_eq!(std::fs::read(first_path).unwrap(), first_bytes);
    let current = ResidualProbeCheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(
        current.provenance.weights_file,
        second.provenance.weights_file
    );
}

#[test]
fn residual_probe_checkpoint_rejects_source_clock_mismatch() {
    let config = CausalResidualDecoderConfig::new(
        2,
        vec![CausalResidualDecoderStageConfig::new(4, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    );
    let source_vae = source_meta(matched_config(), 1, "weights-1.helw");
    let provenance =
        CheckpointMeta::new("probe", 1, recipe(&"b".repeat(64)), "weights-1.helw").unwrap();

    assert!(
        ResidualProbeCheckpointMeta::new(provenance, config, source_vae, source_weights("source"),)
            .is_err()
    );
}

#[test]
fn frame_energy_film_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_film(1);
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn frame_energy_body_film_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn shape_and_level_carrier_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            1,
            DecoderCarrierLevel::new(0.25).unwrap(),
        ));
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn body_fine_detail_head_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::body_mlp(vec![8, 8]));
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn latent_skip_fine_detail_head_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::latent_skip_mlp(vec![8, 8]));
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn identity_latent_skip_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::identity_latent_skip_mlp(vec![8, 8]));
    assert_checkpoint_roundtrip(cfg);
}

#[test]
fn bounded_latent_skip_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    assert_checkpoint_roundtrip_with_decoder(cfg, |decoder| {
        decoder.set_bounded_latent_skip_raw_gain(0.75);
    });
}

#[test]
fn residual_split_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.decoder.latent_dim = 1;
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    assert_checkpoint_roundtrip_with_decoder(cfg, |decoder| {
        decoder.set_bounded_latent_skip_raw_gain(0.75);
    });
}

#[test]
fn bias_free_bounded_latent_skip_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::bias_free_bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    assert_checkpoint_roundtrip_with_decoder(cfg, |decoder| {
        decoder.set_bounded_latent_skip_raw_gain(0.75);
    });
}

#[test]
fn phase_expanded_bounded_latent_skip_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.decoder = cfg
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(
            DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
                vec![8, 8],
                DecoderLatentSkipGain::new(0.25).unwrap(),
            ),
        );
    assert_checkpoint_roundtrip_with_decoder(cfg, |decoder| {
        decoder.set_bounded_latent_skip_raw_gain(0.75);
    });
}

#[test]
fn normalized_latent_skip_checkpoint_round_trips() {
    let mut cfg = matched_config();
    cfg.encoder = cfg
        .encoder
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel);
    cfg.decoder = cfg
        .decoder
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.1))
        .with_fine_detail_head(DecoderFineDetailHead::latent_skip_mlp(vec![8, 8]));
    assert_checkpoint_roundtrip(cfg);
}

fn assert_checkpoint_roundtrip(cfg: VaeConfig) {
    assert_checkpoint_roundtrip_with_decoder(cfg, |_| {});
}

fn assert_checkpoint_roundtrip_with_decoder(cfg: VaeConfig, configure: impl FnOnce(&mut Decoder)) {
    let device = crate::cpu_device();
    device.seed(0);
    let vae = cfg.try_init(&device).unwrap();
    let (encoder, mut decoder, synth) = vae.into_parts();
    configure(&mut decoder);
    let conditioning = cfg.conditioning;
    let vae = Vae::from_conditioned_parts(encoder, decoder, synth, conditioning).unwrap();
    let stride = vae.encoder().total_stride();
    let x = signal(1, 1, 2 * stride);
    let decoder_conditioning = (conditioning.uses_decoder_input_film()
        || conditioning.uses_decoder_body_film())
    .then(|| Tensor::<3>::ones([1, conditioning.feature_dim(), 2], &device));
    let expected = vae
        .decode_conditioned(
            vae.encode(x.clone()).unwrap().mean,
            decoder_conditioning.clone(),
        )
        .unwrap();

    let dir = tempfile::tempdir().unwrap();
    let (encoder, decoder, _synth) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let weights_file = stage_weights(dir.path(), &params, 0).unwrap();
    let recipe_fp = recipe(&"c".repeat(64));
    let meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("run", 0, recipe_fp, weights_file).unwrap(),
        config: cfg,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    meta.save(dir.path().join(VAE_META_FILE)).unwrap();

    let (_meta, reloaded) = load_vae(dir.path(), &recipe_fp, &device).unwrap();
    let got = reloaded
        .decode_conditioned(reloaded.encode(x).unwrap().mean, decoder_conditioning)
        .unwrap();
    assert!(
        max_abs_diff(got, expected) <= 1e-6,
        "reloaded VAE must reproduce the mean decode"
    );

    assert!(load_vae(dir.path(), &recipe(&"d".repeat(64)), &device).is_err());
}

#[test]
fn embedded_residual_probe_preserves_and_validates_source_logvar_clamp() {
    let device = crate::cpu_device();
    let cfg = matched_config();
    let vae = cfg.try_init(&device).unwrap();
    let (encoder, decoder, _synth) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);

    let clamp = crate::vae::VaeLogvarClamp::new(-12.0, 4.0).unwrap();
    let source_dir = tempfile::tempdir().unwrap();
    let staged_source = stage_weights(source_dir.path(), &params, 5).unwrap();
    let mut source = source_meta(cfg, 5, staged_source.to_str().unwrap());
    source.logvar_clamp = Some(clamp);
    source.save(source_dir.path().join(VAE_META_FILE)).unwrap();
    let real_source_fingerprint = source
        .provenance
        .weights_fingerprint(source_dir.path())
        .unwrap();

    let probe_cfg = CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(4)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1]);
    let residual = probe_cfg.try_init(&device).unwrap();
    let probe_dir = tempfile::tempdir().unwrap();
    ResidualProbeCheckpointMeta::save_decoder(
        probe_dir.path(),
        &residual,
        source.clone(),
        real_source_fingerprint,
        "probe",
        3,
        recipe(&"f".repeat(64)),
    )
    .unwrap();

    let loaded = ResidualProbeCheckpointMeta::load_from_dir(probe_dir.path()).unwrap();
    assert_eq!(loaded.source_vae.logvar_clamp, Some(clamp));
    assert!(loaded.verify_source_checkpoint(source_dir.path()).is_ok());

    // Changing or removing source logvar_clamp must fail source verification.
    source.logvar_clamp = Some(crate::vae::VaeLogvarClamp::new(-10.0, 4.0).unwrap());
    source.save(source_dir.path().join(VAE_META_FILE)).unwrap();
    assert!(loaded.verify_source_checkpoint(source_dir.path()).is_err());

    source.logvar_clamp = None;
    source.save(source_dir.path().join(VAE_META_FILE)).unwrap();
    assert!(loaded.verify_source_checkpoint(source_dir.path()).is_err());

    // Malformed embedded `"logvar_clamp": null` must fail sidecar decoding.
    let probe_meta_path = probe_dir.path().join(crate::RESIDUAL_PROBE_META_FILE);
    let mut raw: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&probe_meta_path).unwrap()).unwrap();
    raw["meta"]["source_vae"]["logvar_clamp"] = serde_json::Value::Null;
    std::fs::write(&probe_meta_path, serde_json::to_vec(&raw).unwrap()).unwrap();
    assert!(ResidualProbeCheckpointMeta::load_from_dir(probe_dir.path()).is_err());
}
