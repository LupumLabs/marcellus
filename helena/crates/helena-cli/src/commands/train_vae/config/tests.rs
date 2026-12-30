use helena_model::{
    DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig,
    VaeBetaSchedule, VaeConfig,
};
use serde::Serialize;

use super::VaeRunConfig;
use super::reconstruction::{
    FineDetailLossConfig, FrameEnergyVariationLossConfig, PhaseLossConfig, SmoothnessConfig,
    TimeDomainLossConfig, default_resolutions,
};
use crate::commands::shared::recipe_fingerprint_of;

#[test]
fn omitted_latent_spread_is_absent_from_recipe_serialization() {
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 2)])
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_kernel_size(3);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 1)], 4)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(8)
        .with_bands(4)
        .with_filter_taps(3)
        .with_hop(2)
        .with_noise_len(16)
        .with_low_hz(0.5);
    let run = VaeRunConfig {
        vae: VaeConfig::new(encoder, decoder, synth),
        beta: 0.1,
        beta_schedule: VaeBetaSchedule::Constant,
        lr_schedule: helena_train::VaeLrSchedule::Constant,
        logvar_clamp: None,
        latent_spread: None,
        free_bits: None,
        reconstruction_resolutions: default_resolutions(),
        time_domain_loss: TimeDomainLossConfig::default(),
        phase_loss: PhaseLossConfig::default(),
        fine_detail_loss: FineDetailLossConfig::default(),
        frame_energy_variation_loss: FrameEnergyVariationLossConfig::default(),
        smoothness: None::<SmoothnessConfig>,
        diagnostics: None,
    };

    let value = serde_json::to_value(&run).unwrap();

    assert!(
        value.get("latent_spread").is_none(),
        "omitting latent_spread must not perturb recipe hashes with a null field"
    );
    assert!(
        value.get("lr_schedule").is_none(),
        "constant lr_schedule must not perturb recipe hashes"
    );
    assert!(
        value.get("logvar_clamp").is_none(),
        "omitting logvar_clamp must not perturb recipe hashes"
    );

    // Pre-change positional JSON sequence (12 fields before lr_schedule/logvar_clamp)
    // must keep original field alignment and default the appended controls.
    let legacy_seq = serde_json::json!([
        serde_json::to_value(&run.vae).unwrap(),
        0.25,
        { "type": "constant" },
        null,
        { "nats_per_dim": 0.1 },
        [{ "window": 512, "hop": 128 }],
        serde_json::to_value(TimeDomainLossConfig::default()).unwrap(),
        serde_json::to_value(PhaseLossConfig::default()).unwrap(),
        serde_json::to_value(FineDetailLossConfig::default()).unwrap(),
        serde_json::to_value(FrameEnergyVariationLossConfig::default()).unwrap(),
        null,
        null
    ]);
    let decoded: VaeRunConfig = serde_json::from_value(legacy_seq).unwrap();
    assert_eq!(decoded.beta, 0.25);
    assert_eq!(decoded.free_bits.unwrap().nats_per_dim(), 0.1);
    assert_eq!(decoded.lr_schedule, helena_train::VaeLrSchedule::Constant);
    assert_eq!(decoded.logvar_clamp, None);
    assert!(
        value.get("time_domain_loss").is_none(),
        "disabled time_domain_loss must not perturb recipe hashes with a null field"
    );
    assert!(
        value.get("phase_loss").is_none(),
        "disabled phase_loss must not perturb recipe hashes with a null field"
    );
    assert!(
        value.get("fine_detail_loss").is_none(),
        "disabled fine_detail_loss must not perturb recipe hashes with a null field"
    );
    assert!(
        value.get("frame_energy_variation_loss").is_none(),
        "disabled frame_energy_variation_loss must not perturb recipe hashes"
    );
    assert!(
        value.get("free_bits").is_none(),
        "omitting free_bits must not perturb recipe hashes with a null field"
    );
}

#[test]
fn frame_energy_variation_config_retains_normalization_identity() {
    let config: FrameEnergyVariationLossConfig =
        toml::from_str("weight = 0.75\nrms_floor = 0.0002").unwrap();
    let loss = config.loss(32).unwrap();

    assert_eq!(loss.weight(), 0.75);
    assert_eq!(loss.samples_per_frame().unwrap().get(), 32);
    assert_eq!(loss.rms_floor(), Some(0.0002));
    assert_eq!(
        serde_json::to_value(config).unwrap(),
        serde_json::json!({ "weight": 0.75, "rms_floor": 0.0002 })
    );
}

#[test]
fn zero_latent_skip_correction_preserves_waveform_only_recipe_identity() {
    #[derive(Serialize)]
    struct LegacyFineDetailLoss {
        waveform_l1_weight: f64,
    }

    let current: FineDetailLossConfig = toml::from_str("waveform_l1_weight = 0.5").unwrap();
    let legacy = LegacyFineDetailLoss {
        waveform_l1_weight: 0.5,
    };

    assert_eq!(
        serde_json::to_value(current).unwrap(),
        serde_json::json!({ "waveform_l1_weight": 0.5 })
    );
    assert_eq!(
        recipe_fingerprint_of(&current).unwrap(),
        recipe_fingerprint_of(&legacy).unwrap()
    );
}

#[test]
fn latent_skip_correction_config_rejects_two_simultaneous_policies() {
    let config: FineDetailLossConfig = toml::from_str(
        "latent_skip_correction_l1_weight = 1.0\n\
         latent_skip_frame_centered_correction_l1_weight = 1.0",
    )
    .unwrap();

    let err = config.validate().unwrap_err();
    assert!(err.to_string().contains("mutually exclusive"));
}

#[test]
fn frame_centered_correction_config_builds_with_a_direct_waveform_period() {
    let config: FineDetailLossConfig =
        toml::from_str("latent_skip_frame_centered_correction_l1_weight = 0.75").unwrap();

    let loss = config.fine_detail_waveform_l1_loss(Some(4)).unwrap();
    assert_eq!(loss.latent_skip_correction_l1().weight(), 0.0);
    assert_eq!(
        loss.frame_centered_latent_skip_correction_l1().weight(),
        0.75
    );
}
