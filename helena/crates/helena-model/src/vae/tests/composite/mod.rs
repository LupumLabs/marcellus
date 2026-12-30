use burn::prelude::*;

use crate::CausalWeightNormalization;
use crate::noiseband::{NoiseBandSynth, NoiseBandSynthConfig};
use crate::vae::{
    Decoder, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderEnergyEnvelopeConfig,
    DecoderFineDetailConfig, DecoderFineDetailHead, DecoderInput, DecoderLatentSkipGain,
    DecoderStageConfig, Encoder, EncoderConfig, EncoderLatentLayout, EncoderStageConfig, Vae,
    VaeConditioningConfig, VaeConfig, VaeFrameConditioning,
};

fn matched_config() -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn matched_vae() -> Vae {
    let device = crate::cpu_device();
    device.seed(0);
    matched_config().try_init(&device).unwrap()
}

use crate::testutil::{max_abs_diff, signal};

fn parts(cfg: &VaeConfig) -> (Encoder, Decoder, NoiseBandSynth) {
    let device = crate::cpu_device();
    (
        cfg.encoder.try_init(&device).unwrap(),
        cfg.decoder.try_init(&device).unwrap(),
        cfg.synth.try_init(&device).unwrap(),
    )
}

mod checkpoint;
mod forward;
mod parts_boundary;
mod validation;
