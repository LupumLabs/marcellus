use burn::prelude::*;

use crate::CausalWeightNormalization;
use crate::vae::{
    DecoderAmplitudeActivation, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig,
    DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig, DecoderFineDetailHead,
    DecoderLatentSkipGain, DecoderStageConfig,
};

fn seeded_decoder(
    latent: usize,
    base: usize,
    bands: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
) -> crate::vae::Decoder {
    seeded_decoder_with_activation(
        latent,
        base,
        bands,
        stages,
        dilations,
        kernel,
        DecoderAmplitudeActivation::Linear,
    )
}

fn seeded_decoder_with_activation(
    latent: usize,
    base: usize,
    bands: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
    activation: DecoderAmplitudeActivation,
) -> crate::vae::Decoder {
    seeded_decoder_with_options(
        latent,
        base,
        bands,
        stages,
        dilations,
        kernel,
        activation,
        DecoderFineDetailConfig::Disabled,
    )
}

#[allow(clippy::too_many_arguments)]
fn seeded_decoder_with_options(
    latent: usize,
    base: usize,
    bands: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
    activation: DecoderAmplitudeActivation,
    fine_detail: DecoderFineDetailConfig,
) -> crate::vae::Decoder {
    seeded_decoder_with_output_options(
        latent,
        base,
        bands,
        stages,
        dilations,
        kernel,
        activation,
        fine_detail,
        DecoderEnergyEnvelopeConfig::Disabled,
    )
}

#[allow(clippy::too_many_arguments)]
fn seeded_decoder_with_output_options(
    latent: usize,
    base: usize,
    bands: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
    activation: DecoderAmplitudeActivation,
    fine_detail: DecoderFineDetailConfig,
    energy_envelope: DecoderEnergyEnvelopeConfig,
) -> crate::vae::Decoder {
    let device = crate::cpu_device();
    device.seed(0);
    let stages = stages
        .iter()
        .map(|&(c, r)| DecoderStageConfig::new(c, r))
        .collect();
    DecoderConfig::new(latent, stages, bands)
        .with_base_channels(base)
        .with_dilations(dilations)
        .with_kernel_size(kernel)
        .with_amplitude_activation(activation)
        .with_fine_detail(fine_detail)
        .with_energy_envelope(energy_envelope)
        .try_init(&device)
        .unwrap()
}

#[allow(clippy::too_many_arguments)]
fn seeded_decoder_with_fine_detail_head(
    latent: usize,
    base: usize,
    bands: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
    fine_detail: DecoderFineDetailConfig,
    fine_detail_head: DecoderFineDetailHead,
) -> crate::vae::Decoder {
    let device = crate::cpu_device();
    device.seed(0);
    let stages = stages
        .iter()
        .map(|&(c, r)| DecoderStageConfig::new(c, r))
        .collect();
    DecoderConfig::new(latent, stages, bands)
        .with_base_channels(base)
        .with_dilations(dilations)
        .with_kernel_size(kernel)
        .with_fine_detail(fine_detail)
        .with_fine_detail_head(fine_detail_head)
        .try_init(&device)
        .unwrap()
}

use crate::testutil::{max_abs_diff, signal};

mod output;
mod plan;
mod streaming;
mod validation;
