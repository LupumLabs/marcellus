use burn::prelude::{Tensor, TensorData};
use helena::{ChannelLayout, Fingerprint, RecipeFingerprint};
use helena_dsp::{
    HaarBand, HaarBands, HaarNormalization, HaarNormalizationFingerprint, HaarNormalizationFitter,
};
use proptest::prelude::*;

use super::*;
use crate::checkpoint::{CheckpointMeta, stage_weights};
use crate::noiseband::NoiseBandSynthConfig;
use crate::testutil::{max_abs_diff, signal};
use crate::vae::{
    DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig, EncoderConfig,
    EncoderStageConfig, VAE_META_FILE, VaeCheckpointMeta, VaeConfig, VaeParams,
};

fn normalization_artifact() -> HaarNormalization {
    let bands = HaarBands::new(
        8,
        [
            vec![0.0, 1.0],
            vec![0.0, 2.0],
            vec![0.0, 3.0],
            vec![0.0, 4.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

fn normalization() -> HaarNormalizationFingerprint {
    normalization_artifact().fingerprint()
}

fn alternate_normalization() -> HaarNormalizationFingerprint {
    let bands = HaarBands::new(
        8,
        [
            vec![1.0, 3.0],
            vec![1.0, 4.0],
            vec![1.0, 5.0],
            vec![1.0, 6.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap().fingerprint()
}

fn recipe(byte: char) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!(
        "sha256:{}",
        byte.to_string().repeat(64)
    )))
    .unwrap()
}

fn source_config(carrier: DecoderCarrierConfig) -> VaeConfig {
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
        .with_in_channels(1)
        .with_base_channels(4)
        .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_carrier(carrier);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn source_meta(carrier: DecoderCarrierConfig) -> VaeCheckpointMeta {
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), "source.helw").unwrap(),
        config: source_config(carrier),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}

fn adapter_source_config(latent_dim: usize, channels: usize) -> VaeConfig {
    let encoder = EncoderConfig::new(
        latent_dim,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(4, 8)],
    )
    .with_in_channels(channels)
    .with_base_channels(4)
    .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(
        latent_dim,
        vec![DecoderStageConfig::new(4, 4), DecoderStageConfig::new(4, 4)],
        4 * channels,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_carrier(DecoderCarrierConfig::shape_and_level(
        channels,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(channels)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn adapter_source_meta(latent_dim: usize, channels: usize) -> VaeCheckpointMeta {
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), "source.helw").unwrap(),
        config: adapter_source_config(latent_dim, channels),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}

fn adapter_teacher_meta(latent_dim: usize, channels: usize) -> HaarDetailProbeCheckpointMeta {
    HaarDetailProbeCheckpointMeta::new(
        CheckpointMeta::new("teacher", 9, recipe('b'), "teacher.helw").unwrap(),
        HaarDetailProbeConfig::default(),
        normalization_artifact(),
        HaarDetailProbeSource::new(
            adapter_source_meta(latent_dim, channels),
            Fingerprint::of("source-weights").unwrap(),
        )
        .unwrap(),
    )
    .unwrap()
}

fn bands(batch: usize, frames: usize) -> BandSignalSet {
    BandSignalSet::new(
        frames * HAAR_DECIMATION,
        normalization(),
        OwnedBandTensor::new(signal(batch, 1, frames)),
        OwnedBandTensor::new(signal(batch, 1, frames) + 0.1),
        OwnedBandTensor::new(signal(batch, 1, frames) + 0.2),
        OwnedBandTensor::new(signal(batch, 1, frames) + 0.3),
    )
    .unwrap()
}

pub(super) fn widen_high_weight<M: burn::module::Module>(model: M) -> M {
    use burn::module::{ModuleMapper, Param};
    struct WidenHigh(bool);
    impl ModuleMapper for WidenHigh {
        fn enter_module(&mut self, name: &str, _: &str) {
            self.0 |= name == "high";
        }

        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            if std::mem::take(&mut self.0) {
                p.map(|t| t.cast(burn::tensor::DType::F64))
            } else {
                p
            }
        }
    }
    model.map(&mut WidenHigh(false))
}

pub(super) fn misplaced_codes(template: &BandCodeSet) -> [BandCodeSet; 2] {
    use burn::tensor::DType;

    let device = template.device();
    [
        (device.clone().autodiff(), DType::F32),
        (device, DType::F64),
    ]
    .map(|(device, dtype)| {
        let band = || Tensor::zeros(template.low().tensor().dims(), (&device, dtype));
        BandCodeSet::new(
            template.config(),
            template.original_len(),
            template.normalization(),
            band(),
            band(),
            band(),
            band(),
        )
        .unwrap()
    })
}

fn probe() -> HaarDetailProbe {
    let device = crate::cpu_device();
    device.seed(17);
    HaarDetailProbeConfig::default()
        .try_init(normalization(), &device)
        .unwrap()
}

#[test]
fn topology_is_fixed_and_bounded() {
    let config = HaarDetailProbeConfig::default();
    assert_eq!(config.block_samples(), 16);
    assert_eq!(config.total_code_channels(), 8);
    assert_eq!(config.code_frames(12_000).unwrap(), 750);
    assert_eq!(config.receptive_samples(), 208);
    assert_eq!(config.delay_samples(), 15);
    assert!(config.code_frames(0).is_err());
    assert!(config.code_frames(15).is_err());
    assert!(serde_json::from_str::<HaarDetailProbeConfig>(r#"{"width":4}"#).is_err());

    let wide = HaarDetailProbeConfig::four_channel_v1();
    assert_eq!(wide.code_channels(), 4);
    assert_eq!(wide.total_code_channels(), 16);
    assert_eq!(wide.block_samples(), config.block_samples());
    assert_eq!(wide.receptive_samples(), config.receptive_samples());
    assert_eq!(
        serde_json::to_value(wide).unwrap(),
        serde_json::json!({"topology": "four_channel_v1"})
    );
}

#[test]
fn band_set_rejects_shape_drift_before_execution() {
    let error = BandSignalSet::new(
        32,
        normalization(),
        OwnedBandTensor::new(signal(2, 1, 8)),
        OwnedBandTensor::new(signal(1, 1, 8)),
        OwnedBandTensor::new(signal(2, 1, 8)),
        OwnedBandTensor::new(signal(2, 1, 8)),
    )
    .unwrap_err();
    assert!(error.to_string().contains("shape"));

    let error = BandSignalSet::new(
        32,
        normalization(),
        OwnedBandTensor::new(signal(2, 2, 8)),
        OwnedBandTensor::new(signal(2, 2, 8)),
        OwnedBandTensor::new(signal(2, 2, 8)),
        OwnedBandTensor::new(signal(2, 2, 8)),
    )
    .unwrap_err();
    assert!(error.to_string().contains("shape"));
}

#[test]
fn probe_rejects_a_different_normalization_artifact() {
    let input = BandSignalSet::new(
        32,
        alternate_normalization(),
        OwnedBandTensor::new(signal(1, 1, 8)),
        OwnedBandTensor::new(signal(1, 1, 8)),
        OwnedBandTensor::new(signal(1, 1, 8)),
        OwnedBandTensor::new(signal(1, 1, 8)),
    )
    .unwrap();
    let error = probe().encode(input).unwrap_err();
    assert!(error.to_string().contains("normalization"));
}

#[test]
fn block_pack_round_trips_every_phase() {
    let input = Tensor::<3>::from_data(
        TensorData::new(vec![0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], [1, 1, 8]),
        &crate::cpu_device(),
    );
    let packed = pack_band_blocks(input.clone());
    assert_eq!(packed.dims(), [1, 4, 2]);
    assert_eq!(
        packed.clone().into_data().try_to_vec::<f32>().unwrap(),
        vec![0.0, 4.0, 1.0, 5.0, 2.0, 6.0, 3.0, 7.0]
    );
    assert_eq!(
        unpack_band_blocks(packed)
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        input.into_data().try_to_vec::<f32>().unwrap()
    );
}

#[test]
fn forward_preserves_typed_band_layout() {
    let output = probe().forward(bands(2, 12)).unwrap();
    assert_eq!(output.original_len(), 48);
    assert_eq!(output.batch(), 2);
    assert_eq!(output.frames(), 12);
    assert_eq!(output.low().tensor().dims(), [2, 1, 12]);
    assert_eq!(output.low_mid().tensor().dims(), [2, 1, 12]);
    assert_eq!(output.high_mid().tensor().dims(), [2, 1, 12]);
    assert_eq!(output.high().tensor().dims(), [2, 1, 12]);
}

#[test]
fn encode_uses_fixed_per_band_code_width() {
    let code = probe().encode(bands(2, 12)).unwrap();
    assert_eq!(code.original_len(), 48);
    assert_eq!(code.frames(), 3);
    assert_eq!(code.low().tensor().dims(), [2, BAND_CODE_CHANNELS, 3]);
    assert_eq!(code.low_mid().tensor().dims(), [2, BAND_CODE_CHANNELS, 3]);
    assert_eq!(code.high_mid().tensor().dims(), [2, BAND_CODE_CHANNELS, 3]);
    assert_eq!(code.high().tensor().dims(), [2, BAND_CODE_CHANNELS, 3]);
}

#[test]
fn four_channel_topology_is_bound_to_codes_and_decoder() {
    let device = crate::cpu_device();
    device.seed(19);
    let wide = HaarDetailProbeConfig::four_channel_v1()
        .try_init(normalization(), &device)
        .unwrap();
    let codes = wide.encode(bands(2, 12)).unwrap();
    assert_eq!(codes.config(), HaarDetailProbeConfig::four_channel_v1());
    assert_eq!(codes.low().tensor().dims(), [2, 4, 3]);

    let (_, narrow_decoder) = probe().into_parts();
    let error = narrow_decoder.decode(codes).unwrap_err();
    assert!(error.to_string().contains("topology"));
}

#[test]
fn mapped_probe_branch_placement_rejection_preserves_earlier_band_history() {
    let model = probe();
    let device = crate::cpu_device();
    let mut cache = model.empty_cache(1, &device);
    let mixed = widen_high_weight(model.clone());
    assert!(mixed.forward_streaming(&mut cache, bands(1, 12)).is_err());
    let actual = model.forward_streaming(&mut cache, bands(1, 8)).unwrap();
    let mut fresh = model.empty_cache(1, &device);
    let expected = model.forward_streaming(&mut fresh, bands(1, 8)).unwrap();
    assert_eq!(
        max_abs_diff(
            actual.low().tensor().clone(),
            expected.low().tensor().clone()
        ),
        0.0
    );
}

#[test]
fn mapped_probe_caches_keep_uniform_history_for_retry() {
    let device = crate::cpu_device();
    let model = probe();
    let mixed = widen_high_weight(model.clone());
    let mut cache = mixed.empty_cache(1, &device);
    assert!(mixed.forward_streaming(&mut cache, bands(1, 12)).is_err());

    let input = bands(1, 8);
    let expected = model.forward(input.clone()).unwrap();
    let retry = model.forward_streaming(&mut cache, input.clone()).unwrap();
    let (encoder, decoder) = model.into_parts();
    let mut encoder_cache = widen_high_weight(encoder.clone()).empty_cache(1, &device);
    let mut decoder_cache = widen_high_weight(decoder.clone()).empty_cache(1, &device);
    let codes = encoder.encode_streaming(&mut encoder_cache, input).unwrap();
    let split = decoder.decode_streaming(&mut decoder_cache, codes).unwrap();
    for output in [retry, split] {
        assert_eq!(
            max_abs_diff(output.low.into_tensor(), expected.low().tensor().clone()),
            0.0
        );
        assert_eq!(
            max_abs_diff(output.high.into_tensor(), expected.high().tensor().clone()),
            0.0
        );
    }
}

#[test]
fn offline_probe_and_split_capabilities_reject_mismatched_placement() {
    let signal = bands(1, 8);
    let valid = probe().encode(signal.clone()).unwrap();
    let foreign = HaarDetailProbeConfig::default()
        .try_init(normalization(), &crate::cpu_device().autodiff())
        .unwrap();
    assert!(foreign.encode(signal.clone()).is_err());
    assert!(foreign.decode(valid.clone()).is_err());
    let (encoder, decoder) = foreign.into_parts();
    assert!(encoder.encode(signal).is_err());
    assert!(decoder.decode(valid).is_err());
}

#[test]
fn consuming_probe_separates_equivalent_encoder_and_decoder_capabilities() {
    let input = bands(2, 12);
    let probe = probe();
    let expected = probe.forward(input.clone()).unwrap();
    let (encoder, decoder) = probe.into_parts();
    assert_eq!(encoder.normalization(), normalization());
    assert_eq!(decoder.normalization(), normalization());

    let actual = decoder.decode(encoder.encode(input).unwrap()).unwrap();
    for (actual, expected) in [
        (actual.low.into_tensor(), expected.low.into_tensor()),
        (actual.low_mid.into_tensor(), expected.low_mid.into_tensor()),
        (
            actual.high_mid.into_tensor(),
            expected.high_mid.into_tensor(),
        ),
        (actual.high.into_tensor(), expected.high.into_tensor()),
    ] {
        assert_eq!(max_abs_diff(actual, expected), 0.0);
    }
}

#[test]
fn externally_minted_codes_must_match_their_waveform_extent() {
    let error = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        32,
        normalization(),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 3)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 3)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 3)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 3)),
    )
    .unwrap_err();
    assert!(error.to_string().contains("shape"));

    let error = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        32,
        normalization(),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS + 1, 2)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS + 1, 2)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS + 1, 2)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS + 1, 2)),
    )
    .unwrap_err();
    assert!(error.to_string().contains("declared per-band width"));
}

#[test]
fn code_controls_preserve_layout_and_ablate_only_the_named_group() {
    let code = probe().encode(bands(1, 12)).unwrap();
    let original_low = code
        .low()
        .tensor()
        .clone()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    let zero = code.clone().zeroed();
    assert!(
        zero.low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .all(|&value| value == 0.0)
    );

    let mean = code.clone().temporal_mean();
    let values = mean
        .low()
        .tensor()
        .clone()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert_eq!(values[0], values[1]);
    assert_eq!(values[1], values[2]);

    let ablated = code.ablate(HaarBand::High).unwrap();
    assert_eq!(
        ablated
            .low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        original_low
    );
    assert!(
        ablated
            .high()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .all(|&value| value == 0.0)
    );
}

#[test]
fn code_transplant_replaces_exactly_the_selected_bands() {
    let target = probe().encode(bands(1, 12)).unwrap();
    let donor = target.clone().zeroed();
    let transplanted = target
        .clone()
        .transplant_from(&donor, HaarBandMask::LOW_MID.union(HaarBandMask::HIGH))
        .unwrap();

    assert!(
        transplanted
            .low_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .all(|&value| value == 0.0)
    );
    assert!(
        transplanted
            .high()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .all(|&value| value == 0.0)
    );
    assert_eq!(
        transplanted
            .low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        target
            .low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
    );
    assert_eq!(
        transplanted
            .high_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        target
            .high_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
    );
}

#[test]
fn code_block_extent_requires_positive_carrier_alignment() {
    assert!(HaarCodeBlockFrames::new(0).is_err());
    assert!(HaarCodeBlockFrames::new(3).is_err());
    assert_eq!(HaarCodeBlockFrames::new(4).unwrap().get(), 4);
}

#[test]
fn innovation_gain_is_positive_and_bounded() {
    assert!(HaarInnovationGain::from_per_mille(0).is_err());
    assert!(HaarInnovationGain::from_per_mille(1_001).is_err());
    assert_eq!(
        HaarInnovationGain::from_per_mille(50).unwrap().per_mille(),
        50
    );
}

#[test]
fn centered_innovation_preserves_target_mean_and_unselected_bands() {
    let target = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
    )
    .unwrap();
    let donor_band = signal(1, BAND_CODE_CHANNELS, 8) * 1.7 + 0.4;
    let donor = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band),
    )
    .unwrap();
    let varied = target
        .clone()
        .add_centered_innovation_from(
            &donor,
            HaarBandMask::LOW,
            HaarInnovationGain::from_per_mille(100).unwrap(),
        )
        .unwrap();

    assert!(
        max_abs_diff(
            target.low().tensor().clone().mean_dim(2),
            varied.low().tensor().clone().mean_dim(2),
        ) <= 1e-6
    );
    assert!(max_abs_diff(target.low().tensor().clone(), varied.low().tensor().clone()) > 0.0);
    assert_eq!(
        target
            .low_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        varied
            .low_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
    );
}

#[test]
fn block_innovation_preserves_target_means_and_unselected_bands() {
    let target = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
    )
    .unwrap();
    let donor_band = signal(1, BAND_CODE_CHANNELS, 8) * 1.7 + 0.4;
    let donor = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band),
    )
    .unwrap();
    let block_frames = HaarCodeBlockFrames::new(4).unwrap();
    let varied = target
        .clone()
        .transplant_block_innovation_from(&donor, HaarBandMask::LOW, block_frames)
        .unwrap();

    for offset in [0, 4] {
        let target_mean = target
            .low()
            .tensor()
            .clone()
            .narrow(2, offset, block_frames.get())
            .mean_dim(2);
        let varied_mean = varied
            .low()
            .tensor()
            .clone()
            .narrow(2, offset, block_frames.get())
            .mean_dim(2);
        assert!(max_abs_diff(target_mean, varied_mean) <= 1e-6);
    }
    assert!(max_abs_diff(target.low().tensor().clone(), varied.low().tensor().clone()) > 0.0);
    assert_eq!(
        target
            .low_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        varied
            .low_mid()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
    );
}

#[test]
fn block_innovation_removes_blockwise_donor_dc_offsets() {
    let target_band = signal(1, BAND_CODE_CHANNELS, 8);
    let target = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(target_band.clone()),
        OwnedBandTensor::new(target_band.clone()),
        OwnedBandTensor::new(target_band.clone()),
        OwnedBandTensor::new(target_band.clone()),
    )
    .unwrap();
    let offsets = Tensor::<3>::from_data(
        TensorData::new(
            vec![
                0.4, 0.4, 0.4, 0.4, -0.7, -0.7, -0.7, -0.7, 0.4, 0.4, 0.4, 0.4, -0.7, -0.7, -0.7,
                -0.7,
            ],
            [1, BAND_CODE_CHANNELS, 8],
        ),
        &crate::cpu_device(),
    );
    let donor_band = target_band + offsets;
    let donor = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band.clone()),
        OwnedBandTensor::new(donor_band),
    )
    .unwrap();
    let varied = target
        .clone()
        .transplant_block_innovation_from(
            &donor,
            HaarBandMask::LOW,
            HaarCodeBlockFrames::new(4).unwrap(),
        )
        .unwrap();

    assert!(
        max_abs_diff(target.low().tensor().clone(), varied.low().tensor().clone())
            < 64.0 * f32::EPSILON
    );
}

#[test]
fn block_innovation_rejects_partial_final_blocks() {
    let target = BandCodeSet::from_bands(
        HaarDetailProbeConfig::default(),
        128,
        normalization(),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
        OwnedBandTensor::new(signal(1, BAND_CODE_CHANNELS, 8)),
    )
    .unwrap();
    let error = target
        .clone()
        .transplant_block_innovation_from(
            &target,
            HaarBandMask::LOW,
            HaarCodeBlockFrames::new(6).unwrap(),
        )
        .unwrap_err();
    assert!(error.to_string().contains("must partition"));
}

#[test]
fn rejects_unaligned_probe_windows() {
    let error = probe().forward(bands(1, 6)).unwrap_err();
    assert!(error.to_string().contains("positive multiple of 16"));
}

#[test]
fn checkpoint_round_trip_restores_weights_and_normalization_binding() {
    let device = crate::cpu_device();
    let normalization = normalization_artifact();
    let probe = HaarDetailProbeConfig::default()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let input = bands(1, 8);
    let expected = probe.forward(input.clone()).unwrap();
    let source = source_meta(DecoderCarrierConfig::shape_and_level(
        1,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let source_weights = Fingerprint::of("source-weights").unwrap();
    let probe_recipe = recipe('b');
    let dir = tempfile::tempdir().unwrap();

    let saved = HaarDetailProbeCheckpointMeta::save_probe(
        dir.path(),
        &probe,
        normalization.clone(),
        HaarDetailProbeSource::new(source, source_weights).unwrap(),
        "probe",
        9,
        probe_recipe,
    )
    .unwrap();
    assert_eq!(saved.normalization.fingerprint(), probe.normalization());
    assert_eq!(
        saved.objective,
        HaarDetailProbeObjectiveProfile::NormalizedL1
    );
    let serialized = serde_json::to_value(&saved).unwrap();
    assert_eq!(serialized["objective"], "normalized_l1");
    let envelope_path = dir.path().join(HAAR_DETAIL_PROBE_META_FILE);
    let envelope: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&envelope_path).unwrap()).unwrap();
    assert_eq!(envelope["schema"], 4);

    let legacy_dir = tempfile::tempdir().unwrap();
    let mut legacy = envelope.clone();
    legacy["schema"] = serde_json::json!(2);
    legacy["meta"].as_object_mut().unwrap().remove("objective");
    std::fs::write(
        legacy_dir.path().join(HAAR_DETAIL_PROBE_META_FILE),
        serde_json::to_vec_pretty(&legacy).unwrap(),
    )
    .unwrap();
    let migrated = HaarDetailProbeCheckpointMeta::load_from_dir(legacy_dir.path()).unwrap();
    assert_eq!(
        migrated.objective,
        HaarDetailProbeObjectiveProfile::NormalizedL1
    );

    let schema3_dir = tempfile::tempdir().unwrap();
    let mut schema3 = envelope.clone();
    schema3["schema"] = serde_json::json!(3);
    std::fs::write(
        schema3_dir.path().join(HAAR_DETAIL_PROBE_META_FILE),
        serde_json::to_vec_pretty(&schema3).unwrap(),
    )
    .unwrap();
    assert!(HaarDetailProbeCheckpointMeta::load_from_dir(schema3_dir.path()).is_ok());

    let invalid_v3_dir = tempfile::tempdir().unwrap();
    let mut invalid_v3 = envelope;
    invalid_v3["schema"] = serde_json::json!(3);
    invalid_v3["meta"]
        .as_object_mut()
        .unwrap()
        .remove("objective");
    std::fs::write(
        invalid_v3_dir.path().join(HAAR_DETAIL_PROBE_META_FILE),
        serde_json::to_vec_pretty(&invalid_v3).unwrap(),
    )
    .unwrap();
    assert!(HaarDetailProbeCheckpointMeta::load_from_dir(invalid_v3_dir.path()).is_err());

    let explicit = HaarDetailProbeCheckpointMeta::new_with_objective(
        saved.provenance.clone(),
        saved.config,
        HaarDetailProbeObjectiveProfile::TransientSpectralV1,
        saved.normalization.clone(),
        saved.source.clone(),
    )
    .unwrap();
    assert_eq!(
        serde_json::to_value(&explicit).unwrap()["objective"],
        "transient_spectral_v1"
    );
    let explicit_dir = tempfile::tempdir().unwrap();
    HaarDetailProbeCheckpointMeta::save_probe_with_objective(
        explicit_dir.path(),
        &probe,
        HaarDetailProbeObjectiveProfile::TransientSpectralV1,
        normalization.clone(),
        saved.source.clone(),
        "probe-transient",
        9,
        probe_recipe,
    )
    .unwrap();
    let (explicit_loaded, _) =
        load_haar_detail_probe(explicit_dir.path(), &probe_recipe, &device).unwrap();
    assert_eq!(
        explicit_loaded.objective,
        HaarDetailProbeObjectiveProfile::TransientSpectralV1
    );
    let mut unknown = serialized;
    unknown
        .as_object_mut()
        .unwrap()
        .insert("unexpected".to_owned(), serde_json::json!(true));
    assert!(serde_json::from_value::<HaarDetailProbeCheckpointMeta>(unknown).is_err());
    let (loaded_meta, loaded) = load_haar_detail_probe(dir.path(), &probe_recipe, &device).unwrap();
    assert_eq!(loaded_meta.source.weights(), source_weights);
    assert_eq!(loaded.normalization(), normalization.fingerprint());
    let (encoder, decoder) = loaded.into_parts();
    let actual = decoder.decode(encoder.encode(input).unwrap()).unwrap();
    for (actual, expected) in [
        (actual.low.into_tensor(), expected.low.into_tensor()),
        (actual.low_mid.into_tensor(), expected.low_mid.into_tensor()),
        (
            actual.high_mid.into_tensor(),
            expected.high_mid.into_tensor(),
        ),
        (actual.high.into_tensor(), expected.high.into_tensor()),
    ] {
        assert_eq!(max_abs_diff(actual, expected), 0.0);
    }
    assert!(load_haar_detail_probe(dir.path(), &recipe('c'), &device).is_err());
}

#[test]
fn four_channel_checkpoint_round_trip_restores_topology() {
    let device = crate::cpu_device();
    let normalization = normalization_artifact();
    let config = HaarDetailProbeConfig::four_channel_v1();
    let probe = config
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let source = HaarDetailProbeSource::new(
        source_meta(DecoderCarrierConfig::shape_and_level(
            1,
            DecoderCarrierLevel::new(0.1).unwrap(),
        )),
        Fingerprint::of("source-weights").unwrap(),
    )
    .unwrap();
    let probe_recipe = recipe('d');
    let dir = tempfile::tempdir().unwrap();

    let saved = HaarDetailProbeCheckpointMeta::save_probe(
        dir.path(),
        &probe,
        normalization,
        source,
        "wide-probe",
        9,
        probe_recipe,
    )
    .unwrap();
    assert_eq!(saved.config, config);
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(dir.path().join(HAAR_DETAIL_PROBE_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 4);
    assert_eq!(envelope["meta"]["config"]["topology"], "four_channel_v1");

    let (loaded_meta, loaded) = load_haar_detail_probe(dir.path(), &probe_recipe, &device).unwrap();
    assert_eq!(loaded_meta.config, config);
    let codes = loaded.encode(bands(1, 8)).unwrap();
    assert_eq!(codes.low().tensor().dims(), [1, 4, 2]);
}

#[test]
fn checkpoint_source_verification_rejects_metadata_and_weight_drift() {
    let device = crate::cpu_device();
    let config = source_config(DecoderCarrierConfig::shape_and_level(
        1,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let vae = config.try_init(&device).unwrap();
    let (encoder, decoder, _) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let source_dir = tempfile::tempdir().unwrap();
    let weights_file = stage_weights(source_dir.path(), &params, 7).unwrap();
    let source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), weights_file).unwrap(),
        config: config.clone(),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    let source_weights = source_meta
        .provenance
        .weights_fingerprint(source_dir.path())
        .unwrap();
    let probe_dir = tempfile::tempdir().unwrap();
    let probe = probe();
    let saved = HaarDetailProbeCheckpointMeta::save_probe(
        probe_dir.path(),
        &probe,
        normalization_artifact(),
        HaarDetailProbeSource::new(source_meta.clone(), source_weights).unwrap(),
        "probe",
        9,
        recipe('b'),
    )
    .unwrap();
    assert!(saved.verify_source_checkpoint(source_dir.path()).is_ok());

    let mut changed_meta = source_meta.clone();
    changed_meta.beta = 0.2;
    changed_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(saved.verify_source_checkpoint(source_dir.path()).is_err());
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(saved.verify_source_checkpoint(source_dir.path()).is_ok());

    device.seed(99);
    let replacement = config.try_init(&device).unwrap();
    let (encoder, decoder, _) = replacement.into_parts();
    crate::save_weights(
        &VaeParams::from_parts(encoder, decoder),
        source_meta
            .provenance
            .resolve_weights(source_dir.path())
            .unwrap(),
    )
    .unwrap();
    assert!(saved.verify_source_checkpoint(source_dir.path()).is_err());
}

#[test]
fn haar_detail_probe_source_verification_preserves_precision_sensitive_covariance_weight() {
    let device = crate::cpu_device();
    let config = source_config(DecoderCarrierConfig::shape_and_level(
        1,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let vae = config.try_init(&device).unwrap();
    let (encoder, decoder, _) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let source_dir = tempfile::tempdir().unwrap();
    let weights_file = stage_weights(source_dir.path(), &params, 7).unwrap();
    let precise_weight = 1.0_f32.next_down();
    let mut source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), weights_file).unwrap(),
        config,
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
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    let source_weights = source_meta
        .provenance
        .weights_fingerprint(source_dir.path())
        .unwrap();
    let probe_dir = tempfile::tempdir().unwrap();
    let probe = probe();
    HaarDetailProbeCheckpointMeta::save_probe(
        probe_dir.path(),
        &probe,
        normalization_artifact(),
        HaarDetailProbeSource::new(source_meta.clone(), source_weights).unwrap(),
        "probe",
        9,
        recipe('b'),
    )
    .unwrap();

    let reloaded = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir.path()).unwrap();
    assert_eq!(
        reloaded
            .source
            .vae()
            .latent_spread
            .unwrap()
            .covariance_weight()
            .unwrap()
            .to_bits(),
        precise_weight.to_bits()
    );
    assert!(reloaded.verify_source_checkpoint(source_dir.path()).is_ok());

    source_meta.latent_spread = Some(
        crate::VaeLatentSpread::new(0.05, 0.25)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(
        reloaded
            .verify_source_checkpoint(source_dir.path())
            .is_err()
    );
}

#[test]
fn haar_detail_probe_source_verification_preserves_and_checks_logvar_clamp() {
    let device = crate::cpu_device();
    let config = source_config(DecoderCarrierConfig::shape_and_level(
        1,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let vae = config.try_init(&device).unwrap();
    let (encoder, decoder, _) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let source_dir = tempfile::tempdir().unwrap();
    let weights_file = stage_weights(source_dir.path(), &params, 7).unwrap();
    let clamp = crate::VaeLogvarClamp::new(-12.0, 4.0).unwrap();
    let mut source_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), weights_file).unwrap(),
        config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: Some(clamp),
    };
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    let source_weights = source_meta
        .provenance
        .weights_fingerprint(source_dir.path())
        .unwrap();
    let probe_dir = tempfile::tempdir().unwrap();
    let probe = probe();
    HaarDetailProbeCheckpointMeta::save_probe(
        probe_dir.path(),
        &probe,
        normalization_artifact(),
        HaarDetailProbeSource::new(source_meta.clone(), source_weights).unwrap(),
        "probe",
        9,
        recipe('b'),
    )
    .unwrap();

    let reloaded = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir.path()).unwrap();
    assert_eq!(reloaded.source.vae().logvar_clamp, Some(clamp));
    assert!(reloaded.verify_source_checkpoint(source_dir.path()).is_ok());

    source_meta.logvar_clamp = Some(crate::VaeLogvarClamp::new(-10.0, 4.0).unwrap());
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(
        reloaded
            .verify_source_checkpoint(source_dir.path())
            .is_err()
    );

    source_meta.logvar_clamp = None;
    source_meta
        .save(source_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(
        reloaded
            .verify_source_checkpoint(source_dir.path())
            .is_err()
    );

    // Malformed embedded `"logvar_clamp": null` must fail sidecar decoding.
    let probe_meta_path = probe_dir.path().join(crate::HAAR_DETAIL_PROBE_META_FILE);
    let mut raw: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&probe_meta_path).unwrap()).unwrap();
    raw["meta"]["source"]["vae"]["logvar_clamp"] = serde_json::Value::Null;
    std::fs::write(&probe_meta_path, serde_json::to_vec(&raw).unwrap()).unwrap();
    assert!(HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir.path()).is_err());
}

#[test]
fn checkpoint_rejects_wrong_normalization_and_non_factorized_source_before_write() {
    let probe = probe();
    let source_weights = Fingerprint::of("source-weights").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let alternate = {
        let bands = HaarBands::new(
            8,
            [
                vec![1.0, 3.0],
                vec![1.0, 4.0],
                vec![1.0, 5.0],
                vec![1.0, 6.0],
            ],
        )
        .unwrap();
        let mut fitter = HaarNormalizationFitter::new(2).unwrap();
        fitter.push(&bands).unwrap();
        fitter.finish().unwrap()
    };
    assert!(
        HaarDetailProbeCheckpointMeta::save_probe(
            dir.path(),
            &probe,
            alternate,
            HaarDetailProbeSource::new(
                source_meta(DecoderCarrierConfig::shape_and_level(
                    1,
                    DecoderCarrierLevel::new(0.1).unwrap(),
                )),
                source_weights,
            )
            .unwrap(),
            "probe",
            1,
            recipe('b'),
        )
        .is_err()
    );
    assert!(
        HaarDetailProbeSource::new(source_meta(DecoderCarrierConfig::Direct), source_weights,)
            .is_err()
    );
    assert!(
        serde_json::from_value::<HaarDetailProbeSource>(serde_json::json!({
            "vae": source_meta(DecoderCarrierConfig::Direct),
            "weights": source_weights,
        }))
        .is_err()
    );
    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[test]
fn adapter_source_rejects_clock_channel_and_latent_drift() {
    let teacher_weights = Fingerprint::of("teacher-weights").unwrap();
    let source = HaarDetailAdapterSource::new(adapter_teacher_meta(2, 1), teacher_weights).unwrap();
    assert_eq!(
        source.adapter_config(),
        HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
    );
    assert_eq!(
        HaarDetailAdapterSource::new(adapter_teacher_meta(2, 2), teacher_weights)
            .unwrap()
            .adapter_config(),
        HaarDetailAdapterConfig::new(2, ChannelLayout::Stereo)
    );
    assert!(HaarDetailAdapterSource::new(adapter_teacher_meta(2, 3), teacher_weights).is_err());
    let mut wide_teacher = adapter_teacher_meta(2, 1);
    wide_teacher.config = HaarDetailProbeConfig::four_channel_v1();
    assert!(HaarDetailAdapterSource::new(wide_teacher, teacher_weights).is_err());
    assert!(
        HaarDetailAdapterSource::new(
            HaarDetailProbeCheckpointMeta::new(
                CheckpointMeta::new("teacher", 9, recipe('b'), "teacher.helw").unwrap(),
                HaarDetailProbeConfig::default(),
                normalization_artifact(),
                HaarDetailProbeSource::new(
                    source_meta(DecoderCarrierConfig::shape_and_level(
                        1,
                        DecoderCarrierLevel::new(0.1).unwrap(),
                    )),
                    Fingerprint::of("source-weights").unwrap(),
                )
                .unwrap(),
            )
            .unwrap(),
            teacher_weights,
        )
        .is_err()
    );

    let provenance = CheckpointMeta::new("adapter", 11, recipe('c'), "adapter.helw").unwrap();
    assert!(
        HaarDetailAdapterCheckpointMeta::new(
            provenance,
            HaarDetailAdapterConfig::new(3, ChannelLayout::Mono),
            source,
        )
        .is_err()
    );
}

#[test]
fn adapter_checkpoint_round_trip_restores_source_bound_weights() {
    let device = crate::cpu_device();
    device.seed(41);
    let source = HaarDetailAdapterSource::new(
        adapter_teacher_meta(2, 1),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap();
    let adapter = source
        .adapter_config()
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let input = HaarDetailAdapterInput::new(64, signal(1, 2, 2)).unwrap();
    let expected = adapter.forward(input.clone()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let adapter_recipe = recipe('c');

    let saved = HaarDetailAdapterCheckpointMeta::save_adapter(
        dir.path(),
        &adapter,
        source,
        "adapter",
        11,
        adapter_recipe,
    )
    .unwrap();
    assert_eq!(
        saved.config,
        HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
    );
    let (loaded_meta, loaded) =
        load_haar_detail_adapter(dir.path(), &adapter_recipe, &device).unwrap();
    assert_eq!(
        loaded_meta.source.probe_weights(),
        Fingerprint::of("teacher-weights").unwrap()
    );
    let actual = loaded.forward(input.clone()).unwrap();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert_eq!(
            actual.clone().into_data().try_to_vec::<f32>().unwrap(),
            expected.clone().into_data().try_to_vec::<f32>().unwrap()
        );
    }

    let sidecar_path = dir.path().join(HAAR_DETAIL_ADAPTER_META_FILE);
    let mut legacy: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&sidecar_path).unwrap()).unwrap();
    assert_eq!(legacy["schema"], 3);
    legacy["schema"] = serde_json::json!(2);
    legacy["meta"]["source"]["probe"]
        .as_object_mut()
        .unwrap()
        .remove("objective");
    std::fs::write(&sidecar_path, serde_json::to_vec_pretty(&legacy).unwrap()).unwrap();
    let (legacy_meta, legacy_adapter) =
        load_haar_detail_adapter(dir.path(), &adapter_recipe, &device).unwrap();
    assert_eq!(
        legacy_meta.source.probe().objective,
        HaarDetailProbeObjectiveProfile::NormalizedL1
    );
    assert!(legacy_adapter.forward(input).is_ok());
    assert!(load_haar_detail_adapter(dir.path(), &recipe('d'), &device).is_err());
}

#[test]
fn carrier_haar_adapter_checkpoint_round_trip_restores_topology() {
    let device = crate::cpu_device();
    device.seed(43);
    let source = HaarDetailAdapterSource::new(
        adapter_teacher_meta(2, 1),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap();
    let config = source.adapter_config_with_input_path(HaarDetailAdapterInputPath::CarrierHaar);
    let adapter = config
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let carrier = (0..64)
        .map(|index| (index as f32 * 0.17).sin() * 0.2)
        .collect::<Vec<_>>();
    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier,
        &source.probe().normalization,
    )
    .unwrap()
    .into_tensors(&device);
    let input = HaarDetailAdapterInput::with_carrier_haar(64, signal(1, 2, 2), features).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let adapter_recipe = recipe('c');

    HaarDetailAdapterCheckpointMeta::save_adapter(
        dir.path(),
        &adapter,
        source,
        "carrier-adapter",
        11,
        adapter_recipe,
    )
    .unwrap();
    let (loaded_meta, loaded) =
        load_haar_detail_adapter(dir.path(), &adapter_recipe, &device).unwrap();

    assert_eq!(loaded_meta.config, config);
    assert!(loaded.forward(input).is_ok());
}

#[test]
fn carrier_haar_history_checkpoint_round_trip_restores_topology() {
    let device = crate::cpu_device();
    device.seed(47);
    let source = HaarDetailAdapterSource::new(
        adapter_teacher_meta(2, 1),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap();
    let config =
        source.adapter_config_with_input_path(HaarDetailAdapterInputPath::CarrierHaarHistory);
    let adapter = config
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let carrier = (0..64)
        .map(|index| (index as f32 * 0.17).sin() * 0.2)
        .collect::<Vec<_>>();
    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier,
        &source.probe().normalization,
    )
    .unwrap()
    .into_tensors(&device);
    let input = HaarDetailAdapterInput::with_carrier_haar(64, signal(1, 2, 2), features).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let adapter_recipe = recipe('c');

    HaarDetailAdapterCheckpointMeta::save_adapter(
        dir.path(),
        &adapter,
        source,
        "carrier-history-adapter",
        11,
        adapter_recipe,
    )
    .unwrap();
    let (loaded_meta, loaded) =
        load_haar_detail_adapter(dir.path(), &adapter_recipe, &device).unwrap();

    assert_eq!(loaded_meta.config, config);
    assert!(loaded.forward(input).is_ok());
}

#[test]
fn carrier_haar_causal_tower_checkpoint_round_trip_restores_topology() {
    let device = crate::cpu_device();
    device.seed(53);
    let source = HaarDetailAdapterSource::new(
        adapter_teacher_meta(2, 1),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap();
    let config =
        source.adapter_config_with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    let adapter = config
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let carrier = (0..64)
        .map(|index| (index as f32 * 0.17).sin() * 0.2)
        .collect::<Vec<_>>();
    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier,
        &source.probe().normalization,
    )
    .unwrap()
    .into_tensors(&device);
    let input = HaarDetailAdapterInput::with_carrier_haar(64, signal(1, 2, 2), features).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let adapter_recipe = recipe('c');

    HaarDetailAdapterCheckpointMeta::save_adapter(
        dir.path(),
        &adapter,
        source,
        "carrier-causal-tower-adapter",
        11,
        adapter_recipe,
    )
    .unwrap();
    let (loaded_meta, loaded) =
        load_haar_detail_adapter(dir.path(), &adapter_recipe, &device).unwrap();

    assert_eq!(loaded_meta.config, config);
    assert!(loaded.forward(input).is_ok());
}

#[test]
fn adapter_source_verification_rejects_teacher_metadata_and_weight_drift() {
    let device = crate::cpu_device();
    let config = adapter_source_config(2, 1);
    let vae = config.try_init(&device).unwrap();
    let (encoder, decoder, _) = vae.into_parts();
    let vae_dir = tempfile::tempdir().unwrap();
    let vae_weights =
        stage_weights(vae_dir.path(), &VaeParams::from_parts(encoder, decoder), 7).unwrap();
    let vae_meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), vae_weights).unwrap(),
        config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    vae_meta.save(vae_dir.path().join(VAE_META_FILE)).unwrap();
    let vae_fingerprint = vae_meta
        .provenance
        .weights_fingerprint(vae_dir.path())
        .unwrap();

    let probe_dir = tempfile::tempdir().unwrap();
    let teacher = probe();
    let teacher_meta = HaarDetailProbeCheckpointMeta::save_probe(
        probe_dir.path(),
        &teacher,
        normalization_artifact(),
        HaarDetailProbeSource::new(vae_meta.clone(), vae_fingerprint).unwrap(),
        "teacher",
        9,
        recipe('b'),
    )
    .unwrap();
    let teacher_fingerprint = teacher_meta
        .provenance
        .weights_fingerprint(probe_dir.path())
        .unwrap();
    let source = HaarDetailAdapterSource::new(teacher_meta.clone(), teacher_fingerprint).unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_ok()
    );

    let mut changed_meta = teacher_meta.clone();
    changed_meta.provenance.run_id = "replacement".to_owned();
    changed_meta
        .save(probe_dir.path().join(HAAR_DETAIL_PROBE_META_FILE))
        .unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_err()
    );
    teacher_meta
        .save(probe_dir.path().join(HAAR_DETAIL_PROBE_META_FILE))
        .unwrap();

    let mut changed_vae_meta = vae_meta.clone();
    changed_vae_meta.beta = 0.2;
    changed_vae_meta
        .save(vae_dir.path().join(VAE_META_FILE))
        .unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_err()
    );
    vae_meta.save(vae_dir.path().join(VAE_META_FILE)).unwrap();

    let vae_weights_path = vae_meta.provenance.resolve_weights(vae_dir.path()).unwrap();
    let original_vae_weights = std::fs::read(&vae_weights_path).unwrap();
    device.seed(97);
    let replacement_vae = vae_meta.config.try_init(&device).unwrap();
    let (encoder, decoder, _) = replacement_vae.into_parts();
    crate::save_weights(&VaeParams::from_parts(encoder, decoder), &vae_weights_path).unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_err()
    );
    std::fs::write(&vae_weights_path, original_vae_weights).unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_ok()
    );

    device.seed(99);
    let replacement = HaarDetailProbeConfig::default()
        .try_init(normalization(), &device)
        .unwrap();
    crate::save_weights(
        &replacement,
        teacher_meta
            .provenance
            .resolve_weights(probe_dir.path())
            .unwrap(),
    )
    .unwrap();
    assert!(
        source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_err()
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn streamed_band_autoencoder_matches_full(blocks in prop::collection::vec(1usize..6, 1..6)) {
        let device = crate::cpu_device();
        device.seed(29);
        let model = BandAutoencoder::try_init(BAND_CODE_CHANNELS, &device).unwrap();
        let total_code_frames: usize = blocks.iter().sum();
        let input = signal(1, 1, total_code_frames * BAND_CODE_DECIMATION);
        let full = model.decode(model.encode(input.clone()));
        let mut encoder_cache = model.encoder.empty_cache(1, &device);
        let mut decoder_cache = model.decoder.empty_cache(1, &device);
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &code_frames in &blocks {
            let band_frames = code_frames * BAND_CODE_DECIMATION;
            let chunk = input.clone().narrow(2, offset, band_frames);
            let code = model
                .encoder
                .forward_streaming(&mut encoder_cache, pack_band_blocks(chunk))
                .unwrap();
            pieces.push(unpack_band_blocks(
                model
                    .decoder
                    .forward_streaming(&mut decoder_cache, code)
                    .unwrap(),
            ));
            offset += band_frames;
        }
        let streamed = Tensor::cat(pieces, 2);
        prop_assert_eq!(streamed.dims(), full.dims());
        prop_assert_eq!(max_abs_diff(streamed, full), 0.0);
    }

    #[test]
    fn streamed_probe_matches_full(blocks in prop::collection::vec(1usize..5, 1..5)) {
        let probe = probe();
        let total_code_frames: usize = blocks.iter().sum();
        let input = bands(1, total_code_frames * BAND_CODE_DECIMATION);
        let full = probe.forward(input.clone()).unwrap();
        let mut cache = probe.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &code_frames in &blocks {
            let frames = code_frames * BAND_CODE_DECIMATION;
            let chunk = BandSignalSet::new(
                frames * HAAR_DECIMATION,
                normalization(),
                OwnedBandTensor::new(input.low().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.low_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.high_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.high().tensor().clone().narrow(2, offset, frames)),
            ).unwrap();
            let output = probe.forward_streaming(&mut cache, chunk).unwrap();
            low.push(output.low.into_tensor());
            low_mid.push(output.low_mid.into_tensor());
            high_mid.push(output.high_mid.into_tensor());
            high.push(output.high.into_tensor());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low.into_tensor()),
            (Tensor::cat(low_mid, 2), full.low_mid.into_tensor()),
            (Tensor::cat(high_mid, 2), full.high_mid.into_tensor()),
            (Tensor::cat(high, 2), full.high.into_tensor()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }

    #[test]
    fn streamed_encoder_capability_matches_full(blocks in prop::collection::vec(1usize..5, 1..5)) {
        let device = crate::cpu_device();
        let total_code_frames: usize = blocks.iter().sum();
        let (encoder, _) = probe().into_parts();
        let input = bands(1, total_code_frames * BAND_CODE_DECIMATION);
        let full = encoder.encode(input.clone()).unwrap();
        let mut cache = encoder.empty_cache(1, &device);
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &code_frames in &blocks {
            let frames = code_frames * BAND_CODE_DECIMATION;
            let chunk = BandSignalSet::new(
                frames * HAAR_DECIMATION,
                normalization(),
                OwnedBandTensor::new(input.low().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.low_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.high_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(input.high().tensor().clone().narrow(2, offset, frames)),
            ).unwrap();
            let output = encoder.encode_streaming(&mut cache, chunk).unwrap();
            low.push(output.low.into_tensor());
            low_mid.push(output.low_mid.into_tensor());
            high_mid.push(output.high_mid.into_tensor());
            high.push(output.high.into_tensor());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low.into_tensor()),
            (Tensor::cat(low_mid, 2), full.low_mid.into_tensor()),
            (Tensor::cat(high_mid, 2), full.high_mid.into_tensor()),
            (Tensor::cat(high, 2), full.high.into_tensor()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }

    #[test]
    fn streamed_decoder_capability_matches_full(blocks in prop::collection::vec(1usize..5, 1..5)) {
        let device = crate::cpu_device();
        let total_code_frames: usize = blocks.iter().sum();
        let (encoder, decoder) = probe().into_parts();
        let codes = encoder
            .encode(bands(1, total_code_frames * BAND_CODE_DECIMATION))
            .unwrap();
        let full = decoder.decode(codes.clone()).unwrap();
        let mut cache = decoder.empty_cache(1, &device);
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &frames in &blocks {
            let chunk = BandCodeSet::from_bands(
                codes.config(),
                frames * HaarDetailProbeConfig::default().block_samples(),
                normalization(),
                OwnedBandTensor::new(codes.low().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(codes.low_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(codes.high_mid().tensor().clone().narrow(2, offset, frames)),
                OwnedBandTensor::new(codes.high().tensor().clone().narrow(2, offset, frames)),
            ).unwrap();
            let output = decoder.decode_streaming(&mut cache, chunk).unwrap();
            low.push(output.low.into_tensor());
            low_mid.push(output.low_mid.into_tensor());
            high_mid.push(output.high_mid.into_tensor());
            high.push(output.high.into_tensor());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low.into_tensor()),
            (Tensor::cat(low_mid, 2), full.low_mid.into_tensor()),
            (Tensor::cat(high_mid, 2), full.high_mid.into_tensor()),
            (Tensor::cat(high, 2), full.high.into_tensor()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }
}
