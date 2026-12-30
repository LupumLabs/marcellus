use helena::Fingerprint;
use helena_dsp::HaarNormalizationFitter;
use helena_model::{
    CheckpointMeta, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig,
    EncoderConfig, EncoderStageConfig, HaarDetailProbeConfig, HaarDetailProbeSource,
    NoiseBandSynthConfig, VaeCheckpointMeta, VaeConfig,
};

use super::*;

#[test]
fn mismatch_indices_must_be_a_derangement() {
    assert!(validate_mismatch_indices(3, &[1, 2, 0]).is_ok());
    assert!(validate_mismatch_indices(3, &[0, 2, 1]).is_err());
    assert!(validate_mismatch_indices(3, &[1, 1, 0]).is_err());
    assert!(validate_mismatch_indices(3, &[1, 2]).is_err());
}

#[test]
fn codec_evaluates_all_controls_without_refitting_normalization() {
    let residual = (0..32)
        .map(|index| (index as f32 * 0.31).sin())
        .collect::<Vec<_>>();
    let analyzed = HaarFilterbank::analyze(&residual);
    let mut fitter = HaarNormalizationFitter::new(analyzed.frames()).unwrap();
    fitter.push(&analyzed).unwrap();
    let normalization = fitter.finish().unwrap();
    let source =
        HaarDetailProbeSource::new(source_meta(), Fingerprint::of("weights").unwrap()).unwrap();
    let meta = HaarDetailProbeCheckpointMeta::new(
        CheckpointMeta::new("probe", 1, recipe('b'), "probe.helw").unwrap(),
        HaarDetailProbeConfig::default(),
        normalization.clone(),
        source,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let mismatched = HaarDetailProbeConfig::four_channel_v1()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    assert!(HaarDetailProbeCodec::new(&meta, mismatched, device.clone()).is_err());
    let probe = HaarDetailProbeConfig::default()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let codec = HaarDetailProbeCodec::new(&meta, probe, device).unwrap();
    let first = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        residual,
    )
    .unwrap();
    let second = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        (0..32)
            .map(|index| (index as f32 * 0.17 + 0.4).cos())
            .collect(),
    )
    .unwrap();

    let residuals = [first, second];
    let evaluated = codec.evaluate_batch(&residuals, &[1, 0]).unwrap();

    for outputs in [
        evaluated.identity(),
        evaluated.zero(),
        evaluated.temporal_mean(),
        evaluated.mismatch(),
        evaluated.band_ablation(HaarBand::Low),
        evaluated.band_ablation(HaarBand::High),
    ] {
        assert_eq!(outputs.len(), 2);
        assert!(outputs.iter().all(|output| output.frames() == 32));
    }
    let variation = HaarDetailDonorVariation::new(
        HaarBandMask::HIGH,
        vec![
            HaarDetailDonorPair::new(0, 1).unwrap(),
            HaarDetailDonorPair::new(1, 0).unwrap(),
        ],
    )
    .unwrap();
    let donor = codec
        .evaluate_donor_variations(&residuals, &[variation])
        .unwrap();
    assert_eq!(donor.variations().len(), 1);
    assert_eq!(donor.variations()[0].len(), 2);
    assert!(
        donor.variations()[0]
            .iter()
            .all(|output| output.frames() == 32)
    );
    let third = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        (0..32)
            .map(|index| (index as f32 * 0.11 - 0.3).sin())
            .collect(),
    )
    .unwrap();
    let donor_inputs = [residuals[1].clone(), third];
    let donor_array = codec
        .evaluate_donor_intervention_array(
            &residuals[0],
            &donor_inputs,
            HaarDetailDonorArrayInterventionSpec::new(
                &[
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH),
                    HaarDetailDonorArrayIntervention::BlockInnovation {
                        mask: HaarBandMask::HIGH_MID.union(HaarBandMask::HIGH),
                        block_frames: helena_model::HaarCodeBlockFrames::new(2).unwrap(),
                    },
                ],
                std::num::NonZeroUsize::new(2).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(donor_array.identity().frames(), 32);
    assert_eq!(donor_array.donor_identities().len(), 2);
    for (donor, decoded) in donor_inputs.iter().zip(donor_array.donor_identities()) {
        let expected = codec.decode(codec.encode(donor).unwrap()).unwrap();
        assert_eq!(decoded.samples(), expected.samples());
    }
    assert_eq!(donor_array.variations().len(), 2);
    assert!(donor_array.variations().iter().all(|variation| {
        variation.candidates().len() == 2
            && variation
                .candidates()
                .iter()
                .all(|candidate| candidate.frames() == 32)
            && variation.donor_code_rms_distances().len() == 2
            && variation
                .donor_code_rms_distances()
                .iter()
                .all(|distance| distance.is_finite() && *distance > 0.0)
            && variation.candidate_code_rms_distances().len() == 2
            && variation.candidate_code_rms_distance_floors().len() == 2
            && variation
                .candidate_code_rms_distances()
                .iter()
                .zip(variation.candidate_code_rms_distance_floors())
                .all(|(distance, floor)| distance.is_finite() && distance > floor)
    }));
    let identical_donor = codec
        .evaluate_donor_array(
            &residuals[0],
            &residuals[..1],
            HaarDetailDonorArraySpec::new(&[HaarBandMask::ALL], std::num::NonZeroUsize::MIN)
                .unwrap(),
        )
        .unwrap();
    assert_eq!(
        identical_donor.variations()[0].donor_code_rms_distances(),
        &[0.0]
    );
    assert_eq!(
        identical_donor.variations()[0].candidate_code_rms_distances(),
        &[0.0]
    );
    assert!(identical_donor.variations()[0].candidate_code_rms_distance_floors()[0] > 0.0);
    let identical_innovation = codec
        .evaluate_donor_intervention_array(
            &residuals[0],
            &residuals[..1],
            HaarDetailDonorArrayInterventionSpec::new(
                &[HaarDetailDonorArrayIntervention::BlockInnovation {
                    mask: HaarBandMask::LOW,
                    block_frames: helena_model::HaarCodeBlockFrames::new(2).unwrap(),
                }],
                std::num::NonZeroUsize::MIN,
            )
            .unwrap(),
        )
        .unwrap();
    assert!(
        identical_innovation.variations()[0].candidate_code_rms_distances()[0]
            <= identical_innovation.variations()[0].candidate_code_rms_distance_floors()[0]
    );
    assert_eq!(codec.normalization, normalization);
}

fn recipe(byte: char) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!(
        "sha256:{}",
        byte.to_string().repeat(64)
    )))
    .unwrap()
}

fn source_meta() -> VaeCheckpointMeta {
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
        .with_in_channels(1)
        .with_base_channels(4)
        .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            1,
            DecoderCarrierLevel::new(0.1).unwrap(),
        ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 1, recipe('a'), "source.helw").unwrap(),
        config: VaeConfig::new(encoder, decoder, synth),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}
