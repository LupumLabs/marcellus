use helena::{ChannelLayout, SampleRate};

use super::*;

#[test]
fn request_closes_partial_array_configuration() {
    let windows = NonZeroUsize::new(16).unwrap();
    let variants = NonZeroUsize::new(1).unwrap();

    assert_eq!(
        DonorArrayRequest::new(None, None, 0, 0).unwrap(),
        DonorArrayRequest::Disabled
    );
    assert!(DonorArrayRequest::new(Some(windows), None, 0, 0).is_err());
    assert!(DonorArrayRequest::new(None, Some(variants), 0, 0).is_err());
    assert_eq!(
        DonorArrayRequest::new(Some(windows), Some(variants), 2, 1).unwrap(),
        DonorArrayRequest::Enabled {
            sequence_windows: windows,
            variants,
            source_index: 2,
            block_index: 1,
        }
    );
}

#[test]
fn slicing_preserves_the_declared_source_interval() {
    let rate = SampleRate::try_from(48_000).unwrap();
    let source = Pcm::new(
        rate,
        ChannelLayout::Stereo,
        (0..256).map(|value| value as f32).collect(),
    )
    .unwrap();
    let sliced = slice_pcm(
        &source,
        HaarDetailEvaluationCoordinate {
            source_index: 0,
            block_index: 0,
            start_frame: 32,
            end_frame: 64,
        },
    )
    .unwrap();

    assert_eq!(sliced.frames(), 32);
    assert_eq!(sliced.samples(), &source.samples()[64..128]);
}

#[test]
fn montage_has_constant_extent_and_bounded_silence_between_clips() {
    let rate = SampleRate::try_from(48_000).unwrap();
    let clip = Pcm::silence(rate, ChannelLayout::Mono, 48_000).unwrap();
    let montage = array_montage(&clip, &clip, &[&clip, &clip]).unwrap();

    assert_eq!(montage.frames(), 4 * 48_000 + 3 * 12_000);
}

#[test]
fn synchronized_family_montages_have_equal_timelines() {
    let rate = SampleRate::try_from(48_000).unwrap();
    let clip_frames = 8;
    let original = Pcm::new(rate, ChannelLayout::Mono, vec![0.25; clip_frames]).unwrap();
    let candidates = vec![
        Pcm::new(rate, ChannelLayout::Mono, vec![0.5; clip_frames]).unwrap(),
        Pcm::new(rate, ChannelLayout::Mono, vec![0.75; clip_frames]).unwrap(),
        Pcm::new(rate, ChannelLayout::Mono, vec![1.0; clip_frames]).unwrap(),
    ];
    let slots = NonZeroUsize::new(candidates.len()).unwrap();

    let repeated = repeated_montage(&original, slots).unwrap();
    let varied = candidate_montage(&candidates, slots).unwrap();
    let separator_frames = rate.get() as usize / 4;
    let slot_stride = clip_frames + separator_frames;

    assert_eq!(repeated.frames(), varied.frames());
    assert_eq!(repeated.frames(), 3 * clip_frames + 2 * separator_frames);
    for (slot, candidate) in candidates.iter().enumerate() {
        let start = slot * slot_stride;
        assert_eq!(repeated.samples()[start], 0.25);
        assert_eq!(varied.samples()[start], candidate.samples()[0]);
        assert_eq!(
            &varied.samples()[start..start + clip_frames],
            candidate.samples()
        );
    }
}

#[test]
fn attribution_montage_orders_target_donor_candidate_triplets() {
    let rate = SampleRate::try_from(48_000).unwrap();
    let target = Pcm::new(rate, ChannelLayout::Mono, vec![1.0; 8]).unwrap();
    let donors = vec![
        Pcm::new(rate, ChannelLayout::Mono, vec![2.0; 8]).unwrap(),
        Pcm::new(rate, ChannelLayout::Mono, vec![3.0; 8]).unwrap(),
    ];
    let candidates = vec![
        Pcm::new(rate, ChannelLayout::Mono, vec![4.0; 8]).unwrap(),
        Pcm::new(rate, ChannelLayout::Mono, vec![5.0; 8]).unwrap(),
    ];

    let montage = attribution_montage(&target, &donors, &candidates).unwrap();
    let stride = target.frames() + rate.get() as usize / 4;

    assert_eq!(montage.samples()[0], 1.0);
    assert_eq!(montage.samples()[stride], 2.0);
    assert_eq!(montage.samples()[2 * stride], 4.0);
    assert_eq!(montage.samples()[3 * stride], 1.0);
    assert_eq!(montage.samples()[4 * stride], 3.0);
    assert_eq!(montage.samples()[5 * stride], 5.0);
}

#[test]
fn structural_interventions_require_donor_and_candidate_displacement() {
    let donors = NonZeroUsize::new(2).unwrap();

    assert!(
        validate_code_distances(
            HaarDetailDonorArrayMode::Compatibility,
            &[0.0, 1.0],
            &[0.0, 1.0],
            &[1e-5, 1e-5],
            donors,
        )
        .is_ok()
    );
    assert!(
        validate_code_distances(
            HaarDetailDonorArrayMode::StructuralMismatch,
            &[0.0, 1.0],
            &[1.0, 1.0],
            &[1e-5, 1e-5],
            donors,
        )
        .is_err()
    );
    assert!(
        validate_code_distances(
            HaarDetailDonorArrayMode::TargetAnchoredInnovation,
            &[1.0, 1.0],
            &[1e-6, 1.0],
            &[1e-5, 1e-5],
            donors,
        )
        .is_err()
    );
    assert!(
        validate_code_distances(
            HaarDetailDonorArrayMode::TargetAnchoredInnovation,
            &[1.0, 1.0],
            &[1e-4, 1.0],
            &[1e-5, 1e-5],
            donors,
        )
        .is_ok()
    );
}

#[test]
fn target_anchored_profile_owns_three_low_band_scales() {
    let variations = variation_specs(
        HaarDetailDonorArrayMode::TargetAnchoredInnovation,
        SampleRate::try_from(48_000).unwrap(),
    )
    .unwrap();

    assert_eq!(
        variations
            .iter()
            .map(|variation| variation.label)
            .collect::<Vec<_>>(),
        [
            "low-innovation-040ms",
            "low-innovation-080ms",
            "low-innovation-160ms",
        ]
    );
    assert_eq!(
        variations
            .iter()
            .map(|variation| match variation.intervention {
                HaarDetailDonorArrayIntervention::BlockInnovation { mask, block_frames } =>
                    (mask, block_frames.get()),
                HaarDetailDonorArrayIntervention::BandTransplant(_) => {
                    panic!("target-anchored profile used a full band transplant")
                }
                HaarDetailDonorArrayIntervention::CenteredInnovation { .. } => {
                    panic!("target-anchored profile used additive innovation")
                }
            })
            .collect::<Vec<_>>(),
        [
            (HaarBandMask::LOW, 120),
            (HaarBandMask::LOW, 240),
            (HaarBandMask::LOW, 480),
        ]
    );
}

#[test]
fn target_anchored_scales_follow_the_authenticated_audio_clock() {
    let variations = variation_specs(
        HaarDetailDonorArrayMode::TargetAnchoredInnovation,
        SampleRate::try_from(16_000).unwrap(),
    )
    .unwrap();
    assert_eq!(
        variations
            .iter()
            .map(|variation| match variation.intervention {
                HaarDetailDonorArrayIntervention::BlockInnovation { block_frames, .. } => {
                    block_frames.get()
                }
                HaarDetailDonorArrayIntervention::BandTransplant(_)
                | HaarDetailDonorArrayIntervention::CenteredInnovation { .. } => unreachable!(),
            })
            .collect::<Vec<_>>(),
        [40, 80, 160]
    );
    assert!(
        variation_specs(
            HaarDetailDonorArrayMode::TargetAnchoredInnovation,
            SampleRate::try_from(44_100).unwrap(),
        )
        .is_err()
    );
}

#[test]
fn continuous_profile_owns_three_bounded_low_band_gains() {
    let variations = variation_specs(
        HaarDetailDonorArrayMode::ContinuousInnovation,
        SampleRate::try_from(48_000).unwrap(),
    )
    .unwrap();

    assert_eq!(
        variations
            .iter()
            .map(|variation| (variation.label, variation.intervention))
            .collect::<Vec<_>>(),
        [
            (
                "low-continuous-innovation-05pct",
                HaarDetailDonorArrayIntervention::CenteredInnovation {
                    mask: HaarBandMask::LOW,
                    gain: HaarInnovationGain::from_per_mille(50).unwrap(),
                },
            ),
            (
                "low-continuous-innovation-10pct",
                HaarDetailDonorArrayIntervention::CenteredInnovation {
                    mask: HaarBandMask::LOW,
                    gain: HaarInnovationGain::from_per_mille(100).unwrap(),
                },
            ),
            (
                "low-continuous-innovation-20pct",
                HaarDetailDonorArrayIntervention::CenteredInnovation {
                    mask: HaarBandMask::LOW,
                    gain: HaarInnovationGain::from_per_mille(200).unwrap(),
                },
            ),
        ]
    );
}
