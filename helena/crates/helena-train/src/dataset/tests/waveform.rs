use std::num::NonZeroUsize;

use helena::{ChannelLayout, Error, Pcm};
use helena_data::audio;

use super::*;

#[test]
fn waveform_batches_are_manifest_ordered_and_windowed() {
    let manifest = paired_manifest(8);
    let config = waveform_config();
    let targets = vec![
        TargetWaveform::new(1, pcm(&[10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0])),
        TargetWaveform::new(0, pcm(&[0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0])),
    ];

    let batches = assemble_waveform_batches(&manifest, &config, targets).unwrap();

    assert_eq!(batches.len(), 4);
    assert_eq!(batches[0].samples(), &[0.0, 1.0, 2.0, 3.0]);
    assert_eq!(batches[1].samples(), &[4.0, 5.0, 6.0, 7.0]);
    assert_eq!(batches[2].samples(), &[10.0, 11.0, 12.0, 13.0]);
    assert_eq!(batches[3].samples(), &[14.0, 15.0, 16.0, 17.0]);
    assert_eq!(batches[0].source().unwrap().item_index, 0);
    assert_eq!(batches[0].source().unwrap().window_index, 0);
    assert_eq!(batches[0].source().unwrap().start_frame, 0);
    assert_eq!(batches[1].source().unwrap().window_index, 1);
    assert_eq!(batches[1].source().unwrap().start_frame, 4);
    assert_eq!(batches[2].source().unwrap().item_index, 1);
}

#[test]
fn bounded_waveform_batches_round_robin_over_items() {
    let manifest = paired_manifest(8);
    let config = waveform_config();
    let targets = vec![
        TargetWaveform::new(
            0,
            pcm(&[0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0]),
        ),
        TargetWaveform::new(
            1,
            pcm(&[
                20.0, 21.0, 22.0, 23.0, 24.0, 25.0, 26.0, 27.0, 28.0, 29.0, 30.0, 31.0,
            ]),
        ),
    ];

    let batches = assemble_waveform_batches_selected(
        &manifest,
        &config,
        targets,
        WaveformBatchSelection::Bounded(NonZeroUsize::new(4).unwrap()),
    )
    .unwrap();

    assert_eq!(batches.len(), 4);
    assert_eq!(batches[0].samples(), &[0.0, 1.0, 2.0, 3.0]);
    assert_eq!(batches[1].samples(), &[20.0, 21.0, 22.0, 23.0]);
    assert_eq!(batches[2].samples(), &[4.0, 5.0, 6.0, 7.0]);
    assert_eq!(batches[3].samples(), &[24.0, 25.0, 26.0, 27.0]);
    assert_eq!(batches[0].source().unwrap().item_index, 0);
    assert_eq!(batches[0].source().unwrap().window_index, 0);
    assert_eq!(batches[1].source().unwrap().item_index, 1);
    assert_eq!(batches[1].source().unwrap().window_index, 0);
    assert_eq!(batches[2].source().unwrap().item_index, 0);
    assert_eq!(batches[2].source().unwrap().window_index, 1);
}

#[test]
fn frame_regions_exclude_every_boundary_crossing_window() {
    let manifest = paired_manifest(8);
    let config = WaveformBatchConfig::new(
        sr(8),
        0.5,
        0.25,
        NonZeroUsize::new(2).unwrap(),
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap();
    let regions = WaveformFrameRegions::new(vec![
        vec![
            WaveformFrameRange::new(0, 4).unwrap(),
            WaveformFrameRange::new(8, 12).unwrap(),
        ],
        vec![WaveformFrameRange::new(2, 10).unwrap()],
    ])
    .unwrap();
    let targets = vec![
        TargetWaveform::new(
            0,
            pcm(&(0..12).map(|value| value as f32).collect::<Vec<_>>()),
        ),
        TargetWaveform::new(
            1,
            pcm(&(20..32).map(|value| value as f32).collect::<Vec<_>>()),
        ),
    ];

    let batches = assemble_waveform_batches_in_regions(
        &manifest,
        &config,
        targets,
        &regions,
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap();

    let coordinates = batches
        .iter()
        .map(|batch| {
            let source = batch.source().unwrap();
            (source.item_index, source.start_frame)
        })
        .collect::<Vec<_>>();
    assert_eq!(coordinates, vec![(0, 0), (1, 2), (0, 8), (1, 4)]);
    assert!(batches.iter().all(|batch| {
        let source = batch.source().unwrap();
        source.start_frame != 6
    }));
}

#[test]
fn bounded_region_selection_rotates_regions_within_each_item() {
    let manifest = paired_manifest(8);
    let config = waveform_config();
    let regions = WaveformFrameRegions::new(vec![
        vec![
            WaveformFrameRange::new(0, 4).unwrap(),
            WaveformFrameRange::new(4, 8).unwrap(),
            WaveformFrameRange::new(8, 12).unwrap(),
        ],
        vec![
            WaveformFrameRange::new(0, 4).unwrap(),
            WaveformFrameRange::new(4, 8).unwrap(),
            WaveformFrameRange::new(8, 12).unwrap(),
        ],
    ])
    .unwrap();
    let targets = vec![
        TargetWaveform::new(0, pcm(&[0.0; 12])),
        TargetWaveform::new(1, pcm(&[1.0; 12])),
    ];

    let batches = assemble_waveform_batches_in_regions(
        &manifest,
        &config,
        targets,
        &regions,
        NonZeroUsize::new(6).unwrap(),
    )
    .unwrap();
    let coordinates = batches
        .iter()
        .map(|batch| {
            let source = batch.source().unwrap();
            (source.item_index, source.start_frame)
        })
        .collect::<Vec<_>>();

    assert_eq!(
        coordinates,
        vec![(0, 0), (1, 0), (0, 4), (1, 4), (0, 8), (1, 8)]
    );
}

#[test]
fn frame_regions_reject_overlap_and_out_of_bounds_ranges() {
    let overlap = WaveformFrameRegions::new(vec![vec![
        WaveformFrameRange::new(0, 8).unwrap(),
        WaveformFrameRange::new(4, 12).unwrap(),
    ]]);
    assert!(overlap.is_err());

    let manifest = paired_manifest(8);
    let regions = WaveformFrameRegions::new(vec![
        vec![WaveformFrameRange::new(0, 16).unwrap()],
        vec![WaveformFrameRange::new(0, 4).unwrap()],
    ])
    .unwrap();
    let err = assemble_waveform_batches_in_regions(
        &manifest,
        &waveform_config(),
        vec![
            TargetWaveform::new(0, pcm(&[0.0; 8])),
            TargetWaveform::new(1, pcm(&[0.0; 8])),
        ],
        &regions,
        NonZeroUsize::new(2).unwrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn waveform_config_rejects_unaligned_windows() {
    let err = WaveformBatchConfig::new(
        sr(8),
        0.5,
        0.0,
        NonZeroUsize::new(3).unwrap(),
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn waveform_batches_require_exact_item_coverage() {
    let manifest = paired_manifest(8);
    let config = waveform_config();
    let err = assemble_waveform_batches(
        &manifest,
        &config,
        vec![TargetWaveform::new(0, pcm(&[0.0; 8]))],
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn waveform_batches_preserve_multichannel_audio() {
    let manifest = paired_manifest(8);
    let config = waveform_config();
    let stereo_a = stereo_pcm(&[
        0.0, 10.0, 1.0, 11.0, 2.0, 12.0, 3.0, 13.0, 4.0, 14.0, 5.0, 15.0, 6.0, 16.0, 7.0, 17.0,
    ]);
    let stereo_b = stereo_pcm(&[
        20.0, 30.0, 21.0, 31.0, 22.0, 32.0, 23.0, 33.0, 24.0, 34.0, 25.0, 35.0, 26.0, 36.0, 27.0,
        37.0,
    ]);
    let batches = assemble_waveform_batches(
        &manifest,
        &config,
        vec![
            TargetWaveform::new(0, stereo_a),
            TargetWaveform::new(1, stereo_b),
        ],
    )
    .unwrap();

    assert_eq!(batches.len(), 4);
    assert_eq!(batches[0].channels(), 2);
    assert_eq!(batches[0].frames(), 4);
    assert_eq!(
        batches[0].samples(),
        &[0.0, 10.0, 1.0, 11.0, 2.0, 12.0, 3.0, 13.0]
    );
    assert_eq!(
        batches[3].samples(),
        &[24.0, 34.0, 25.0, 35.0, 26.0, 36.0, 27.0, 37.0]
    );
}

#[test]
fn waveform_batches_reject_sample_rate_mismatch() {
    let manifest = paired_manifest(16);
    let config = waveform_config();
    let err = assemble_waveform_batches(
        &manifest,
        &config,
        vec![
            TargetWaveform::new(0, pcm(&[0.0; 8])),
            TargetWaveform::new(1, pcm(&[1.0; 8])),
        ],
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn waveform_config_counts_windows_after_resample() {
    let config = waveform_config();
    let half_rate = Pcm::new(sr(4), ChannelLayout::Mono, vec![0.0; 4]).unwrap();

    assert_eq!(config.window_count(&half_rate).unwrap(), 2);
    assert_eq!(config.window_count(&pcm(&[0.0; 3])).unwrap(), 0);
}

#[test]
fn waveform_config_count_matches_segment_rounding_at_half_frame() {
    let config = WaveformBatchConfig::new(
        sr(8_000),
        8.000937,
        0.0,
        NonZeroUsize::new(1).unwrap(),
        NonZeroUsize::new(1).unwrap(),
    )
    .unwrap();
    let too_short = Pcm::silence(sr(8_000), ChannelLayout::Mono, 64_007).unwrap();

    assert_eq!(config.window_frames().get(), 64_008);
    assert_eq!(config.window_count(&too_short).unwrap(), 0);
    assert_eq!(
        audio::segment(&too_short, config.window_seconds(), 0.0)
            .unwrap()
            .len(),
        0
    );
}
