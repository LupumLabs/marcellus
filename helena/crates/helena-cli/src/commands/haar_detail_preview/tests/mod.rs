use helena_infer::HaarDetailDonorPair;

use helena::{ChannelLayout, SampleRate};

use super::*;

#[test]
fn previews_are_opt_in_non_overlapping_and_refuse_overwrite() {
    let rate = SampleRate::try_from(8_000).unwrap();
    let coordinates = [
        coordinate(0),
        coordinate(2),
        coordinate(4),
        coordinate(6),
        coordinate(8),
    ];
    let originals = (0..5)
        .map(|index| pcm(rate, vec![index as f32 * 0.1; 4]))
        .collect::<Vec<_>>();
    let carriers = (0..5).map(|_| pcm(rate, vec![0.0; 4])).collect::<Vec<_>>();
    let residuals = originals.clone();
    let controls = [HaarDetailPreviewControl {
        name: "identity",
        residuals: &residuals,
    }];
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("previews");

    let reports = export_haar_detail_previews(HaarDetailPreviewSpec {
        out: Some(&out),
        source_count: 1,
        coordinates: &coordinates,
        originals: &originals,
        carriers: &carriers,
        controls: &controls,
    })
    .unwrap();

    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].windows, 3);
    assert_eq!(reports[0].frames, 12);
    assert_eq!(reports[0].files.len(), 3);
    for file in &reports[0].files {
        let reader = hound::WavReader::open(&file.path).unwrap();
        assert_eq!(reader.duration(), 12);
    }
    assert!(
        export_haar_detail_previews(HaarDetailPreviewSpec {
            out: Some(&out),
            source_count: 1,
            coordinates: &coordinates,
            originals: &originals,
            carriers: &carriers,
            controls: &controls,
        })
        .is_err()
    );
    assert!(
        export_haar_detail_previews(HaarDetailPreviewSpec {
            out: None,
            source_count: 1,
            coordinates: &coordinates,
            originals: &originals,
            carriers: &carriers,
            controls: &controls,
        })
        .unwrap()
        .is_empty()
    );
}

#[test]
fn donor_previews_are_bounded_forward_pairs_with_provenance() {
    let rate = SampleRate::try_from(8_000).unwrap();
    let coordinates = (0..2)
        .flat_map(|source| {
            (0..6).map(move |index| coordinate_for(source, source * 100 + index * 10))
        })
        .collect::<Vec<_>>();
    let originals = (0..12)
        .map(|index| pcm(rate, vec![index as f32 * 0.1; 4]))
        .collect::<Vec<_>>();
    let carriers = (0..12).map(|_| pcm(rate, vec![0.0; 4])).collect::<Vec<_>>();
    let identity = originals.clone();
    let pairs = [0, 2, 4, 6, 8, 10]
        .into_iter()
        .map(|target| HaarDetailDonorPair::new(target, target + 1).unwrap())
        .collect::<Vec<_>>();
    let residuals = pairs
        .iter()
        .map(|pair| originals[pair.target()].clone())
        .collect::<Vec<_>>();
    let lag = DonorLagPreviewData {
        lag_windows: 1,
        distance_frames: 10,
        pairs,
        donor_high_residuals: residuals.clone(),
        donor_high_mid_high_residuals: residuals,
    };
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("previews");
    fs::create_dir(&out).unwrap();

    let reports = export_haar_detail_donor_previews(HaarDetailDonorPreviewSpec {
        out: Some(&out),
        source_count: 2,
        rate,
        coordinates: &coordinates,
        originals: &originals,
        carriers: &carriers,
        identity_residuals: &identity,
        lags: &[lag],
    })
    .unwrap();

    assert_eq!(reports.len(), 6);
    assert_eq!(
        reports
            .iter()
            .map(|report| (report.target_index, report.donor_index))
            .collect::<Vec<_>>(),
        vec![(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)]
    );
    for report in &reports {
        assert_eq!(report.files.len(), 4);
        assert!(report.target_slot < DONOR_PREVIEW_TARGETS_PER_CELL);
        assert!(report.target_start_frame < report.donor_start_frame);
        for file in &report.files {
            let reader = hound::WavReader::open(&file.path).unwrap();
            assert_eq!(reader.duration(), 4);
            assert_eq!(
                file.sha256,
                helena::provenance::sha256_hex(&fs::read(&file.path).unwrap())
            );
            assert!(file.sha256.starts_with("sha256:"));
        }
    }
}

#[test]
fn donor_preview_allocation_is_independent_of_lag_argument_order() {
    let rate = SampleRate::try_from(8_000).unwrap();
    let coordinates = (0..13)
        .map(|index| HaarDetailEvaluationCoordinate {
            source_index: 0,
            block_index: 0,
            start_frame: index * 10,
            end_frame: index * 10 + 20,
        })
        .collect::<Vec<_>>();
    let originals = (0..13)
        .map(|index| pcm(rate, vec![index as f32 * 0.1; 4]))
        .collect::<Vec<_>>();
    let carriers = (0..13).map(|_| pcm(rate, vec![0.0; 4])).collect::<Vec<_>>();
    let lag = |lag_windows: usize| {
        let pairs = if lag_windows == 8 {
            vec![
                HaarDetailDonorPair::new(0, 8).unwrap(),
                HaarDetailDonorPair::new(2, 10).unwrap(),
                HaarDetailDonorPair::new(4, 12).unwrap(),
            ]
        } else {
            (0..12)
                .map(|index| HaarDetailDonorPair::new(index, index + 1).unwrap())
                .collect::<Vec<_>>()
        };
        let residuals = vec![pcm(rate, vec![0.1; 4]); pairs.len()];
        DonorLagPreviewData {
            lag_windows,
            distance_frames: lag_windows * 10,
            pairs,
            donor_high_residuals: residuals.clone(),
            donor_high_mid_high_residuals: residuals,
        }
    };
    let dir = tempfile::tempdir().unwrap();
    let export = |name: &str, lags: &[DonorLagPreviewData]| {
        let out = dir.path().join(name);
        fs::create_dir(&out).unwrap();
        export_haar_detail_donor_previews(HaarDetailDonorPreviewSpec {
            out: Some(&out),
            source_count: 1,
            rate,
            coordinates: &coordinates,
            originals: &originals,
            carriers: &carriers,
            identity_residuals: &originals,
            lags,
        })
        .unwrap()
    };
    let ascending = export("ascending", &[lag(1), lag(8)]);
    let descending = export("descending", &[lag(8), lag(1)]);
    let targets = |reports: &[HaarDetailDonorPreviewReport], lag_windows| {
        reports
            .iter()
            .filter(|report| report.lag_windows == lag_windows)
            .map(|report| report.target_index)
            .collect::<Vec<_>>()
    };

    assert_eq!(targets(&ascending, 8), vec![0, 2, 4]);
    assert_eq!(targets(&ascending, 1), vec![6, 8, 10]);
    assert_eq!(targets(&ascending, 8), targets(&descending, 8));
    assert_eq!(targets(&ascending, 1), targets(&descending, 1));
}

#[test]
fn donor_preview_validation_precedes_directory_creation() {
    let rate = SampleRate::try_from(8_000).unwrap();
    let coordinates = [coordinate(0), coordinate(10)];
    let waveforms = vec![pcm(rate, vec![0.0; 4]); 2];
    let residual = vec![pcm(rate, vec![0.0; 4])];
    let lag = DonorLagPreviewData {
        lag_windows: 1,
        distance_frames: 10,
        pairs: vec![HaarDetailDonorPair::new(0, 2).unwrap()],
        donor_high_residuals: residual.clone(),
        donor_high_mid_high_residuals: residual,
    };
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("previews");
    fs::create_dir(&out).unwrap();

    let error = export_haar_detail_donor_previews(HaarDetailDonorPreviewSpec {
        out: Some(&out),
        source_count: 1,
        rate,
        coordinates: &coordinates,
        originals: &waveforms,
        carriers: &waveforms,
        identity_residuals: &waveforms,
        lags: &[lag],
    })
    .unwrap_err();

    assert!(error.to_string().contains("pair index is out of range"));
    assert!(!out.join("donors").exists());
}

fn coordinate(start_frame: usize) -> HaarDetailEvaluationCoordinate {
    coordinate_for(0, start_frame)
}

fn coordinate_for(source_index: usize, start_frame: usize) -> HaarDetailEvaluationCoordinate {
    HaarDetailEvaluationCoordinate {
        source_index,
        block_index: 0,
        start_frame,
        end_frame: start_frame + 4,
    }
}

fn pcm(rate: SampleRate, samples: Vec<f32>) -> Pcm {
    Pcm::new(rate, ChannelLayout::Mono, samples).unwrap()
}
