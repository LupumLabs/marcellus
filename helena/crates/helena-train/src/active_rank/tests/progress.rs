use super::*;

use crate::vae::WaveformBatch;
use std::sync::Mutex;

#[derive(Clone, Debug, PartialEq, Eq)]
enum ProgressEvent {
    EncodingStarted(usize),
    BatchEncoded(usize, usize),
    SpectrumStarted(usize, usize),
    Finished(usize, usize),
}

#[derive(Default)]
struct RecordingProgress {
    events: Mutex<Vec<ProgressEvent>>,
}

impl RecordingProgress {
    fn events(&self) -> Vec<ProgressEvent> {
        self.events.lock().unwrap().clone()
    }

    fn push(&self, event: ProgressEvent) {
        self.events.lock().unwrap().push(event);
    }
}

impl ActiveRankProgress for RecordingProgress {
    fn encoding_started(&self, total_batches: usize) {
        self.push(ProgressEvent::EncodingStarted(total_batches));
    }

    fn batch_encoded(&self, completed_batches: usize, total_batches: usize) {
        self.push(ProgressEvent::BatchEncoded(
            completed_batches,
            total_batches,
        ));
    }

    fn spectrum_started(&self, observation_count: usize, latent_dim: usize) {
        self.push(ProgressEvent::SpectrumStarted(
            observation_count,
            latent_dim,
        ));
    }

    fn finished(&self, active_rank: usize, latent_dim: usize) {
        self.push(ProgressEvent::Finished(active_rank, latent_dim));
    }
}

#[test]
fn progress_reports_encoding_and_spectrum_phases() {
    let device = helena_model::cpu_device();
    let vae = tiny_config().try_init(&device).unwrap();
    let data = vec![
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.17).sin()).collect()).unwrap(),
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.23).cos()).collect()).unwrap(),
    ];
    let progress = RecordingProgress::default();

    assert!(
        analyze_vae_active_rank_with_progress(
            &vae,
            &data,
            ActiveRankConfig::default(),
            &device.clone().autodiff(),
            &progress,
        )
        .is_err()
    );
    assert!(progress.events().is_empty());

    let report = analyze_vae_active_rank_with_progress(
        &vae,
        &data,
        ActiveRankConfig::default(),
        &device,
        &progress,
    )
    .unwrap();

    let events = progress.events();
    assert_eq!(events.first(), Some(&ProgressEvent::EncodingStarted(2)));
    assert!(events.contains(&ProgressEvent::BatchEncoded(1, 2)));
    assert!(events.contains(&ProgressEvent::BatchEncoded(2, 2)));
    assert!(events.contains(&ProgressEvent::SpectrumStarted(
        report.observation_count(),
        report.latent_dim()
    )));
    assert_eq!(
        events.last(),
        Some(&ProgressEvent::Finished(
            report.active_rank(),
            report.latent_dim()
        ))
    );
}
