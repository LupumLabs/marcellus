use std::num::{NonZeroU32, NonZeroUsize};

use helena::SampleRate;
use helena_train::WaveformBatch;

use super::WaveformOverfitTargets;
use super::batches::pcm_from_batch;
use super::windows::SelectedWaveformWindows;
use crate::commands::waveform_overfit::normalization::WaveformTargetNormalization;

fn batch(channels: u16, samples: Vec<f32>) -> WaveformBatch {
    WaveformBatch::new(channels, samples).unwrap()
}

fn rate() -> SampleRate {
    SampleRate::new(NonZeroU32::new(16_000).unwrap())
}

#[test]
fn targets_expose_training_and_heldout_slices_from_one_owner() {
    let target_batch = batch(1, vec![0.0, 1.0]);
    let targets = WaveformOverfitTargets {
        windows: SelectedWaveformWindows::new(
            vec![
                batch(1, vec![0.0]),
                batch(1, vec![1.0]),
                batch(1, vec![2.0]),
            ],
            NonZeroUsize::new(2),
            NonZeroUsize::new(1),
        )
        .unwrap(),
        training_target: pcm_from_batch(&target_batch, rate()).unwrap(),
        target_batch,
        heldout_target_batch: Some(batch(1, vec![2.0])),
        target_normalization: WaveformTargetNormalization::new(None, &batch(1, vec![0.0])).unwrap(),
    };

    assert_eq!(targets.train_windows().len(), 2);
    assert_eq!(targets.heldout_windows().len(), 1);
    assert_eq!(targets.selected_windows().len(), 3);
    assert_eq!(targets.target_batch().frames(), 2);
    assert!(targets.heldout_target_batch().is_some());
    assert_eq!(targets.training_target().frames(), 2);
    assert!(targets.target_normalization_report().is_none());
}
