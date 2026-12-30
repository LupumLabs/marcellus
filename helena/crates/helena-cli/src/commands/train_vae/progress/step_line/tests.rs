use std::time::Duration;

use helena_train::{TrainStepMetrics, TrainingBatchSource};

use super::{TrainVaeStepLine, TrainVaeStepSnapshot};

#[test]
fn renders_loss_spike_step_line_with_source_identity() {
    let metrics = TrainStepMetrics::new(0.25).expect("finite loss");
    let line = TrainVaeStepLine {
        step: TrainVaeStepSnapshot {
            completed_steps: 7,
            total_steps: 20,
            batches: 4,
            epoch: 2,
            epoch_step: 3,
            source: Some(TrainingBatchSource::waveform_window(12, 5, 1024)),
        },
        metrics: &metrics,
        anomaly: true,
        elapsed: Duration::from_millis(1234),
    };

    assert_eq!(
        line.to_string(),
        "train-vae: loss-spike step 7/20 (35%), epoch 2 window 3/4, source item 000012 window 0005 start_frame 1024, loss 0.250000, input min 0.000000 max 0.000000 rms 0.000000, elapsed 1.2s"
    );
}

#[test]
fn percent_complete_is_total_step_safe() {
    let step = TrainVaeStepSnapshot {
        completed_steps: 3,
        total_steps: 0,
        batches: 1,
        epoch: 1,
        epoch_step: 1,
        source: None,
    };

    assert_eq!(step.percent_complete(), 300.0);
}
