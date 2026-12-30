use super::*;

#[test]
fn waveform_overfit_rejects_evaluation_context_frame_mismatch() {
    let target = WaveformBatch::mono(vec![0.0, 0.1]).unwrap();
    let evaluation = WaveformBatch::mono(vec![0.2, 0.3]).unwrap();
    let evaluation_context = WaveformMlpFrameContext::global(1).unwrap();
    let evaluations = [WaveformMlpEvaluationSpec {
        target: &evaluation,
        frame_context: Some(&evaluation_context),
    }];

    let err = match train_waveform_mlp_overfit(WaveformMlpOverfitSpec {
        target: &target,
        sample_rate: SampleRate::try_from(8).unwrap(),
        trainer: WaveformMlpTrainerConfig::new(1, 8, 1, 4).with_learning_rate(1e-3),
        sampling: WaveformMlpSampling::full(),
        frame_context: None,
        evaluations: &evaluations,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 0,
        backend: WaveformTrainingBackend::Cpu,
        run_id: "waveform-eval".into(),
    }) {
        Ok(_) => panic!("mismatched evaluation frame context should be rejected"),
        Err(err) => err,
    };

    assert!(
        err.to_string()
            .contains("frame context has 1 frame(s), but the render target has 2"),
        "got {err:?}"
    );
}
