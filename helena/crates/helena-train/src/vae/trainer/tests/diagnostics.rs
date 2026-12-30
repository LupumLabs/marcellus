use super::*;

use super::super::super::diagnostics::VaeDiagnosticProbe;
use std::num::NonZeroU64;

#[test]
fn step_metrics_report_hot_path_loss_and_input_stats() {
    let mut t = trainer(0.1, 1e-3);
    let batch =
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.3).sin() * 0.5).collect()).unwrap();

    let metrics = t.train_step(&batch).unwrap();
    let scalars = metrics.scalars();

    assert!(metrics.loss().is_finite());
    assert!(scalars[INPUT_RMS.as_str()] > 0.0);
    assert!(!scalars.contains_key(RECONSTRUCTION_LOSS.as_str()));
    assert!(!scalars.contains_key(KL_LOSS.as_str()));
    assert!(!scalars.contains_key(MU_MEAN.as_str()));
    assert!(!scalars.contains_key(GRADIENT_L2_NORM.as_str()));
}

#[test]
fn opt_in_step_diagnostics_report_components_posterior_and_gradient_norm() {
    let diagnostics = VaeStepDiagnostics::none()
        .with_objective_components(true)
        .with_posterior_stats(true)
        .with_gradient_l2_norm(true);
    let mut t =
        trainer_with_schedule_and_diagnostics(0.1, 1e-3, VaeBetaSchedule::Constant, diagnostics);
    let batch =
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.3).sin() * 0.5).collect()).unwrap();

    let metrics = t.train_step(&batch).unwrap();
    let scalars = metrics.scalars();

    assert!(scalars[RECONSTRUCTION_LOSS.as_str()].is_finite());
    assert!(scalars[SPECTRAL_RECONSTRUCTION_LOSS.as_str()].is_finite());
    assert_eq!(scalars[WAVEFORM_L1_LOSS.as_str()], 0.0);
    assert_eq!(scalars[COMPLEX_STFT_LOSS.as_str()], 0.0);
    assert!(scalars[KL_LOSS.as_str()].is_finite());
    assert_eq!(scalars[BETA.as_str()], 0.1);
    assert!(scalars[MU_MIN.as_str()] <= scalars[MU_MAX.as_str()]);
    assert!(scalars[LOGVAR_MIN.as_str()] <= scalars[LOGVAR_MAX.as_str()]);
    assert!(scalars[GRADIENT_L2_NORM.as_str()].is_finite());
    assert!(scalars[GRADIENT_L2_NORM.as_str()] > 0.0);
}

#[test]
fn step_diagnostics_cadence_samples_matching_steps_only() {
    let diagnostics = VaeStepDiagnostics::none()
        .with_objective_component_probe(VaeDiagnosticProbe::every(NonZeroU64::new(2).unwrap()));
    let mut t =
        trainer_with_schedule_and_diagnostics(0.1, 1e-3, VaeBetaSchedule::Constant, diagnostics);
    let batch =
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.3).sin() * 0.5).collect()).unwrap();

    let first = t.train_step(&batch).unwrap();
    assert!(!first.scalars().contains_key(RECONSTRUCTION_LOSS.as_str()));

    let second = t.train_step(&batch).unwrap();
    assert!(
        second
            .scalars()
            .get(RECONSTRUCTION_LOSS.as_str())
            .is_some_and(|loss| loss.is_finite())
    );
}

#[test]
fn diagnostic_probe_can_trigger_on_loss_spikes_without_cadence() {
    let probe = VaeDiagnosticProbe::disabled().with_loss_spikes(true);

    assert!(!probe.should_run(1, false));
    assert!(probe.should_run(1, true));
}
