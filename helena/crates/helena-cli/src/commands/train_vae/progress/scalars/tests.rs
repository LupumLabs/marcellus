use std::collections::BTreeMap;

use helena_train::TermName;
use helena_train::vae::metrics::{
    BETA, GRADIENT_L2_NORM, INPUT_MAX, INPUT_MIN, INPUT_RMS, KL_LOSS, LOGVAR_MAX, LOGVAR_MEAN,
    LOGVAR_MIN, MU_MAX, MU_MEAN, MU_MIN, RECONSTRUCTION_LOSS,
};

use super::{InputScalars, VaeStepScalars};

fn scalars(entries: impl IntoIterator<Item = (TermName, f64)>) -> BTreeMap<String, f64> {
    entries
        .into_iter()
        .map(|(name, value)| (name.as_str().to_string(), value))
        .collect()
}

#[test]
fn missing_scalars_default_to_empty_progress_fields() {
    let snapshot = VaeStepScalars::from_map(&BTreeMap::new());

    assert_eq!(
        snapshot.input(),
        InputScalars {
            min: 0.0,
            max: 0.0,
            rms: 0.0
        }
    );
    assert_eq!(snapshot.components_suffix().to_string(), "");
    assert_eq!(snapshot.posterior_suffix().to_string(), "");
    assert_eq!(snapshot.gradient_suffix().to_string(), "");
}

#[test]
fn input_scalars_are_parsed_independently() {
    let snapshot = VaeStepScalars::from_map(&scalars([
        (INPUT_MIN, -0.5),
        (INPUT_MAX, 0.75),
        (INPUT_RMS, 0.25),
    ]));

    assert_eq!(
        snapshot.input(),
        InputScalars {
            min: -0.5,
            max: 0.75,
            rms: 0.25,
        }
    );
}

#[test]
fn component_suffix_preserves_defaulted_metric_format() {
    let snapshot = VaeStepScalars::from_map(&scalars([
        (RECONSTRUCTION_LOSS, 1.0),
        (KL_LOSS, 2.0),
        (BETA, 0.5),
    ]));

    assert_eq!(
        snapshot.components_suffix().to_string(),
        " (recon 1.000000, spectral 0.000000, waveform_l1 0.000000, complex_stft 0.000000, \
         fine_detail_l1 0.000000, skip_correction_l1 0.000000, \
         centered_skip_correction_l1 0.000000, kl 2.000000, beta 0.500000, spread 0.000000, \
         smooth 0.000000)"
    );
}

#[test]
fn posterior_suffix_uses_mean_scalars_as_presence_marker() {
    let hidden = VaeStepScalars::from_map(&scalars([(MU_MIN, -1.0)]));
    assert_eq!(hidden.posterior_suffix().to_string(), "");

    let visible = VaeStepScalars::from_map(&scalars([
        (MU_MIN, -1.0),
        (MU_MAX, 1.0),
        (MU_MEAN, 0.25),
        (LOGVAR_MIN, -2.0),
        (LOGVAR_MAX, 0.5),
        (LOGVAR_MEAN, -0.75),
    ]));
    assert_eq!(
        visible.posterior_suffix().to_string(),
        ", mu [-1.000000, 1.000000] mean 0.250000, logvar [-2.000000, 0.500000] mean -0.750000"
    );
}

#[test]
fn gradient_suffix_is_optional() {
    let snapshot = VaeStepScalars::from_map(&scalars([(GRADIENT_L2_NORM, 3.5)]));

    assert_eq!(snapshot.gradient_suffix().to_string(), ", grad_l2 3.500000");
}
