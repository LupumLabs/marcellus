use super::*;

#[test]
fn uniform_sweep_has_zero_step_variation() {
    let descriptors = [0.0, 1.0, 2.0, 3.0];
    let report = SweepContinuity::measure(&descriptors, 4, 1).unwrap();
    assert_eq!(report.frames(), 4);
    assert_eq!(report.descriptor_dim(), 1);
    assert_relative_eq!(report.mean_step_distance(), 1.0);
    assert_relative_eq!(report.step_distance_stddev(), 0.0);
    assert_relative_eq!(report.step_distance_cv(), 0.0);
    assert_relative_eq!(report.max_step_distance(), 1.0);
}

#[test]
fn jumpy_sweep_reports_high_variation() {
    let descriptors = [0.0, 0.1, 0.2, 3.2];
    let report = SweepContinuity::measure(&descriptors, 4, 1).unwrap();
    assert!(report.max_step_distance() > report.mean_step_distance());
    assert!(report.step_distance_cv() > 1.0);
}

#[test]
fn static_sweep_is_valid_and_zero() {
    let descriptors = [2.0, 2.0, 2.0];
    let report = SweepContinuity::measure(&descriptors, 3, 1).unwrap();
    assert_eq!(report.mean_step_distance(), 0.0);
    assert_eq!(report.step_distance_cv(), 0.0);
}

#[test]
fn rejects_invalid_sweep_inputs() {
    assert!(matches!(
        SweepContinuity::measure(&[0.0], 1, 1),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        SweepContinuity::measure(&[], 2, 0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        SweepContinuity::measure(&[0.0, 1.0, 2.0], 2, 2),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        SweepContinuity::measure(&[0.0, f64::INFINITY], 2, 1),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_unrepresentable_sweep_distance() {
    assert!(matches!(
        SweepContinuity::measure(&[f64::MAX, -f64::MAX], 2, 1),
        Err(Error::Validation(_))
    ));
}
