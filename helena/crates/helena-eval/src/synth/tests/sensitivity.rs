use super::*;

#[test]
fn identity_descriptor_directions_have_unit_sensitivity() {
    let epsilon = 0.5;
    let base = [0.0, 0.0, 1.0, 1.0];
    let perturbed = [
        epsilon,
        0.0,
        0.0,
        epsilon,
        1.0 + epsilon,
        1.0,
        1.0,
        1.0 + epsilon,
    ];
    let report =
        LocalSensitivity::measure_forward_differences(&base, &perturbed, 2, 2, 2, epsilon).unwrap();
    assert_eq!(report.point_count(), 2);
    assert_eq!(report.control_dim(), 2);
    assert_eq!(report.descriptor_dim(), 2);
    assert_relative_eq!(report.epsilon(), epsilon);
    assert_relative_eq!(report.mean_direction_norm(), 1.0);
    assert_eq!(report.mean_direction_norm_by_axis().len(), 2);
    assert_relative_eq!(report.mean_direction_norm_by_axis()[0], 1.0);
    assert_relative_eq!(report.mean_direction_norm_by_axis()[1], 1.0);
    assert_relative_eq!(report.min_direction_norm(), 1.0);
    assert_relative_eq!(report.max_direction_norm(), 1.0);
    assert_relative_eq!(report.direction_norm_cv(), 0.0);
    assert_relative_eq!(report.mean_point_frobenius_norm(), 2.0_f64.sqrt());
    assert_relative_eq!(report.max_point_frobenius_norm(), 2.0_f64.sqrt());
    assert_relative_eq!(report.mean_axis_dominance(), 1.0);
}

#[test]
fn dominant_axis_raises_axis_dominance() {
    let base = [0.0, 0.0];
    let perturbed = [2.0, 0.0, 0.0, 0.5];
    let report =
        LocalSensitivity::measure_forward_differences(&base, &perturbed, 1, 2, 2, 1.0).unwrap();
    assert_eq!(report.mean_direction_norm_by_axis(), &[2.0, 0.5]);
    assert_relative_eq!(report.min_direction_norm(), 0.5);
    assert_relative_eq!(report.max_direction_norm(), 2.0);
    assert!(report.direction_norm_cv() > 0.0);
    assert!(report.mean_axis_dominance() > 1.0);
}

#[test]
fn rejects_invalid_sensitivity_inputs() {
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[], &[], 0, 1, 1, 1.0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[0.0], &[1.0], 1, 0, 1, 1.0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[0.0], &[1.0], 1, 1, 0, 1.0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[0.0], &[1.0], 1, 1, 1, 0.0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[0.0, 1.0], &[1.0], 1, 1, 1, 1.0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(&[0.0], &[f64::NAN], 1, 1, 1, 1.0),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_unrepresentable_sensitivity_norm() {
    assert!(matches!(
        LocalSensitivity::measure_forward_differences(
            &[f64::MAX, f64::MAX],
            &[-f64::MAX, -f64::MAX],
            1,
            1,
            2,
            1.0,
        ),
        Err(Error::Validation(_))
    ));
}
