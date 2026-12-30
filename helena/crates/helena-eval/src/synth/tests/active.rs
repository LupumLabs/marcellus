use super::*;

#[test]
fn summarizes_rank_and_kl_mass() {
    let report = ActiveLatentDiagnostic::from_parts(128, 4, 2, vec![4.0, 1.0, 0.0, 5.0]).unwrap();
    assert_eq!(report.observation_count(), 128);
    assert_eq!(report.latent_dim(), 4);
    assert_eq!(report.active_rank(), 2);
    assert_relative_eq!(report.active_rank_fraction(), 0.5);
    assert_eq!(report.kl_rank_order(), &[3, 0, 1, 2]);
    assert_relative_eq!(report.total_mean_kl(), 10.0);
    assert_relative_eq!(report.top_active_kl_fraction().unwrap(), 0.9);
}

#[test]
fn zero_kl_mass_has_no_fraction() {
    let report = ActiveLatentDiagnostic::from_parts(3, 2, 1, vec![0.0, 0.0]).unwrap();
    assert_eq!(report.top_active_kl_fraction(), None);
}

#[test]
fn rejects_invalid_active_latent_inputs() {
    assert!(matches!(
        ActiveLatentDiagnostic::from_parts(1, 2, 1, vec![0.0, 0.0]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        ActiveLatentDiagnostic::from_parts(2, 0, 0, Vec::new()),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        ActiveLatentDiagnostic::from_parts(2, 2, 3, vec![0.0, 0.0]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        ActiveLatentDiagnostic::from_parts(2, 2, 1, vec![0.0, -1.0]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        ActiveLatentDiagnostic::from_parts(2, 2, 1, vec![0.0, f64::NAN]),
        Err(Error::Validation(_))
    ));
}
