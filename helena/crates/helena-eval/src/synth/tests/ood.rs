use super::*;

#[test]
fn compares_probe_kl_against_reference() {
    let report = OodKlProbe::compare(&[1.0, 1.0], &[2.0, 4.0]).unwrap();
    assert_eq!(report.in_domain_count(), 2);
    assert_eq!(report.probe_count(), 2);
    assert_relative_eq!(report.in_domain_mean_kl(), 1.0);
    assert_relative_eq!(report.probe_mean_kl(), 3.0);
    assert_relative_eq!(report.mean_delta_kl(), 2.0);
    assert_relative_eq!(report.mean_ratio_to_in_domain().unwrap(), 3.0);
}

#[test]
fn zero_reference_mean_has_no_ratio() {
    let report = OodKlProbe::compare(&[0.0, 0.0], &[1.0]).unwrap();
    assert_eq!(report.mean_ratio_to_in_domain(), None);
    assert_relative_eq!(report.mean_delta_kl(), 1.0);
}

#[test]
fn rejects_invalid_kl_samples() {
    assert!(matches!(
        OodKlProbe::compare(&[], &[1.0]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        OodKlProbe::compare(&[1.0], &[]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        OodKlProbe::compare(&[-1.0], &[1.0]),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        OodKlProbe::compare(&[1.0], &[f64::NAN]),
        Err(Error::Validation(_))
    ));
}
