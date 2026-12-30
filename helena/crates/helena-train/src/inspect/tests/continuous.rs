use super::*;

#[test]
fn latent_stats_known_values() {
    let s = LatentStats::of_values(&[1.0, 2.0, 3.0, 4.0]);
    assert_eq!(s.count, 4);
    assert_eq!(s.non_finite, 0);
    assert_eq!(s.finite(), 4);
    let m = moments(&s);
    assert_eq!(m.min, 1.0);
    assert_eq!(m.max, 4.0);
    assert!((m.mean - 2.5).abs() < 1e-12);
    assert!((m.std - 1.25f64.sqrt()).abs() < 1e-12);
    assert!((m.l2_norm - 30.0f64.sqrt()).abs() < 1e-12);
    assert!((m.mean_abs - 2.5).abs() < 1e-12);
}

#[test]
fn latent_stats_excludes_non_finite_from_moments() {
    let s = LatentStats::of_values(&[1.0, f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 3.0]);
    assert_eq!(s.count, 5);
    assert_eq!(s.non_finite, 3);
    assert_eq!(s.finite(), 2);
    let m = moments(&s);
    assert_eq!(m.min, 1.0);
    assert_eq!(m.max, 3.0);
    assert!((m.mean - 2.0).abs() < 1e-12);
}

#[test]
fn latent_stats_all_non_finite_has_no_moments() {
    let s = LatentStats::of_values(&[f32::NAN, f32::INFINITY]);
    assert_eq!(s.count, 2);
    assert_eq!(s.non_finite, 2);
    assert_eq!(s.finite(), 0);
    assert!(s.moments.is_none());
}

#[test]
fn latent_stats_empty_has_no_moments() {
    let s = LatentStats::of_values(&[]);
    assert_eq!(s.count, 0);
    assert_eq!(s.non_finite, 0);
    assert!(s.moments.is_none());
}
