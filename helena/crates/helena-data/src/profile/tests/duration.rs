use super::*;

#[test]
fn duration_summary_over_declared_only() {
    let m = manifest(
        "tabular",
        false,
        vec![
            raw_item("a", Some(2.0), false),
            raw_item("b", None, false),
            raw_item("c", Some(4.0), false),
        ],
    );
    let p = duration_profile(&m);
    assert_eq!(p.declared, 2);
    assert_eq!(p.missing, 1);
    let s = p.summary.unwrap();
    assert_eq!(s.count, 2);
    assert_eq!(s.min, 2.0);
    assert_eq!(s.max, 4.0);
    assert!((s.mean - 3.0).abs() < 1e-12);
}

#[test]
fn duration_all_missing_has_no_summary() {
    let m = manifest("tabular", false, vec![raw_item("a", None, false)]);
    let p = duration_profile(&m);
    assert_eq!(p.declared, 0);
    assert_eq!(p.missing, 1);
    assert!(p.summary.is_none());
}
