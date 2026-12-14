use super::{MAX_TERMS, ReplayGroup, ReplayTerm, replay};

const fn term(key: usize, coefficient: i128) -> ReplayTerm {
    ReplayTerm { key, coefficient }
}

const fn group(terms: usize, lower: i128, upper: i128) -> ReplayGroup {
    ReplayGroup {
        terms,
        lower,
        upper,
    }
}

#[test]
fn combines_signed_coefficients_before_interval_evaluation() {
    let terms = [
        term(0, i128::MAX),
        term(0, -i128::MAX),
        term(1, -2),
        term(2, 3),
    ];
    let groups = [group(2, -10, 10), group(1, 4, 6), group(1, -2, 5)];
    assert_eq!(replay(&terms, &groups), Some((-18, 7)));
    assert_eq!(replay(&[], &[]), Some((0, 0)));
}

#[test]
fn rejects_missing_repeated_or_unordered_key_runs() {
    let terms = [term(0, 5), term(0, -2), term(1, -1)];
    assert_eq!(replay(&terms, &[group(2, -1, 1)]), None);
    assert_eq!(replay(&terms, &[group(1, -1, 1), group(2, -1, 1)]), None);
    assert_eq!(replay(&terms, &[group(3, -1, 1)]), None);
    assert_eq!(replay(&terms, &[group(2, -1, 1), group(2, -1, 1)]), None);
    assert_eq!(replay(&terms, &[group(0, -1, 1), group(3, -1, 1)]), None);
    assert_eq!(
        replay(
            &[term(1, -1), term(0, 3)],
            &[group(1, 0, 0), group(1, 0, 0)]
        ),
        None
    );
    assert_eq!(
        replay(
            &[term(0, 3), term(2, -1)],
            &[group(1, 0, 0), group(1, 0, 0)]
        ),
        None
    );
}

#[test]
fn refuses_malformed_endpoints_and_arithmetic_overflow() {
    assert_eq!(replay(&[term(0, 1)], &[group(1, 2, 1)]), None);
    assert_eq!(
        replay(&[term(0, i128::MAX), term(0, 1)], &[group(2, 1, 1)]),
        None
    );
    assert_eq!(replay(&[term(0, i128::MIN)], &[group(1, -1, 0)]), None);
    assert_eq!(
        replay(
            &[term(0, i128::MAX), term(1, 1)],
            &[group(1, 1, 1), group(1, 1, 1)]
        ),
        None
    );
    assert_eq!(
        replay(
            &[term(0, 1), term(1, 1)],
            &[group(1, 1, 1), group(usize::MAX, 0, 0)]
        ),
        None
    );
}

#[test]
fn enforces_work_bound() {
    let terms = (0..=MAX_TERMS).map(|_| term(0, 1)).collect::<Vec<_>>();
    assert_eq!(
        replay(&terms[..MAX_TERMS], &[group(MAX_TERMS, 1, 1)]),
        Some((MAX_TERMS as i128, MAX_TERMS as i128))
    );
    assert_eq!(replay(&terms, &[group(terms.len(), 1, 1)]), None);
}
