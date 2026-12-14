use super::{
    ColumnSquares, GradedCell,
    IncidentOrbit::{Abrupt, Critical},
    LiftError, LiftGram, ZeroScale, certify, graded_quarter, quarter_turn,
};
use proptest::prelude::*;

const ZERO: LiftGram = LiftGram {
    scale: 1,
    visible: 0,
    companion: 0,
    cross_re: 0,
    cross_im: 0,
};

#[test]
fn zero_budget_and_singular_slack_are_admissible() {
    assert_eq!(certify(ZERO, 0).unwrap().squared(), (0, 1));
    let gram = LiftGram {
        visible: 5,
        companion: 5,
        cross_re: 3,
        cross_im: 4,
        scale: 25,
    };
    let bound = certify(gram, 10).unwrap();
    assert_eq!(bound.gram(), gram);
    assert_eq!(bound.squared(), (10, 25));
    assert_eq!(certify(gram, 9), Err(LiftError::Correlation));
}

#[test]
fn imaginary_alignment_doubles_the_worst_squared_error() {
    // Columns 1 and i act on (1, −i). Real probes see only the diagonal.
    let gram = LiftGram {
        visible: 1,
        companion: 1,
        cross_im: 1,
        ..ZERO
    };
    assert_eq!(certify(gram, 1), Err(LiftError::Correlation));
    assert_eq!(certify(gram, 2).unwrap().squared(), (2, 1));
}

#[test]
fn negative_slacks_must_not_cancel() {
    let gram = LiftGram {
        visible: u32::MAX,
        companion: u32::MAX,
        ..ZERO
    };
    assert_eq!(certify(gram, 0), Err(LiftError::Column));
    assert_eq!(
        certify(LiftGram { scale: 0, ..gram }, 0),
        Err(LiftError::ZeroScale)
    );
}

#[test]
fn mixed_square_needs_a_sixty_fifth_bit() {
    let gram = LiftGram {
        cross_re: u32::MAX,
        cross_im: u32::MAX,
        ..ZERO
    };
    assert_eq!(certify(gram, u32::MAX), Err(LiftError::Correlation));
}

proptest! {
    #[test]
    fn acceptance_matches_the_larger_eigenvalue(
        [scale, visible, companion, cross_re, cross_im, limit] in any::<[u32; 6]>()
    ) {
        let gram = LiftGram { scale, visible, companion, cross_re, cross_im };
        let [p, q, r, s, budget] = [visible, companion, cross_re, cross_im, limit].map(i128::from);
        let gap = 2 * budget - p - q;
        let discriminant = (p - q).pow(2) + 4 * (r.pow(2) + s.pow(2));
        let expected = scale != 0 && gap >= 0 && gap.pow(2) >= discriminant;
        let result = certify(gram, limit);
        prop_assert_eq!(result.is_ok(), expected);
        if let Ok(bound) = result {
            prop_assert_eq!(bound.gram(), gram);
            prop_assert_eq!(bound.squared(), (limit, scale));
        }
    }
}

#[test]
fn compact_cell_witnesses_decide_both_period_counts() {
    // Diagonals alone pay for this orbit. Also check the full complex budgets.
    for (cell, orbit, p, q, r, l, target, radius) in [
        (GradedCell::Sharp64, Abrupt, 2, 54, 1, 55, 12, 55_422_000),
        (
            GradedCell::Ramp64,
            Critical,
            2,
            166,
            10,
            167,
            54,
            38_933_584,
        ),
        (GradedCell::Sharp32, Abrupt, 5, 216, 4, 217, 22, 107_096_000),
        (
            GradedCell::Ramp32,
            Critical,
            6,
            646,
            34,
            648,
            48,
            74_648_000,
        ),
    ] {
        let gram = LiftGram {
            scale: 100_000,
            visible: p,
            companion: q,
            cross_re: r,
            cross_im: 0,
        };
        let cols = ColumnSquares::from(certify(gram, l).unwrap().gram());
        let result = quarter_turn(orbit, cols).unwrap();
        assert_eq!(graded_quarter(cell), result);
        assert_eq!(result.inputs(), (orbit, cols));
        assert_eq!(result.field_radius(), (radius, 1_000_000_000));
        let (lo, hi, den) = result.loss();
        let threshold = (den / 100) * target;
        match orbit {
            Abrupt => assert!(hi < threshold),
            Critical => assert!(lo > threshold),
        }
    }
}

#[test]
fn terminal_norm_is_clipped_before_squaring() {
    for orbit in [Abrupt, Critical] {
        let mut cols = ColumnSquares::from(ZERO);
        cols.scale = 0;
        assert_eq!(quarter_turn(orbit, cols), Err(ZeroScale));
        cols.scale = 1;
        cols.visible = u32::MAX;
        cols.companion = u32::MAX;
        let result = quarter_turn(orbit, cols).unwrap();
        let (lo, hi, den) = result.loss();
        assert_eq!((lo, hi), (0, den));
    }
    let zero = quarter_turn(Abrupt, ZERO.into()).unwrap();
    assert_eq!(zero.loss(), (0, 0, 1_000_000_000_000_000_000));
}

fn root_ceiling(p: u32, scale: u32) -> u64 {
    let target = u128::from(p) * 1_000_000_000_000;
    let square = target.div_ceil(u128::from(scale));
    let floor = square.isqrt();
    u64::try_from(floor + u128::from(floor * floor < square)).unwrap()
}

proptest! {
    #[test]
    fn enclosure_matches_integer_sqrt_and_reversed_endpoints(
        scale in 1..=u32::MAX, visible in any::<u32>(), companion in any::<u32>(), ramp in any::<bool>()
    ) {
        let orbit = if ramp { Critical } else { Abrupt };
        let cols = ColumnSquares { scale, visible, companion };
        let result = quarter_turn(orbit, cols).unwrap();
        let (lo, hi, weight) = if ramp { (626, 627, 368) } else { (1000, 1000, 1000) };
        let unit = 1_000_000_000_u64;
        let b = 2 * (1000 * root_ceiling(visible, scale) + weight * root_ceiling(companion, scale));
        let norm_min = (lo * 1_000_000_u64).saturating_sub(b);
        let norm_max = unit.min(hi * 1_000_000 + b);
        prop_assert_eq!(result.field_radius(), (b, unit));
        prop_assert_eq!(result.loss(), (
            unit.pow(2) - norm_max.pow(2), unit.pow(2) - norm_min.pow(2), unit.pow(2)
        ));
    }
}
