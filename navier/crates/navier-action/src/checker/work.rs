//! Shared work-metering, canonical-comparison, and input-preflight helpers
//! used by both dual-arc and primal-path certificate checkers.

use navier_core::{BudgetExceeded, WorkMeter};
use num_rational::BigRational;
use num_traits::Zero;

use crate::model::{Point2, RatTerm, SlabModel};
use crate::poly::{PolyInputError, PolyPair, RatPoly, eq_canonical_rational, rational_words};

use super::sign::MAX_INPUT_POLY_DEGREE;

pub(super) fn eval_pair_one_metered<E>(
    pair: &PolyPair,
    mut charge: impl FnMut(u64) -> Result<(), E>,
) -> Result<Point2, E> {
    let x = pair[0].eval_one_metered(&mut charge)?;
    let y = pair[1].eval_one_metered(&mut charge)?;
    Ok(Point2::new(x, y))
}

pub(super) fn eval_pair_zero(pair: &PolyPair) -> Point2 {
    Point2::new(pair[0].eval_zero(), pair[1].eval_zero())
}

pub(super) fn const_words(poly: &RatPoly) -> u64 {
    poly.const_coeff().map_or(2, rational_words)
}

pub(super) fn pair_const_words(pair: &PolyPair) -> u64 {
    const_words(&pair[0]).saturating_add(const_words(&pair[1]))
}

pub(super) fn eq_const_canonical(poly: &RatPoly, target: &BigRational) -> bool {
    match poly.const_coeff() {
        Some(c) => eq_canonical_rational(c, target),
        None => target.is_zero(),
    }
}

pub(super) fn poly_words(poly: &RatPoly) -> u64 {
    poly.coeffs()
        .iter()
        .fold(0u64, |acc, c| acc.saturating_add(rational_words(c)))
}

pub(super) fn term_words(term: &RatTerm) -> u64 {
    rational_words(&term.base)
        .saturating_add(rational_words(&term.slope.x))
        .saturating_add(rational_words(&term.slope.y))
        .saturating_add(rational_words(&term.s11))
        .saturating_add(rational_words(&term.s12))
        .saturating_add(rational_words(&term.s22))
}

pub(super) fn point_words(p: &Point2) -> u64 {
    rational_words(&p.x).saturating_add(rational_words(&p.y))
}

pub(super) fn reserve_model_baseline(
    model: &SlabModel,
    piece_count: usize,
    meter: &mut WorkMeter,
) -> Result<(), BudgetExceeded> {
    // O(1) length-based lower-bound charge BEFORE walking any model vector.
    let (min_words, mass_checks) = model.min_validation_work();
    let base_words = min_words
        .saturating_add((piece_count as u64).saturating_mul(4))
        .max(1);
    meter.charge_read_words(base_words)?;
    meter.charge_rounds(mass_checks.max(1))
}

pub(super) fn reserve_model_arithmetic(
    model: &SlabModel,
    meter: &mut WorkMeter,
) -> Result<(), BudgetExceeded> {
    // 1. Incrementally charge any multi-limb rationals above the 2-word baseline.
    model.meter_extra_words(|extra| meter.charge_read_words(extra))?;

    // 2. Charge quadratic time-comparison, PSD, and per-generator affine mass
    // normalization work BEFORE `SlabModel::validate` runs arithmetic.
    let time_cmp_w = rational_words(&model.contact).saturating_add(rational_words(&model.horizon));
    meter.charge_read_words(time_cmp_w.saturating_mul(time_cmp_w))?;
    for t in &model.terms {
        let psd_w = rational_words(&t.s11)
            .saturating_add(rational_words(&t.s12))
            .saturating_add(rational_words(&t.s22));
        meter.charge_read_words(psd_w.saturating_mul(psd_w))?;
        let t_mass_w = rational_words(&t.base).saturating_add(point_words(&t.slope));
        for w in model.first.iter().chain(model.second.iter()) {
            let op_w = t_mass_w.saturating_add(point_words(w));
            meter.charge_read_words(op_w.saturating_mul(op_w))?;
        }
    }
    Ok(())
}

pub(super) fn hull_construction_work(points: &[Point2]) -> u64 {
    let mut sum_w = 0u64;
    let mut max_w = 0u64;
    for p in points {
        let w = point_words(p);
        sum_w = sum_w.saturating_add(w);
        max_w = max_w.max(w);
    }
    let n = (points.len() as u64).max(1);
    let log_n = (64 - n.leading_zeros()) as u64;
    let max_w_sq = max_w.saturating_mul(max_w);
    let sort_cmp_work = n.saturating_mul(log_n).saturating_mul(max_w_sq);
    sum_w.saturating_mul(max_w).saturating_add(sort_cmp_work)
}

/// Checks input degree cap in O(1), charges baseline read words, and runs
/// metered canonical-rational input validation on `poly`.
pub(super) fn preflight_input_poly(
    poly: &RatPoly,
    meter: &mut WorkMeter,
) -> Result<(), Result<BudgetExceeded, PolyInputError>> {
    if !poly.is_zero() && poly.degree() > MAX_INPUT_POLY_DEGREE {
        return Err(Err(PolyInputError::DegreeCap {
            degree: poly.degree(),
            max_degree: MAX_INPUT_POLY_DEGREE,
        }));
    }
    let base_words = (poly.len() as u64).saturating_mul(2).max(1);
    meter.charge_read_words(base_words).map_err(Ok)?;
    poly.validate_input_metered(MAX_INPUT_POLY_DEGREE, |extra| {
        meter.charge_read_words(extra)
    })
}
