//! Check a finite radius for the signed X-normal sample discrepancy.
use super::{
    Axis3, Integer, Interval, PatchTraction3, PatchTraction3Error, Stokes3Budget, arithmetic,
    normal_sample,
};
use crate::binary64::Nonnegative;
use crate::cartesian::Stokes3Error;
use crate::reference::{Register, triple};
use core::cmp::Ordering;

const WIDE_LIMBS: usize = 168;
// The weighted sum is on the 2^-3366 lattice before the two length factors.
const CAP_SHIFT: usize = 3366 + 1074;

#[derive(Debug, PartialEq, thiserror::Error)]
pub(in crate::cartesian::stokes3) enum Error {
    #[error("normal sample assessment requires an X-normal patch")]
    Axis,
    #[error("normal sample radius must be finite and nonnegative")]
    Limit,
    #[error("normal sample assessment requires complete retained patch fields")]
    Observation,
    #[error(transparent)]
    Row(#[from] triple::Error),
    #[error(transparent)]
    Arithmetic(#[from] PatchTraction3Error),
    #[error(transparent)]
    Work(#[from] Stokes3Error),
}

fn positive_length(value: f64) -> Result<Nonnegative, Error> {
    let length = Nonnegative::from_bits(value.to_bits()).map_err(|_| Error::Observation)?;
    if length.parts().0 == 0 {
        return Err(Error::Observation);
    }
    Ok(length)
}

fn widen<const N: usize, const W: usize>(value: &Register<N>) -> Result<Register<W>, Error> {
    if N > W {
        return Err(PatchTraction3Error::Capacity.into());
    }
    let mut limbs = [0; W];
    let mut index = 0;
    while index < N {
        limbs[index] = value.limbs()[index];
        index += 1;
    }
    Ok(Register::from_limbs(limbs))
}

fn push_cell(
    observation: &PatchTraction3<'_, '_>,
    sum: &Interval,
    cell: usize,
    budget: &mut Stokes3Budget,
) -> Result<Interval, Error> {
    // One bounded exact row and one bounded weighted reduction row.
    budget.charge(2)?;
    let Some((negative, numerator)) = normal_sample::evaluate(observation, cell)? else {
        return Err(Error::Observation);
    };
    let grid = &observation.frame.velocity.operator.grid;
    let [x, y, z] = grid.coordinates(cell).ok_or(Error::Observation)?;
    let [tx, ty, tz] = &observation.tables;
    let wx = tx.get(x).ok_or(Error::Observation)?[0];
    let wy = ty.get(y).ok_or(Error::Observation)?[0];
    let wz = tz.get(z).ok_or(Error::Observation)?[0];
    let row = Integer {
        negative,
        magnitude: widen::<99, { arithmetic::LIMBS }>(&numerator)?,
    };
    let term = Interval::exact(row).weight(wx)?.weight(wy)?.weight(wz)?;
    Ok(sum.add(&term)?)
}

/// Compare on the 2^-5514 lattice using the common positive tangent lengths.
fn capped_product(
    magnitude: &Register<{ arithmetic::LIMBS }>,
    y: Nonnegative,
    z: Nonnegative,
    cap: Nonnegative,
) -> Result<bool, Error> {
    let wide = widen::<{ arithmetic::LIMBS }, WIDE_LIMBS>(magnitude)?;
    let (y_word, y_shift) = y.parts();
    let (z_word, z_shift) = z.parts();
    let (wide_y, y_carry) = wide.mul_word(y_word);
    let (product, z_carry) = wide_y.mul_word(z_word);
    if y_carry != 0 || z_carry != 0 {
        return Err(PatchTraction3Error::Capacity.into());
    }
    let shift = y_shift + z_shift;
    if let Some(highest) = product.highest_bit() {
        let bit = highest.limb() * 64 + highest.bit() as usize;
        if bit + shift >= WIDE_LIMBS * 64 {
            return Err(PatchTraction3Error::Capacity.into());
        }
    }
    let (cap_word, cap_shift) = cap.parts();
    let bound = Register::from_limbs([cap_word]);
    let mut index = WIDE_LIMBS;
    while index != 0 {
        index -= 1;
        let left = product.shifted_limb(shift, index);
        let right = bound.shifted_limb(CAP_SHIFT + cap_shift, index);
        if left != right {
            return Ok(left < right);
        }
    }
    Ok(true)
}

/// A successful true result encloses the actual signed sample discrepancy.
/// Uses two work credits per cell and one for the final scalar comparison.
pub(in crate::cartesian::stokes3) fn within_absolute_limit(
    observation: &PatchTraction3<'_, '_>,
    limit: f64,
    budget: &mut Stokes3Budget,
) -> Result<bool, Error> {
    if observation.patch.axis() != Axis3::X {
        return Err(Error::Axis);
    }
    let cap = Nonnegative::from_bits(limit.to_bits()).map_err(|_| Error::Limit)?;
    let grid = &observation.frame.velocity.operator.grid;
    let cells = grid.cells();
    let [nx, ny, nz] = grid.shape();
    let [tx, ty, tz] = &observation.tables;
    if observation.samples.len() != cells || tx.len() != nx || ty.len() != ny || tz.len() != nz {
        return Err(Error::Observation);
    }
    let [_, y, z] = grid.lengths();
    let y = positive_length(y)?;
    let z = positive_length(z)?;

    let mut sum = Interval::zero();
    let mut cell = 0;
    let mut refused = None;
    while cell < cells {
        match push_cell(observation, &sum, cell, budget) {
            Ok(next) => {
                sum = next;
                cell += 1;
            }
            Err(error) => {
                refused = Some(error);
                cell = cells;
            }
        }
    }
    if let Some(error) = refused {
        return Err(error);
    }

    budget.charge(1)?;
    // Orientation multiplies both endpoints by a unit sign. The symmetric
    // cap is determined by the greater magnitude before applying that sign.
    let endpoint = if sum.lower.compare_abs(&sum.upper) == Ordering::Less {
        sum.upper
    } else {
        sum.lower
    };
    capped_product(&endpoint.magnitude, y, z, cap)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::{
        Grid3, GridLimits, PatchOrientation3, PatchTraction3Limits, PeriodicPatch3,
        PeriodicStokes3, RationalTurn3, Stokes3Cancellation, StokesState3, TurnSpan3,
    };

    const SHAPE: [usize; 3] = [4; 3];
    const CELLS: usize = 64;
    const CREDITS: u64 = 2 * CELLS as u64 + 1;

    fn operator() -> PeriodicStokes3 {
        let grid = Grid3::new(
            SHAPE,
            [4.0; 3],
            GridLimits {
                cells: CELLS,
                faces: 3 * CELLS,
            },
        )
        .unwrap();
        PeriodicStokes3::new(grid, 0.5).unwrap()
    }

    fn state(op: &PeriodicStokes3, cancel: bool) -> StokesState3<'_> {
        let mut velocity = vec![0.0; 3 * CELLS];
        for z in 0..4 {
            for y in 0..4 {
                velocity[4 * y + 16 * z] =
                    f64::from_bits(if y % 2 == 0 { 1 } else { (1_u64 << 63) | 1 });
            }
        }
        let mut pressure = vec![0.0; CELLS];
        pressure[4] = 1.0;
        if cancel {
            pressure[8] = 1.0;
        }
        op.state(velocity, pressure, 0.0).unwrap()
    }

    fn observe<'f, 'a>(
        state: &'f StokesState3<'a>,
        axis: Axis3,
        orientation: PatchOrientation3,
    ) -> PatchTraction3<'f, 'a> {
        let patch = PeriodicPatch3::new(
            axis,
            orientation,
            RationalTurn3::new(1, 8).unwrap(),
            [RationalTurn3::new(0, 1).unwrap(); 2],
            [TurnSpan3::full(); 2],
        );
        state
            .current()
            .stress_flux()
            .patch_traction(
                patch,
                PatchTraction3Limits {
                    workspace_bytes: 1_000_000,
                    mode_terms: 10_000,
                    phase_evaluations: 10_000,
                },
                &mut Stokes3Budget::new(1_000_000),
            )
            .unwrap()
    }

    #[test]
    fn signed_weighted_rows_cancel_before_the_absolute_limit() {
        let op = operator();
        let state = state(&op, true);
        let observation = observe(&state, Axis3::X, PatchOrientation3::Negative);
        let (first_negative, first) = normal_sample::evaluate(&observation, 4).unwrap().unwrap();
        let (second_negative, second) = normal_sample::evaluate(&observation, 8).unwrap().unwrap();
        assert!(!first_negative && second_negative && !first.is_zero());
        assert_eq!(first, second);
        let mut budget = Stokes3Budget::new(CREDITS);
        assert_eq!(
            within_absolute_limit(&observation, -0.0, &mut budget),
            Ok(true)
        );
        assert_eq!(budget.remaining(), 0);
    }

    #[test]
    fn subnormal_weighted_gap_refuses_zero_and_accepts_the_first_outward_word() {
        let op = operator();
        let state = state(&op, false);
        let observation = observe(&state, Axis3::X, PatchOrientation3::Positive);
        assert_eq!(
            within_absolute_limit(&observation, 0.0, &mut Stokes3Budget::new(CREDITS)),
            Ok(false)
        );
        assert_eq!(
            within_absolute_limit(
                &observation,
                f64::from_bits(1),
                &mut Stokes3Budget::new(CREDITS)
            ),
            Ok(true)
        );
    }

    #[test]
    fn shifted_comparison_resolves_equality_and_the_extreme_finite_length_words() {
        let word = |x: f64| Nonnegative::from_bits(x.to_bits()).unwrap();
        let mut limbs = [0; arithmetic::LIMBS];
        limbs[3366 / 64] = 1 << (3366 % 64);
        let one = Register::from_limbs(limbs);
        assert_eq!(
            capped_product(&one, word(2.0), word(0.25), word(0.5)),
            Ok(true)
        );
        let below = f64::from_bits(0.5_f64.to_bits() - 1);
        assert_eq!(
            capped_product(&one, word(2.0), word(0.25), word(below)),
            Ok(false)
        );
        assert_eq!(
            capped_product(&one, word(f64::MAX), word(f64::MAX), word(f64::MAX)),
            Ok(false)
        );
        assert_eq!(
            capped_product(
                &one,
                word(f64::from_bits(1)),
                word(f64::from_bits(1)),
                word(0.0)
            ),
            Ok(false)
        );
        let mut near_headroom = [0; arithmetic::LIMBS];
        near_headroom[6549 / 64] = 1 << (6549 % 64);
        assert_eq!(
            capped_product(
                &Register::from_limbs(near_headroom),
                word(f64::MAX),
                word(f64::MAX),
                word(f64::MAX),
            ),
            Ok(false)
        );
        assert_eq!(
            capped_product(
                &Register::from_limbs([u64::MAX; arithmetic::LIMBS]),
                word(f64::MAX),
                word(f64::MAX),
                word(f64::MAX),
            ),
            Err(Error::Arithmetic(PatchTraction3Error::Capacity))
        );
    }

    #[test]
    fn admission_and_work_leave_the_observation_available_for_retry() {
        let op = operator();
        let state = state(&op, true);
        let x = observe(&state, Axis3::X, PatchOrientation3::Positive);
        let y = observe(&state, Axis3::Y, PatchOrientation3::Positive);
        let mut untouched = Stokes3Budget::new(10);
        assert_eq!(
            within_absolute_limit(&y, 0.0, &mut untouched),
            Err(Error::Axis)
        );
        for limit in [f64::NAN, f64::INFINITY, -f64::from_bits(1)] {
            assert_eq!(
                within_absolute_limit(&x, limit, &mut untouched),
                Err(Error::Limit)
            );
        }
        assert_eq!(untouched.remaining(), 10);

        let mut short_cell = Stokes3Budget::new(3);
        assert_eq!(
            within_absolute_limit(&x, 0.0, &mut short_cell),
            Err(Error::Work(Stokes3Error::Work))
        );
        assert_eq!(short_cell.remaining(), 1);
        let mut short_finish = Stokes3Budget::new(CREDITS - 1);
        assert_eq!(
            within_absolute_limit(&x, 0.0, &mut short_finish),
            Err(Error::Work(Stokes3Error::Work))
        );
        assert_eq!(short_finish.remaining(), 0);
        let cancelled = Stokes3Cancellation::default();
        let mut work = Stokes3Budget::with_cancellation(CREDITS, cancelled.clone());
        cancelled.cancel();
        assert_eq!(
            within_absolute_limit(&x, 0.0, &mut work),
            Err(Error::Work(Stokes3Error::Cancelled))
        );
        assert_eq!(work.remaining(), CREDITS);
        assert_eq!(
            within_absolute_limit(&x, 0.0, &mut Stokes3Budget::new(CREDITS)),
            Ok(true)
        );
    }
}
