//! `navier-core` rounds the cell area and the inverse spacing with one plain
//! operation. Both must keep the words and refusals of the [`Scaled`] chain.

use proptest::prelude::*;

use super::{Axis, Boundary, Grid2, GridError, GridLimits, Projection2, ProjectionError};
use crate::scaled::Scaled;

const LIMITS: GridLimits = GridLimits { cells: 2, faces: 1 };

fn grid(shape: [usize; 2], lengths: [f64; 2]) -> Result<Grid2, GridError> {
    Grid2::new(shape, lengths, [Boundary::Insulated; 2], LIMITS)
}

/// The area word of one `x` by `y` cell, or `None` if it is refused.
fn area(x: f64, y: f64) -> Option<u64> {
    let actual = match grid([1, 1], [x, y]) {
        Ok(grid) => Some(grid.cell_area().to_bits()),
        Err(GridError::Area) => None,
        Err(error) => panic!("spacings {x:e}, {y:e}: {error}"),
    };
    let scaled = Scaled::new(x).mul(Scaled::new(y)).round();
    assert_eq!(actual, scaled.ok().map(f64::to_bits), "{x:e} * {y:e}");
    actual
}

/// The inverse of `spacing`, or `None` if it is refused.
fn inverse(spacing: f64) -> Option<u64> {
    let grid = grid([2, 1], [2.0 * spacing, 1.0]).expect("representable cell");
    assert_eq!(grid.spacing()[0].to_bits(), spacing.to_bits());
    let actual = match Projection2::new(grid) {
        Ok(operator) => Some(operator.inverse_spacing(Axis::X).unwrap().to_bits()),
        Err(ProjectionError::Geometry { axis: Axis::X }) => None,
        Err(error) => panic!("spacing {spacing:e}: {error}"),
    };
    let scaled = Scaled::ONE.div(Scaled::new(spacing)).round();
    assert_eq!(actual, scaled.ok().map(f64::to_bits), "1 / {spacing:e}");
    actual
}

/// 2^n, down to the least subnormal.
fn power(n: i32) -> f64 {
    if n >= -1022 {
        f64::from_bits(((n + 1023) as u64) << 52)
    } else {
        f64::from_bits(1 << (n + 1074))
    }
}

/// Fraction fields, half of them short enough to give exact ties.
fn fraction() -> impl Strategy<Value = u64> {
    let full = 0..1_u64 << 52;
    prop_oneof![full, (0..1_u64 << 20).prop_map(|high| high << 32)]
}

/// The positive word with this biased exponent; a zero becomes the least subnormal.
fn word(field: i32, fraction: u64) -> f64 {
    f64::from_bits((((field as u64) << 52) | fraction).max(1))
}

/// Pairs over the whole range, and pairs whose product exponent is near the
/// subnormal range or near overflow.
fn pairs() -> impl Strategy<Value = (f64, f64)> {
    let near = |low: i32, high: i32| {
        (0..2047_i32, low..high).prop_map(|(x, sum)| (x, (sum + 2046 - x).clamp(0, 2046)))
    };
    let fields = prop_oneof![
        1 => (0..2047_i32, 0..2047_i32),
        2 => near(-1078, -1018),
        1 => near(1020, 1026),
    ];
    (fields, fraction(), fraction()).prop_map(|((x, y), f, g)| (word(x, f), word(y, g)))
}

/// Spacings over the whole range, and spacings whose inverse is near the
/// subnormal range or near overflow. Twice a spacing must be finite.
fn spacings() -> impl Strategy<Value = f64> {
    let fields = prop_oneof![0..2046_i32, 2040..2046_i32, 0..3_i32];
    (fields, fraction()).prop_map(|(field, fraction)| word(field, fraction))
}

#[test]
fn single_roundings_match_the_scaled_chain_at_the_range_edges() {
    let above_one = 1.0_f64.next_up();
    let least = Some(1);
    for (x, y, expected) in [
        // 2^-1074, then ties at one half and three halves of it.
        (power(-537), power(-537), least),
        (power(-537), power(-538), None),
        (power(-537) * above_one, power(-538), least),
        (power(-537) * 1.5, power(-537), Some(2)),
        (power(-537), power(-539), None),
        // Rounding up into the normal range.
        (f64::MIN_POSITIVE, 1.0_f64.next_down(), Some(1 << 52)),
        (f64::MAX, 1.0, Some(f64::MAX.to_bits())),
        (f64::MAX, above_one, None),
        (power(512), power(512), None),
        (power(512), power(511), Some(power(1023).to_bits())),
    ] {
        assert_eq!(area(x, y), expected, "{x:e} * {y:e}");
        assert_eq!(area(y, x), expected, "{y:e} * {x:e}");
    }
    for (spacing, expected) in [
        (power(-1074), None),
        (power(-1024), None),
        (power(-1024).next_up(), Some(f64::MAX.to_bits() - 7)),
        (power(-1023), Some(power(1023).to_bits())),
        (power(1022), Some(f64::MIN_POSITIVE.to_bits())),
        (power(1023).next_down(), Some(power(-1023).to_bits())),
    ] {
        assert_eq!(inverse(spacing), expected, "1 / {spacing:e}");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(20_000))]

    #[test]
    fn cell_area_matches_the_scaled_product((x, y) in pairs()) {
        area(x, y);
    }

    #[test]
    fn inverse_spacing_matches_the_scaled_quotient(spacing in spacings()) {
        inverse(spacing);
    }
}
