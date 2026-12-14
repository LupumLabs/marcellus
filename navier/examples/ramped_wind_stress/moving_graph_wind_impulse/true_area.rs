//! Enclose the change in the wake when only the source area factor is varied.

use super::trajectory::{SourceBounds, absolute};
use super::{ExactMean, FRACTIONAL_BITS, Galerkin, Velocity, rows, word_ratio};
use crate::moving_graph_kinematics::Clearance;
use navier::free_surface::response::{Operator, VerticalOrder};
use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational as Q;
use std::io;

#[cfg(test)]
#[path = "true_area_tests.rs"]
mod tests;

fn profile_cap(coefficients: &[Q], depth: &Q) -> Q {
    coefficients
        .iter()
        .rev()
        .fold(Q::ZERO, |value, coefficient| {
            value * depth + absolute(coefficient)
        })
}

fn row_caps(
    galerkin: &Galerkin,
    order: VerticalOrder,
    bounds: &SourceBounds,
    duration: &Q,
) -> Velocity {
    // Each normalized real phase has sup norm sqrt(2), once for the
    // Cartesian wind and once for the test field. The lid contribution cancels.
    let scale = duration * &bounds.area_remainder * BigInt::from(2);
    rows(order, |mode, transverse, row, phase| {
        let test = galerkin.test_profile(mode, transverse, row, phase);
        let product: Q = test
            .iter()
            .zip(&bounds.traction)
            .map(|(component, wind)| {
                let test: Q = component
                    .iter()
                    .map(|poly| profile_cap(poly, &bounds.depth))
                    .sum();
                wind * test
            })
            .sum();
        product * &scale
    })
}

fn ceil_root_q96(square: &Q) -> BigUint {
    assert!(square.numer().sign() != Sign::Minus);
    let numerator = square.numer().magnitude() << (2 * FRACTIONAL_BITS);
    let denominator = square.denom().magnitude();
    let floor = (&numerator / denominator).sqrt();
    if &floor * &floor * denominator == numerator {
        floor
    } else {
        floor + 1_u8
    }
}

#[derive(Debug)]
pub(super) struct AreaError {
    pub(super) clearance: Clearance,
    suffix_upper_q96: BigUint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OriginSign {
    Positive,
    Negative,
    Zero,
    Indeterminate,
    Unresolved,
}

impl OriginSign {
    pub(super) fn label(self) -> &'static str {
        match self {
            Self::Positive => "positive",
            Self::Negative => "negative",
            Self::Zero => "zero",
            Self::Indeterminate => "indeterminate",
            Self::Unresolved => "unresolved",
        }
    }
}

pub(super) struct OriginEnclosure {
    pub(super) area_error: BigInt,
    pub(super) words: [BigInt; 2],
    pub(super) sign: OriginSign,
}

impl AreaError {
    pub(super) fn measure(
        operator: &Operator,
        galerkin: &Galerkin,
        bounds: &SourceBounds,
        duration: &Q,
    ) -> io::Result<Self> {
        let order = operator.order();
        let [h, rho, _, g, gamma, _] = operator.parameters().bits().map(word_ratio);
        let caps = row_caps(galerkin, order, bounds, duration);
        let norm_square = galerkin.mass_box_norm_square(&caps, &(&rho * h))?;
        let gravity = rho * g;
        // The source error has only kinetic energy. Backward Euler and Radau
        // IIA contract the homogeneous mechanical energy norm on every suffix
        // cell. The origin evaluates each cosine at sqrt(2) and each sine at 0.
        let origin_dual_square: Q = galerkin
            .wave_numbers_squared()
            .into_iter()
            .map(|k_square| Q::from_integer(2.into()) / (&gravity + &gamma * k_square))
            .sum();
        Ok(Self {
            clearance: bounds.clearance,
            suffix_upper_q96: ceil_root_q96(&(norm_square * origin_dual_square)),
        })
    }

    pub(super) fn enclose(&self, cubic: &ExactMean, elapsed_cells: usize) -> OriginEnclosure {
        // Both kicks inherit the same height. Later errors use the common
        // energy bound, rounded up to an integer Q96 offset.
        let area_error = if elapsed_cells == 0 {
            BigInt::ZERO
        } else {
            BigInt::from(self.suffix_upper_q96.clone())
        };
        let [lower, upper] = cubic.outward_words();
        let words = [lower - &area_error, upper + &area_error];
        let sign = match (self.clearance, words.each_ref().map(BigInt::sign)) {
            (Clearance::Unresolved, _) => OriginSign::Unresolved,
            (_, [Sign::Plus, _]) => OriginSign::Positive,
            (_, [_, Sign::Minus]) => OriginSign::Negative,
            (_, [Sign::NoSign, Sign::NoSign]) => OriginSign::Zero,
            _ => OriginSign::Indeterminate,
        };
        OriginEnclosure {
            area_error,
            words,
            sign,
        }
    }
}
