//! Uniform averaging on a square with quarter-period sides, centered at the origin.

use super::footprint_descriptor::{
    PI_DENOMINATOR, PI_LOWER_NUMERATOR, PI_UPPER_NUMERATOR, axis_weight,
};
use crate::moving_graph_kinematics::spectrum::{ExactMean, Wave};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

#[derive(Default)]
pub(super) struct Footprint([ExactMean; 3]);

impl Footprint {
    pub(super) fn add(&mut self, wave: Wave, at_origin: &ExactMean) {
        // A centered uniform average multiplies each cosine by
        // sinc(nx*pi/4) * sinc(ny*pi/4). Every sine phase integrates to zero.
        let [(x_power, a, b, x_divisor), (y_power, c, d, y_divisor)] = wave.map(axis_weight);
        let [u, v] = at_origin.parts();
        let rational = a * c + 2 * b * d;
        let radical = a * d + b * c;
        let [rational, radical] = [rational, radical].map(BigInt::from);
        let divisor = BigInt::from(x_divisor) * BigInt::from(y_divisor);
        let numerator = ExactMean::from_parts([
            u * &rational + v * &radical * BigInt::from(2),
            u * radical + v * rational,
        ]);
        self.0[(x_power + y_power) as usize].add_scaled(&numerator, &Q::new(1.into(), divisor));
    }

    pub(super) fn outward_words(&self) -> [BigInt; 2] {
        // Accumulate all wave numerators before enclosing the three powers
        // of 1/pi. The decimal pi bracket is shared with the observer law.
        let reciprocal_pi = [PI_UPPER_NUMERATOR, PI_LOWER_NUMERATOR]
            .map(|numerator| Q::new(PI_DENOMINATOR.into(), numerator.into()));
        let mut bounds = [ExactMean::default(), ExactMean::default()];
        for (power, numerator) in self.0.iter().enumerate() {
            let mut factors = reciprocal_pi
                .each_ref()
                .map(|pi_inv| pi_inv.pow(power as i32));
            if numerator.sign() == Sign::Minus {
                factors.swap(0, 1);
            }
            for (bound, factor) in bounds.iter_mut().zip(&factors) {
                bound.add_scaled(numerator, factor);
            }
        }
        let [lo, hi] = bounds;
        let [lower, _] = lo.outward_words();
        let [_, upper] = hi.outward_words();
        [lower, upper]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn centered_footprint_kills_multiples_of_four_and_handles_signed_weights() {
        let origin = ExactMean::from_parts([Q::ONE, Q::ONE]);
        for wave in [[1, 4], [0, 4], [2, 4], [-4, -2]] {
            let mut footprint = Footprint::default();
            footprint.add(wave, &origin);
            assert_eq!(footprint.outward_words(), [BigInt::ZERO, BigInt::ZERO]);
        }
        let mut positive = Footprint::default();
        positive.add([2, 0], &origin);
        let mut negative = Footprint::default();
        negative.add([-6, 0], &origin);
        assert!(positive.outward_words()[0] > BigInt::ZERO);
        assert!(negative.outward_words()[1] < BigInt::ZERO);
        let mut cancel = Footprint::default();
        cancel.add([2, 0], &origin);
        cancel.add([6, 0], &origin.scaled(&Q::from_integer(3.into())));
        assert_eq!(cancel.outward_words(), [BigInt::ZERO, BigInt::ZERO]);
    }
}
