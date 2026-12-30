use max::FaceState;
use num_bigint::{BigInt, BigUint, Sign};

use crate::{
    EnergyCheck, Error, StepBudget,
    binary64::{ExactWordSum, nearest, units},
};

pub(super) struct CircuitWork {
    pub(super) ohmic: f64,
    pub(super) mechanical: f64,
    signed_balance_ceiling: f64,
}

impl CircuitWork {
    /// Sum each stored face-power channel in units of 2^-1074 W and multiply
    /// by the timestep word before rounding it to joules. Combine the two
    /// unrounded integrated channels for the electromagnetic gate.
    pub(super) fn measure<'a>(
        faces: impl IntoIterator<Item = &'a FaceState>,
        timestep: f64,
        budget: &StepBudget,
    ) -> Result<Self, Error> {
        let mut ohmic = ExactWordSum::new();
        let mut mechanical = ExactWordSum::new();
        for face in faces {
            budget.check_cancellation()?;
            ohmic.add(face.ohmic_heat());
            mechanical.add(face.mechanical_power());
        }
        let h = units(timestep);
        let ohmic = ohmic.into_bigint() * &h;
        let mechanical = mechanical.into_bigint() * h;
        let signed_balance_ceiling = signed_joule_ceiling(&ohmic + &mechanical);
        let one = BigUint::from(1_u8);
        Ok(Self {
            ohmic: nearest(ohmic, &one, -2148),
            mechanical: nearest(mechanical, &one, -2148),
            signed_balance_ceiling,
        })
    }

    /// The outward projection exceeds a finite binary64 limit precisely when
    /// the exact |h Σ(mechanical + Ohmic)| does.
    pub(super) fn check(&self, limit: f64) -> Result<(), Error> {
        let joules = self.signed_balance_ceiling;
        if joules.abs() > limit {
            return Err(Error::Energy {
                check: EnergyCheck::Electromagnetic,
                joules,
                limit,
            });
        }
        Ok(())
    }
}

/// The exact signed argument is in units of 2^-2148 J.
fn signed_joule_ceiling(joules: BigInt) -> f64 {
    let magnitude = joules.magnitude();
    // The quantization step is at least 2^1074 integer units (one binary64
    // subnormal). In the normal range retain the leading 53 magnitude bits.
    let shift = 1074.max(magnitude.bits().saturating_sub(53));
    let ceiling = if shift > 1074 + 2045 {
        f64::INFINITY
    } else {
        let leading = u64::try_from(magnitude >> shift).expect("at most 53 bits");
        let discarded = magnitude
            .trailing_zeros()
            .is_some_and(|zeros| zeros < shift);
        // The leading bit supplies the implicit one for normals. Any discarded
        // bit increments the magnitude, carrying into the exponent if needed.
        let bits = ((shift - 1074) << 52) + leading + u64::from(discarded);
        f64::from_bits(bits)
    };
    if joules.sign() == Sign::Minus {
        -ceiling
    } else {
        ceiling
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use max::{Axis, Circuit, CurrentState, Face, Inputs, Limits, Node};
    use proptest::prelude::*;

    fn check(currents: &CurrentState<'_>, timestep: f64, limit: f64) -> Result<(), Error> {
        CircuitWork::measure(currents.faces(), timestep, &StepBudget::new(0))?.check(limit)
    }

    fn signed_work_ceiling(powers: impl Iterator<Item = f64>, timestep: f64) -> f64 {
        signed_joule_ceiling(powers.map(units).sum::<BigInt>() * units(timestep))
    }

    #[test]
    fn equal_rounded_electrical_and_balance_totals_hide_physical_work() {
        let p = |exponent| 2.0_f64.powi(exponent);
        let faces = [p(40), 0.5, 1.0]
            .into_iter()
            .enumerate()
            .map(|(i, conductivity)| Face {
                tail: Node::Cell(i + 1),
                head: Node::Cell(0),
                axis: Axis::X,
                distance: 1.0,
                area: 1.0,
                conductivity,
            })
            .collect();
        let circuit = Circuit::new(
            vec![1.0; 4],
            0,
            faces,
            Limits {
                cells: 4,
                electrodes: 0,
                faces: 3,
            },
        )
        .unwrap();
        let currents = circuit
            .evaluate(Inputs {
                cell_potential: &[0.0, p(-80), p(-47), -p(-95)],
                electrode_potential: &[],
                velocity: &[[0.0, 1.0, 0.0], [0.0; 3], [0.0, 1.0, 0.0]],
                magnetic_induction: &[[0.0, 0.0, 1.0]; 3],
            })
            .unwrap();
        let defect = p(-95);
        let power = currents.power();
        assert_eq!(power.electrical_power(), p(-40));
        assert_eq!(power.balance_residual(), p(-40));
        // First and last faces have equal and opposite mechanical and Ohmic powers.
        // The middle face has zero velocity and 2^-95 W of Ohmic heat.
        for (face, (electric, mechanical, heat)) in currents.faces().iter().zip([
            (p(-40), -p(40), p(40)),
            (defect, 0.0, defect),
            (-defect, -1.0, 1.0),
        ]) {
            assert_eq!(
                (
                    face.electrical_power(),
                    face.mechanical_power(),
                    face.ohmic_heat()
                ),
                (electric, mechanical, heat)
            );
        }
        for limit in [0.0, defect.next_down()] {
            assert!(matches!(check(&currents, 1.0, limit), Err(Error::Energy {
                check: EnergyCheck::Electromagnetic, joules, limit: reported
            }) if joules == defect && reported == limit));
        }
        assert!(check(&currents, 1.0, defect).is_ok());
        assert!(check(&currents, 2.0, 2.0 * defect).is_ok());
    }

    #[test]
    fn signed_outward_work_includes_tiny_excesses_and_scales_before_rounding() {
        let q = f64::from_bits(1);
        for sign in [1.0, -1.0] {
            for (powers, timestep, ceiling) in [
                (vec![1.0, 2.0_f64.powi(-55)], 1.0, 1.0_f64.next_up()),
                (vec![q], 0.5, q),
                (
                    vec![f64::MIN_POSITIVE, -q],
                    1.0_f64.next_up(),
                    f64::MIN_POSITIVE,
                ),
                (vec![f64::MAX, 1.0, -f64::MAX], 0.5, 0.5),
                (vec![f64::MAX, f64::MAX], 0.5, f64::MAX),
                (vec![1.0, q], f64::MAX, f64::INFINITY),
                (vec![f64::MAX], 2.0, f64::INFINITY),
            ] {
                let actual = signed_work_ceiling(powers.into_iter().map(|p| sign * p), timestep);
                assert_eq!(actual.to_bits(), (sign * ceiling).to_bits());
            }
        }
        assert_eq!(
            signed_work_ceiling([f64::MAX, -f64::MAX].into_iter(), f64::MAX),
            0.0
        );
    }
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]
        #[test]
        fn magnitude_is_the_least_binary64_upper_bound(
            raw in prop::collection::vec((any::<bool>(), 0..f64::INFINITY.to_bits()), 0..24),
            time_bits in 1..f64::INFINITY.to_bits(),
        ) {
            let timestep = f64::from_bits(time_bits);
            let powers: Vec<_> = raw.into_iter().map(|(negative, bits)| {
                f64::from_bits(bits | (u64::from(negative) << 63))
            }).collect();
            // Scale each term independently, then bound the exact integer sum
            // between the reported magnitude and its immediate predecessor.
            let exact: BigInt = powers.iter().map(|&p| units(p) * units(timestep)).sum();
            let reported = signed_work_ceiling(powers.into_iter(), timestep);
            prop_assert_eq!(reported.is_sign_negative(), exact.sign() == Sign::Minus);
            let high = reported.abs();
            if high.is_finite() {
                prop_assert!(exact.magnitude() <= (units(high) << 1074_usize).magnitude());
            }
            if high > 0.0 {
                prop_assert!((units(high.next_down()) << 1074_usize).magnitude() < exact.magnitude());
            }
        }
    }
}
