//! Exact accumulated quantities for a fixed-origin hybrid episode.
//!
//! These values describe error and elapsed time. They grant no installation
//! authority and have no public constructors for caller-supplied bounds.

use super::{NonZeroRegister, Register, duration::Duration, signed::SignedSum};
use crate::binary64::{Finite, InvalidWord, Nonnegative};
use std::cmp::Ordering;

mod delay;
pub mod release_time;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HistoryQuantity {
    FieldAmount,
    Position,
    ElapsedTime,
    Circumference,
    CarrierVelocity,
    PacketStock,
    SourcePosition,
    CandidatePosition,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum HistoryError {
    #[error("nonfinite {quantity:?} word")]
    Nonfinite { quantity: HistoryQuantity },
    #[error("negative {quantity:?} word")]
    Negative { quantity: HistoryQuantity },
    #[error("reference circumference must be positive")]
    ZeroCircumference,
    #[error("{quantity:?} lies outside the reference circle")]
    OutsideCircle { quantity: HistoryQuantity },
    #[error("reference history requires 3..=64 cells, received {actual}")]
    CellCount { actual: usize },
    #[error("fixed reference storage exhausted for {quantity:?}")]
    Capacity { quantity: HistoryQuantity },
}

/// A dissolved-field L1 error radius in moles, `numerator / 2^4297`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AmountRadius(Register<132>);

/// A circular position error radius in metres, `numerator / 2^2148`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PositionRadius(Register<66>);

/// The exact sum of retained duration words in seconds, `numerator / 2^1074`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedTime(Register<34>);

#[derive(Debug, Clone)]
pub(crate) struct CircleMotion {
    length: Register<33>,
    modulus: NonZeroRegister<66>,
    half_period: Register<66>,
    velocity: Finite,
}

fn nonnegative(bits: u64, quantity: HistoryQuantity) -> Result<Nonnegative, HistoryError> {
    match Nonnegative::from_bits(bits) {
        Ok(value) => Ok(value),
        Err(InvalidWord::Nonfinite) => Err(HistoryError::Nonfinite { quantity }),
        Err(InvalidWord::Negative) => Err(HistoryError::Negative { quantity }),
    }
}

fn place<const SOURCE: usize, const TARGET: usize>(
    source: &Register<SOURCE>,
    shift: usize,
    quantity: HistoryQuantity,
) -> Result<Register<TARGET>, HistoryError> {
    if let Some(top) = source.highest_bit() {
        let last = top.limb() * 64 + top.bit() as usize;
        let outside = match last.checked_add(shift) {
            Some(last) => last >= TARGET * 64,
            None => true,
        };
        if outside {
            return Err(HistoryError::Capacity { quantity });
        }
    }
    let mut limbs = [0; TARGET];
    let mut index = 0;
    while index < TARGET {
        limbs[index] = source.shifted_limb(shift, index);
        index += 1;
    }
    Ok(Register::from_limbs(limbs))
}

fn decoded<const TARGET: usize>(
    value: Nonnegative,
    quantity: HistoryQuantity,
) -> Result<Register<TARGET>, HistoryError> {
    let (significand, shift) = value.parts();
    place(&Register::from_limbs([significand]), shift, quantity)
}

fn checked_sum<const LIMBS: usize>(
    left: &Register<LIMBS>,
    right: &Register<LIMBS>,
    quantity: HistoryQuantity,
) -> Result<Register<LIMBS>, HistoryError> {
    let mut sum = left.clone();
    if sum.overflowing_add(right) {
        Err(HistoryError::Capacity { quantity })
    } else {
        Ok(sum)
    }
}

impl CircleMotion {
    pub(crate) fn new(length_bits: u64, velocity_bits: u64) -> Result<Self, HistoryError> {
        let length = decoded::<33>(
            nonnegative(length_bits, HistoryQuantity::Circumference)?,
            HistoryQuantity::Circumference,
        )?;
        if length.is_zero() {
            return Err(HistoryError::ZeroCircumference);
        }
        let velocity = Finite::from_bits(velocity_bits).ok_or(HistoryError::Nonfinite {
            quantity: HistoryQuantity::CarrierVelocity,
        })?;
        // Length is decoded on 2^-1074; motion products use 2^-2148.
        let modulus = place(&length, 1074, HistoryQuantity::Position)?;
        let half_period = place(&length, 1073, HistoryQuantity::Position)?;
        Ok(Self {
            length,
            modulus: NonZeroRegister::new(modulus).expect("positive decoded circumference"),
            half_period,
            velocity,
        })
    }

    fn position(&self, bits: u64, quantity: HistoryQuantity) -> Result<Finite, HistoryError> {
        let value = nonnegative(bits, quantity)?;
        let word = decoded::<33>(value, quantity)?;
        if !matches!(word.compare(&self.length), Ordering::Less) {
            return Err(HistoryError::OutsideCircle { quantity });
        }
        Ok(Finite::from_nonnegative(value))
    }

    fn defect(
        &self,
        source: u64,
        candidate: u64,
        duration: Duration,
    ) -> Result<Register<66>, HistoryError> {
        let source = self.position(source, HistoryQuantity::SourcePosition)?;
        let candidate = self.position(candidate, HistoryQuantity::CandidatePosition)?;
        let mut difference = SignedSum {
            positive: Register::ZERO,
            negative: Register::ZERO,
        };
        // Exact candidate - source - velocity * duration before circular reduction.
        let capacity = HistoryError::Capacity {
            quantity: HistoryQuantity::Position,
        };
        match difference.product(Nonnegative::ONE, candidate, false) {
            Ok(()) => {}
            Err(_) => return Err(capacity),
        }
        match difference.product(Nonnegative::ONE, source, true) {
            Ok(()) => {}
            Err(_) => return Err(capacity),
        }
        match difference.product(duration.magnitude(), self.velocity, true) {
            Ok(()) => {}
            Err(_) => return Err(capacity),
        }
        let (_, remainder) = difference.magnitude().div_rem(&self.modulus).into_parts();
        let mut complement = self.modulus.register().clone();
        complement.subtract(&remainder);
        if matches!(remainder.compare(&complement), Ordering::Greater) {
            Ok(complement)
        } else {
            Ok(remainder)
        }
    }
}

impl PositionRadius {
    pub(crate) const ZERO: Self = Self(Register::ZERO);

    pub fn numerator(&self) -> &Register<66> {
        &self.0
    }

    pub(crate) fn after_delay(
        &self,
        motion: &CircleMotion,
        source_position: u64,
        candidate_position: u64,
        duration: Duration,
    ) -> Result<Self, HistoryError> {
        let defect = motion.defect(source_position, candidate_position, duration)?;
        let sum = checked_sum(&self.0, &defect, HistoryQuantity::Position)?;
        Ok(Self(
            if matches!(sum.compare(&motion.half_period), Ordering::Greater) {
                motion.half_period.clone()
            } else {
                sum
            },
        ))
    }
}

impl ElapsedTime {
    pub(crate) const ZERO: Self = Self(Register::ZERO);

    pub fn numerator(&self) -> &Register<34> {
        &self.0
    }
}

impl AmountRadius {
    pub(crate) const ZERO: Self = Self(Register::ZERO);

    pub fn numerator(&self) -> &Register<132> {
        &self.0
    }

    pub(crate) fn after_release(
        &self,
        stock_bits: u64,
        position: &PositionRadius,
        motion: &CircleMotion,
        cells: usize,
        native_discrepancy: &Register<66>,
    ) -> Result<Self, HistoryError> {
        if !(3..=64).contains(&cells) {
            return Err(HistoryError::CellCount { actual: cells });
        }
        let stock = nonnegative(stock_bits, HistoryQuantity::PacketStock)?;
        let (scaled_position, high) = position.0.mul_word(cells as u64);
        let sensitivity = if high != 0
            || !matches!(
                scaled_position.compare(motion.modulus.register()),
                Ordering::Less
            ) {
            motion.modulus.register().clone()
        } else {
            scaled_position
        };
        let (significand, shift) = stock.parts();
        let (low, high) = sensitivity.mul_word(significand);
        let mut wide = [0; 67];
        wide[..66].copy_from_slice(low.limbs());
        wide[66] = high;
        let sensitivity = place::<67, 132>(
            &Register::from_limbs(wide),
            shift + 2150,
            HistoryQuantity::FieldAmount,
        )?;
        let discrepancy = place::<66, 132>(native_discrepancy, 3223, HistoryQuantity::FieldAmount)?;
        let numerator = checked_sum(&discrepancy, &sensitivity, HistoryQuantity::FieldAmount)?;
        let divisor = NonZeroRegister::new(place::<33, 132>(
            &motion.length,
            0,
            HistoryQuantity::FieldAmount,
        )?)
        .expect("positive decoded circumference");
        let (mut charge, remainder) = numerator.div_rem(&divisor).into_parts();
        // One outward rounding after combining both rational error contributions.
        if !remainder.is_zero() {
            let mut one = [0; 132];
            one[0] = 1;
            charge = checked_sum(
                &charge,
                &Register::from_limbs(one),
                HistoryQuantity::FieldAmount,
            )?;
        }
        self.after_delay(&charge)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::{BigInt, BigUint};
    use proptest::prelude::*;

    const MAX: u64 = 0x7fef_ffff_ffff_ffff;

    // Independent IEEE-754 decoding onto the 2^-1074 integer lattice.
    fn word(bits: u64) -> BigInt {
        let exponent = (bits >> 52) & 0x7ff;
        assert_ne!(exponent, 0x7ff);
        let fraction = bits & ((1_u64 << 52) - 1);
        let magnitude = if exponent == 0 {
            BigInt::from(fraction)
        } else {
            BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
        };
        if bits >> 63 == 0 {
            magnitude
        } else {
            -magnitude
        }
    }

    fn integer<const N: usize>(value: &Register<N>) -> BigInt {
        BigInt::from(BigUint::from_bytes_le(
            &value
                .limbs()
                .iter()
                .flat_map(|limb| limb.to_le_bytes())
                .collect::<Vec<_>>(),
        ))
    }

    fn register<const N: usize>(value: &BigInt) -> Register<N> {
        assert!(value >= &BigInt::from(0));
        let (_, bytes) = value.to_bytes_le();
        assert!(bytes.len() <= 8 * N);
        let mut limbs = [0; N];
        for (index, byte) in bytes.iter().enumerate() {
            limbs[index / 8] |= u64::from(*byte) << (8 * (index % 8));
        }
        Register::from_limbs(limbs)
    }

    fn motion_oracle(
        length: u64,
        velocity: u64,
        source: u64,
        candidate: u64,
        duration: u64,
    ) -> BigInt {
        let modulus: BigInt = word(length) << 1074;
        let difference: BigInt =
            ((word(candidate) - word(source)) << 1074) - word(velocity) * word(duration);
        let magnitude = if difference < BigInt::from(0) {
            -difference
        } else {
            difference
        };
        let remainder: BigInt = magnitude % &modulus;
        remainder.clone().min(modulus - remainder)
    }

    fn motion_case(length: f64, velocity: f64, source: f64, candidate: f64, duration: f64) {
        let motion = CircleMotion::new(length.to_bits(), velocity.to_bits()).unwrap();
        let radius = PositionRadius::ZERO
            .after_delay(
                &motion,
                source.to_bits(),
                candidate.to_bits(),
                Duration::from_bits(duration.to_bits()).unwrap(),
            )
            .unwrap();
        assert_eq!(
            integer(radius.numerator()),
            motion_oracle(
                length.to_bits(),
                velocity.to_bits(),
                source.to_bits(),
                candidate.to_bits(),
                duration.to_bits(),
            )
        );
    }

    #[test]
    fn motion_handles_seams_signed_velocity_windings_and_antipodes() {
        motion_case(3.0, 1.0, 2.75, 0.0, 0.25);
        motion_case(3.0, -1.0, 0.25, 0.0, 0.25);
        motion_case(3.0, 12.0, 0.5, 0.5, 1000.0);
        motion_case(3.0, -12.0, 0.5, 0.5, 1000.0);
        motion_case(3.0, 0.0, 0.0, 1.5, 0.0);
        motion_case(3.0, -0.0, -0.0, 0.0, -0.0);
        motion_case(
            f64::from_bits(3),
            f64::MAX,
            0.0,
            f64::from_bits(1),
            f64::MAX,
        );
        motion_case(f64::MAX, -f64::MAX, 0.0, f64::MAX / 2.0, f64::MAX);
    }

    #[test]
    fn position_radius_caps_at_the_half_period() {
        let motion = CircleMotion::new(3.0_f64.to_bits(), 0).unwrap();
        let duration = Duration::from_bits(0).unwrap();
        let first = PositionRadius::ZERO
            .after_delay(&motion, 0, 1.0_f64.to_bits(), duration)
            .unwrap();
        let capped = first
            .after_delay(&motion, 0, 1.0_f64.to_bits(), duration)
            .unwrap();
        assert_eq!(integer(capped.numerator()), word(3.0_f64.to_bits()) << 1073);
        assert_eq!(
            capped
                .after_delay(&motion, 0, 1.0_f64.to_bits(), duration)
                .unwrap(),
            capped
        );
    }

    #[test]
    fn trust_boundary_rejects_invalid_words_and_circle_endpoints() {
        assert_eq!(
            CircleMotion::new(0, 0).unwrap_err(),
            HistoryError::ZeroCircumference
        );
        assert!(matches!(
            CircleMotion::new((-1.0_f64).to_bits(), 0),
            Err(HistoryError::Negative { .. })
        ));
        assert!(matches!(
            CircleMotion::new(1.0_f64.to_bits(), f64::INFINITY.to_bits()),
            Err(HistoryError::Nonfinite { .. })
        ));
        let motion = CircleMotion::new(1.0_f64.to_bits(), 0).unwrap();
        for position in [1.0, 2.0, -1.0, f64::INFINITY] {
            assert!(
                PositionRadius::ZERO
                    .after_delay(
                        &motion,
                        0,
                        position.to_bits(),
                        Duration::from_bits(0).unwrap()
                    )
                    .is_err()
            );
        }
        assert!(matches!(
            AmountRadius::ZERO.after_release(0, &PositionRadius::ZERO, &motion, 2, &Register::ZERO),
            Err(HistoryError::CellCount { actual: 2 })
        ));
        assert!(matches!(
            AmountRadius::ZERO.after_release(
                (-1.0_f64).to_bits(),
                &PositionRadius::ZERO,
                &motion,
                3,
                &Register::ZERO
            ),
            Err(HistoryError::Negative { .. })
        ));
    }

    #[test]
    fn cumulative_capacity_refusal_is_transactional() {
        let radius = AmountRadius(Register::from_limbs([u64::MAX; 132]));
        let retained = radius.clone();
        let mut one = [0; 132];
        one[0] = 1;
        assert!(matches!(
            radius.after_delay(&Register::from_limbs(one)),
            Err(HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            })
        ));
        assert_eq!(radius, retained);
        let elapsed = ElapsedTime(Register::from_limbs([u64::MAX; 34]));
        let retained = elapsed.clone();
        assert!(
            elapsed
                .after_delay(Duration::from_bits(1).unwrap())
                .is_err()
        );
        assert_eq!(elapsed, retained);
    }

    #[test]
    fn exact_elapsed_retains_all_duration_words() {
        let mut elapsed = ElapsedTime::ZERO;
        let mut oracle = BigInt::from(0);
        for bits in [
            0,
            1_u64 << 63,
            1,
            0.1_f64.to_bits(),
            0.2_f64.to_bits(),
            MAX,
            MAX,
        ] {
            elapsed = elapsed
                .after_delay(Duration::from_bits(bits).unwrap())
                .unwrap();
            oracle += word(bits);
            assert_eq!(integer(elapsed.numerator()), oracle);
        }
    }

    fn reset_case(length: u64, stock: u64, cells: usize, position: BigInt, native: Register<66>) {
        let motion = CircleMotion::new(length, 0).unwrap();
        let position = PositionRadius(register(&position));
        let old = AmountRadius(register(&BigInt::from(37)));
        let result = old
            .after_release(stock, &position, &motion, cells, &native)
            .unwrap();
        let g = word(length);
        let cap = (integer(position.numerator()) * cells).min(&g << 1074);
        let numerator = (integer(&native) << 3223) + ((word(stock) * cap) << 2150);
        let charge = (&numerator + &g - 1) / &g;
        assert_eq!(integer(result.numerator()), BigInt::from(37) + &charge);
        // The result encloses the exact combined rational charge and is its ceiling.
        assert!(&charge * &g >= numerator);
        if charge > BigInt::from(0) {
            assert!((&charge - 1) * &g < numerator);
        }
        assert_eq!(integer(old.numerator()), BigInt::from(37));
    }

    #[test]
    fn release_combines_then_rounds_outward_with_widened_products() {
        let mut native = [0; 66];
        native[0] = 1;
        reset_case(
            3.0_f64.to_bits(),
            1.0_f64.to_bits(),
            3,
            BigInt::from(1),
            Register::from_limbs(native),
        );
        reset_case(
            1,
            MAX,
            64,
            BigInt::from(1) << 1073,
            Register::from_limbs([u64::MAX; 66]),
        );
        reset_case(
            MAX,
            MAX,
            64,
            word(MAX) << 1073,
            Register::from_limbs([u64::MAX; 66]),
        );
        reset_case(MAX, 0, 3, word(MAX) << 1073, Register::ZERO);
        reset_case(
            3.0_f64.to_bits(),
            2.0_f64.to_bits(),
            3,
            BigInt::from(0),
            Register::ZERO,
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(48))]

        #[test]
        fn motion_matches_exact_independent_integer_circle(
            length in 1_u64..=MAX,
            velocity in 0_u64..=MAX,
            negative in any::<bool>(),
            duration in 0_u64..=MAX,
        ) {
            let velocity = velocity | (u64::from(negative) << 63);
            let source = length / 2;
            let candidate = length / 3;
            let motion = CircleMotion::new(length, velocity).unwrap();
            let result = PositionRadius::ZERO.after_delay(&motion, source, candidate, Duration::from_bits(duration).unwrap()).unwrap();
            prop_assert_eq!(integer(result.numerator()), motion_oracle(length, velocity, source, candidate, duration));
        }

        #[test]
        fn combined_reset_charge_is_the_exact_ceiling(
            length in 1_u64..=MAX,
            stock in 0_u64..=MAX,
            cells in 3_usize..=64,
            fraction in 0_u32..=u32::MAX,
            native_word in any::<u64>(),
        ) {
            let position = ((word(length) << 1073) * fraction) / u32::MAX;
            let mut native = [0; 66];
            native[0] = native_word;
            reset_case(length, stock, cells, position, Register::from_limbs(native));
        }
    }
}
