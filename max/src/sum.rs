use crate::{Error, Stage};

mod compact;

// Every binary64 term is an integer multiple of 2^-1074. The largest term
// has top bit 2097 in those units. 34 words also leave headroom for a usize
// number of terms, even when their running total cannot round finite.
const WORD_COUNT: usize = 34;
const FRACTION: u64 = (1 << 52) - 1;
const IMPLICIT_BIT: u64 = 1 << 52;

/// Exact sum of finite binary64 terms, with a compact two-word path.
pub(crate) struct ExactSum(Representation);

enum Representation {
    Compact { high: f64, low: f64 },
    Wide(Wide),
}

impl Default for ExactSum {
    fn default() -> Self {
        Self(Representation::Compact {
            high: 0.0,
            low: 0.0,
        })
    }
}

impl ExactSum {
    pub(crate) fn zeros(length: usize) -> Result<Vec<Self>, Error> {
        let mut result = Vec::new();
        result
            .try_reserve_exact(length)
            .map_err(|_| Error::Allocation)?;
        result.resize_with(length, Self::default);
        Ok(result)
    }

    pub(crate) fn add(&mut self, value: f64, index: usize) -> Result<(), Error> {
        self.add_at(value, Stage::Continuity, index)
    }

    /// Admit a physical contribution when the running total rounds finite.
    pub(crate) fn add_at(&mut self, value: f64, stage: Stage, index: usize) -> Result<(), Error> {
        self.add_term(value, stage, index, true)
    }

    /// Add a constraint term whose representability is checked at the completed total.
    pub(crate) fn add_for_total(&mut self, value: f64, index: usize) -> Result<(), Error> {
        self.add_term(value, Stage::Continuity, index, false)
    }

    fn add_term(
        &mut self,
        value: f64,
        stage: Stage,
        index: usize,
        require_finite_subtotal: bool,
    ) -> Result<(), Error> {
        let arithmetic = Error::Arithmetic { stage, index };
        if !value.is_finite() {
            return Err(arithmetic);
        }
        if value.to_bits() & 0x7fff_ffff_ffff_ffff == 0 {
            return Ok(());
        }
        match &mut self.0 {
            Representation::Compact { high, low } => {
                if let Some((new_high, new_low)) = add_compact(*high, *low, value) {
                    *high = new_high;
                    *low = new_low;
                } else {
                    // Promote from the original words, including when an
                    // intermediate binary64 operation could not be represented.
                    let mut wide = Wide::new()?;
                    debug_assert!(high.is_finite() && low.is_finite());
                    if replay_promotion_bits(
                        &mut wide.words,
                        &mut wide.negative,
                        high.to_bits(),
                        low.to_bits(),
                        value.to_bits(),
                    )
                    .is_none()
                        || (require_finite_subtotal && wide.total().is_none())
                    {
                        return Err(arithmetic);
                    }
                    self.0 = Representation::Wide(wide);
                }
            }
            Representation::Wide(wide) => {
                if wide.add(value).is_none() || (require_finite_subtotal && wide.total().is_none())
                {
                    return Err(arithmetic);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn clear(&mut self) {
        match &mut self.0 {
            Representation::Compact { high, low } => {
                *high = 0.0;
                *low = 0.0;
            }
            Representation::Wide(wide) => {
                wide.words.fill(0);
                wide.negative = false;
            }
        }
    }

    /// Compare the exact magnitude with an already validated tolerance.
    pub(crate) fn exceeds(&self, tolerance: f64) -> bool {
        match &self.0 {
            Representation::Compact { high, low } => {
                compact::exceeds(high.to_bits(), low.to_bits(), tolerance.to_bits())
            }
            Representation::Wide(wide) => {
                debug_assert!(tolerance.is_finite());
                wide_exceeds(&wide.words, tolerance.to_bits())
            }
        }
    }

    pub(crate) fn total(&self) -> Option<f64> {
        match &self.0 {
            Representation::Compact { high, .. } => Some(*high),
            Representation::Wide(wide) => wide.total(),
        }
    }

    /// Emit all binary64 words of a sum whose nearest-even value is finite.
    pub(crate) fn words(&self) -> impl Iterator<Item = f64> {
        self.word_expansion()
    }

    fn word_expansion(&self) -> WordExpansion {
        match &self.0 {
            Representation::Compact { high, low } => WordExpansion::Compact {
                high: high.to_bits(),
                low: low.to_bits(),
            },
            Representation::Wide(wide) => {
                let mut magnitude = [0; WORD_COUNT];
                magnitude.copy_from_slice(&wide.words);
                WordExpansion::Wide {
                    magnitude,
                    negative: wide.negative,
                }
            }
        }
    }

    /// Combine independently admitted channels, rounding after all cancellation.
    pub(crate) fn combine(channels: &[(&Self, bool)]) -> Result<f64, Error> {
        let error = Error::Arithmetic {
            stage: Stage::PowerSum,
            index: 0,
        };
        let mut magnitude = [0; WORD_COUNT];
        let mut negative = false;
        let mut channel = 0;
        while channel < channels.len() {
            let (channel_sum, negate) = channels[channel];
            let added = match &channel_sum.0 {
                Representation::Compact { high, low } => {
                    let sign = if negate { 1 << 63 } else { 0 };
                    add_value_bits(&mut magnitude, &mut negative, high.to_bits() ^ sign).is_some()
                        && add_value_bits(&mut magnitude, &mut negative, low.to_bits() ^ sign)
                            .is_some()
                }
                Representation::Wide(wide) => add_signed_words(
                    &mut magnitude,
                    &mut negative,
                    &wide.words,
                    wide.negative ^ negate,
                )
                .is_some(),
            };
            if !added {
                return Err(error);
            }
            channel += 1;
        }
        match round_bits(&magnitude, negative) {
            Some(bits) => Ok(f64::from_bits(bits)),
            None => Err(error),
        }
    }
}

fn add_compact(high: f64, low: f64, value: f64) -> Option<(f64, f64)> {
    let (raised, carry) = two_sum(high, value)?;
    if low == 0.0 {
        return Some((raised, carry));
    }
    let (lowered, extra) = two_sum(low, carry)?;
    if extra != 0.0 {
        return None;
    }
    two_sum(raised, lowered)
}

fn two_sum(mut a: f64, mut b: f64) -> Option<(f64, f64)> {
    if a.abs() < b.abs() {
        std::mem::swap(&mut a, &mut b);
    }
    // Ordered FastTwoSum, with a finite rounded result as its precondition.
    let high = a + b;
    if !high.is_finite() {
        return None;
    }
    Some((high, (a - high) + b))
}

struct Wide {
    words: Vec<u64>,
    negative: bool,
}

impl Wide {
    fn new() -> Result<Self, Error> {
        Ok(Self {
            words: crate::error::zeros(WORD_COUNT, 0)?,
            negative: false,
        })
    }

    fn add(&mut self, value: f64) -> Option<()> {
        add_value(&mut self.words, &mut self.negative, value)
    }

    fn total(&self) -> Option<f64> {
        round(&self.words, self.negative)
    }
}

fn add_value(words: &mut [u64], negative: &mut bool, value: f64) -> Option<()> {
    debug_assert!(value.is_finite());
    add_value_bits(words, negative, value.to_bits())
}

// The callers supply finite binary64 words.
fn add_value_bits(words: &mut [u64], negative: &mut bool, bits: u64) -> Option<()> {
    add_signed_words(words, negative, &magnitude_words(bits), bits >> 63 != 0)
}

fn replay_promotion_bits(
    words: &mut [u64],
    negative: &mut bool,
    high: u64,
    low: u64,
    value: u64,
) -> Option<()> {
    if add_value_bits(words, negative, high).is_some()
        && add_value_bits(words, negative, low).is_some()
    {
        add_value_bits(words, negative, value)
    } else {
        None
    }
}

fn add_signed_words(
    words: &mut [u64],
    negative: &mut bool,
    rhs: &[u64],
    rhs_negative: bool,
) -> Option<()> {
    if *negative == rhs_negative {
        return add_words(words, rhs);
    }
    if greater_magnitude(rhs, words) {
        let mut difference = [0; WORD_COUNT];
        difference.copy_from_slice(rhs);
        subtract_words(&mut difference, words);
        words.copy_from_slice(&difference);
        *negative = rhs_negative;
    } else {
        subtract_words(words, rhs);
    }
    Some(())
}

fn wide_exceeds(words: &[u64], tolerance_bits: u64) -> bool {
    greater_magnitude(words, &magnitude_words(tolerance_bits))
}

fn magnitude_words(bits: u64) -> [u64; WORD_COUNT] {
    let exponent = ((bits >> 52) & 0x7ff) as usize;
    let mantissa = bits & FRACTION;
    let (mantissa, shift) = if exponent == 0 {
        (mantissa, 0)
    } else {
        (mantissa | IMPLICIT_BIT, exponent - 1)
    };
    let place = shift / 64;
    let segment = u128::from(mantissa) << (shift % 64);
    let mut words = [0; WORD_COUNT];
    words[place] = segment as u64;
    words[place + 1] = (segment >> 64) as u64;
    words
}

// Both magnitudes have WORD_COUNT limbs in ascending order of significance.
fn greater_magnitude(left: &[u64], right: &[u64]) -> bool {
    let mut i = left.len();
    while i > 0 {
        i -= 1;
        let a = left[i];
        let b = right[i];
        if a != b {
            return a > b;
        }
    }
    false
}

fn add_words(left: &mut [u64], right: &[u64]) -> Option<()> {
    let mut carry = false;
    let mut i = 0;
    while i < left.len() && i < right.len() {
        let (sum, carried_input) = left[i].overflowing_add(right[i]);
        let (sum, carried_word) = sum.overflowing_add(u64::from(carry));
        left[i] = sum;
        carry = carried_input || carried_word;
        i += 1;
    }
    if carry { None } else { Some(()) }
}

fn subtract_words(left: &mut [u64], right: &[u64]) {
    let mut borrow = false;
    let mut i = 0;
    while i < left.len() && i < right.len() {
        let (difference, borrowed_input) = left[i].overflowing_sub(right[i]);
        let (difference, borrowed_word) = difference.overflowing_sub(u64::from(borrow));
        left[i] = difference;
        borrow = borrowed_input || borrowed_word;
        i += 1;
    }
    debug_assert!(!borrow);
}

fn round(words: &[u64], negative: bool) -> Option<f64> {
    round_bits(words, negative).map(f64::from_bits)
}

fn round_bits(words: &[u64], negative: bool) -> Option<u64> {
    let Some((place, word)) = last_nonzero(words, words.len()) else {
        return Some(0);
    };
    let top = place * 64 + (63 - word.leading_zeros() as usize);
    let code = if top <= 52 {
        // These are subnormal or in the first normal binade, with exact bits.
        word
    } else {
        let shift = top - 52;
        if shift >= 2046 {
            return None;
        }
        let mantissa = shifted_mantissa(words, shift);
        // The implicit bit adds one to the exponent field, and incrementing
        // the encoding carries directly into the next binade when required.
        let mut code = ((shift as u64) << 52) + mantissa;
        if round_up(words, shift, mantissa) {
            code += 1;
        }
        if code >= 0x7ff0_0000_0000_0000 {
            return None;
        }
        code
    };
    Some(if negative { code | (1 << 63) } else { code })
}

fn last_nonzero(words: &[u64], mut end: usize) -> Option<(usize, u64)> {
    while end > 0 {
        end -= 1;
        let word = words[end];
        if word != 0 {
            return Some((end, word));
        }
    }
    None
}

fn shifted_mantissa(words: &[u64], shift: usize) -> u64 {
    let place = shift / 64;
    let offset = shift % 64;
    let mut mantissa = words[place] >> offset;
    if offset != 0 {
        mantissa |= words[place + 1] << (64 - offset);
    }
    mantissa
}

fn round_up(words: &[u64], shift: usize, mantissa: u64) -> bool {
    let guard = shift - 1;
    let guard_mask = 1_u64 << (guard % 64);
    let place = guard / 64;
    let guard_word = words[place];
    guard_word & guard_mask != 0
        && (mantissa & 1 != 0
            || guard_word & (guard_mask - 1) != 0
            || last_nonzero(words, place).is_some())
}

// The wide remainder stays inline so traversing a row needs no allocation.
#[allow(clippy::large_enum_variant)]
enum WordExpansion {
    Compact {
        high: u64,
        low: u64,
    },
    Wide {
        magnitude: [u64; WORD_COUNT],
        negative: bool,
    },
}

impl WordExpansion {
    fn next_bits(&mut self) -> Option<u64> {
        const MAGNITUDE: u64 = 0x7fff_ffff_ffff_ffff;
        match self {
            Self::Compact { high, low } => {
                if *high & MAGNITUDE != 0 {
                    let leading = *high;
                    *high = 0;
                    Some(leading)
                } else if *low & MAGNITUDE != 0 {
                    let leading = *low;
                    *low = 0;
                    Some(leading)
                } else {
                    None
                }
            }
            Self::Wide {
                magnitude,
                negative,
            } => {
                let Some(leading) = round_bits(magnitude, *negative) else {
                    panic!("admitted remainder is finite");
                };
                if leading == 0 {
                    return None;
                }
                // Subtracting the nearest value strictly reduces the magnitude.
                let Some(()) = add_value_bits(magnitude, negative, leading ^ (1 << 63)) else {
                    panic!("remainder fits exact storage");
                };
                Some(leading)
            }
        }
    }
}

impl Iterator for WordExpansion {
    type Item = f64;

    fn next(&mut self) -> Option<Self::Item> {
        self.next_bits().map(f64::from_bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sum<const N: usize>(words: [f64; N]) -> ExactSum {
        let mut sum = ExactSum::default();
        for value in words {
            sum.add(value, 0).unwrap();
        }
        sum
    }

    #[test]
    fn signed_limb_overflow_writes_the_modular_buffer() {
        let mut words = [u64::MAX; WORD_COUNT];
        let mut negative = true;
        let mut rhs = [0; WORD_COUNT];
        rhs[0] = 1;

        assert_eq!(
            add_signed_words(&mut words, &mut negative, &rhs, true),
            None
        );
        assert_eq!(words, [0; WORD_COUNT]);
        assert!(negative);
    }

    #[test]
    fn signed_limb_subtraction_can_swap_and_borrow_across_all_words() {
        let mut words = [0; WORD_COUNT];
        words[0] = 1;
        let mut negative = false;
        let mut rhs = [0; WORD_COUNT];
        rhs[WORD_COUNT - 1] = 1;

        assert_eq!(
            add_signed_words(&mut words, &mut negative, &rhs, true),
            Some(())
        );
        let mut expected = [u64::MAX; WORD_COUNT];
        expected[WORD_COUNT - 1] = 0;
        assert_eq!(words, expected);
        assert!(negative);
    }

    #[test]
    fn equal_opposite_magnitudes_keep_the_accumulator_zero_sign() {
        let mut words = magnitude_words(1);
        let mut negative = true;

        assert_eq!(add_value_bits(&mut words, &mut negative, 1), Some(()));
        assert_eq!(words, [0; WORD_COUNT]);
        assert!(negative);
        assert_eq!(add_value_bits(&mut words, &mut negative, 0), Some(()));
        assert_eq!(words, [0; WORD_COUNT]);
        assert!(negative);
        assert_eq!(add_value_bits(&mut words, &mut negative, 1), Some(()));
        assert_eq!(words, magnitude_words(1));
        assert!(!negative);
    }

    #[test]
    fn promoted_sum_survives_nested_cancellation_to_a_subnormal() {
        let large = 2.0_f64.powi(54);
        let tiny = f64::from_bits(1);
        let mut sum = sum([large, 0.5, tiny, -0.5, -large]);
        assert!(matches!(sum.0, Representation::Wide(_)));
        sum.add(0.0, 0).unwrap();
        sum.add(-0.0, 0).unwrap();
        assert_eq!(sum.total(), Some(tiny));
        assert!(sum.exceeds(0.0));
        assert!(!sum.exceeds(tiny));
        sum.clear();
        assert!(matches!(sum.0, Representation::Wide(_)));
        sum.add(-0.0, 0).unwrap();
        assert_eq!(sum.total(), Some(0.0));
        sum.add(-tiny, 0).unwrap();
        assert_eq!(sum.total(), Some(-tiny));
    }

    #[test]
    fn wide_tolerance_cmp_uses_limbs_in_order_of_significance() {
        // An exponent field of 64 shifts the significand left by 63 bits.
        let tolerance_bits = (64_u64 << 52) | 1;
        let mut words = [0; WORD_COUNT];
        words[1] = 1 << 51;
        words[0] = (1 << 63) - 1;
        assert!(!wide_exceeds(&words, tolerance_bits));
        words[0] += 1;
        assert!(!wide_exceeds(&words, tolerance_bits));
        words[0] += 1;
        assert!(wide_exceeds(&words, tolerance_bits));

        words[1] -= 1;
        words[0] = u64::MAX;
        assert!(!wide_exceeds(&words, tolerance_bits));
        words[1] += 2;
        words[0] = 0;
        assert!(wide_exceeds(&words, tolerance_bits));

        words = [0; WORD_COUNT];
        words[WORD_COUNT - 1] = 1;
        assert!(wide_exceeds(&words, f64::MAX.to_bits()));
    }

    #[test]
    fn tolerance_cmp_and_nearest_even_use_all_words() {
        let half_ulp = 2.0_f64.powi(-53);
        let min = f64::from_bits(1);
        let tied = sum([1.0, half_ulp]);
        assert_eq!(tied.total(), Some(1.0));
        assert!(tied.exceeds(1.0));
        let above_tie = sum([1.0, half_ulp, min]);
        assert_eq!(above_tie.total(), Some(1.0_f64.next_up()));
        assert!(!above_tie.exceeds(1.0_f64.next_up()));
        let below_tie = sum([-1.0, -half_ulp, min]);
        assert_eq!(below_tie.total(), Some(-1.0));
        assert!(below_tie.exceeds(1.0));
    }

    #[test]
    fn compact_tolerance_handles_signed_zero_and_subnormal_remainders() {
        let min = f64::from_bits(1);
        let first_gap = f64::from_bits(0x0020_0000_0000_0000);
        assert!(!sum([-0.0, 0.0]).exceeds(-0.0));
        assert!(sum([-min]).exceeds(-0.0));
        for sign in [1.0, -1.0] {
            let outward = sum([sign * first_gap, sign * min]);
            assert!(matches!(outward.0, Representation::Compact { .. }));
            assert_eq!(outward.total(), Some(sign * first_gap));
            assert!(outward.exceeds(first_gap));

            let inward = sum([sign, -sign * 2.0_f64.powi(-54)]);
            assert!(matches!(inward.0, Representation::Compact { .. }));
            assert_eq!(inward.total(), Some(sign));
            assert!(!inward.exceeds(1.0));
        }
    }

    #[test]
    fn finite_rounding_checks_the_exact_partial_result() {
        let quarter_ulp = 2.0_f64.powi(969);
        let mut sum = sum([f64::MAX, -quarter_ulp, 2.0 * quarter_ulp]);
        assert_eq!(sum.total(), Some(f64::MAX));
        assert!(sum.exceeds(f64::MAX));
        assert_eq!(
            sum.add_at(quarter_ulp, Stage::PowerSum, 3),
            Err(Error::Arithmetic {
                stage: Stage::PowerSum,
                index: 3,
            })
        );
    }

    #[test]
    fn accumulator_keeps_the_correct_state_after_a_subtotal_refusal() {
        for sign in [1.0, -1.0] {
            let maximum = sign * f64::MAX;
            let midpoint_step = sign * 2.0_f64.powi(970);
            let mut subtotal = sum([maximum]);

            assert_eq!(
                subtotal.add_at(midpoint_step, Stage::PowerSum, 7),
                Err(Error::Arithmetic {
                    stage: Stage::PowerSum,
                    index: 7,
                })
            );
            let Representation::Compact { high, low } = subtotal.0 else {
                panic!("a refused promotion must keep the original pair");
            };
            assert_eq!((high.to_bits(), low.to_bits()), (maximum.to_bits(), 0));

            subtotal.add_for_total(midpoint_step, 8).unwrap();
            assert!(matches!(subtotal.0, Representation::Wide(_)));
            assert_eq!(subtotal.total(), None);
            subtotal.add_for_total(-midpoint_step, 9).unwrap();
            assert_eq!(subtotal.total(), Some(maximum));

            assert_eq!(
                subtotal.add_at(midpoint_step, Stage::Continuity, 10),
                Err(Error::Arithmetic {
                    stage: Stage::Continuity,
                    index: 10,
                })
            );
            for zero in [0.0, -0.0] {
                subtotal.add_at(zero, Stage::Continuity, 11).unwrap();
                assert_eq!(subtotal.total(), None);
            }
            subtotal.add_for_total(-midpoint_step, 12).unwrap();
            assert_eq!(subtotal.total(), Some(maximum));
            subtotal.add_for_total(-maximum, 13).unwrap();
            assert!(!subtotal.exceeds(0.0));
        }
    }

    #[test]
    fn promotion_one_subnormal_below_the_overflow_midpoint() {
        let minimum = f64::from_bits(1);
        let half_ulp = 2.0_f64.powi(970);
        for sign in [1.0, -1.0] {
            let maximum = sign * f64::MAX;
            let mut subtotal = sum([maximum, -sign * minimum]);
            assert!(matches!(subtotal.0, Representation::Compact { .. }));

            subtotal
                .add_at(sign * half_ulp, Stage::PowerSum, 33)
                .unwrap();
            assert!(matches!(subtotal.0, Representation::Wide(_)));
            assert_eq!(subtotal.total(), Some(maximum));
            assert_eq!(
                subtotal.words().collect::<Vec<_>>(),
                [maximum, sign * half_ulp, -sign * minimum]
            );
            assert!(subtotal.exceeds(f64::MAX));
            assert_eq!(
                subtotal.add_at(sign * minimum, Stage::PowerSum, 34),
                Err(Error::Arithmetic {
                    stage: Stage::PowerSum,
                    index: 34,
                })
            );
        }
    }

    #[test]
    fn balance_rounds_only_after_exact_channels_cancel() {
        let large = sum([f64::MAX]);
        let increment = sum([2.0_f64.powi(970)]);
        assert_eq!(
            ExactSum::combine(&[(&large, false), (&increment, false), (&large, true)]),
            Ok(increment.total().unwrap())
        );
        assert_eq!(
            ExactSum::combine(&[(&large, false), (&increment, false)]),
            Err(Error::Arithmetic {
                stage: Stage::PowerSum,
                index: 0,
            })
        );
        let large = 2.0_f64.powi(54);
        let tiny = f64::from_bits(1);
        let positive = sum([large, 0.5, tiny]);
        let negative = sum([-large, -0.5]);
        assert_eq!(
            ExactSum::combine(&[(&positive, false), (&negative, false)]),
            Ok(tiny)
        );
    }

    #[test]
    fn mixed_balance_cancels_an_unrepresentable_prefix_to_one_subnormal() {
        let high = -f64::MAX;
        let low = -2.0_f64.powi(969);
        let tiny = f64::from_bits(1);
        let mut compact = ExactSum::default();
        let mut wide = ExactSum::default();
        for (i, value) in [high, low].into_iter().enumerate() {
            compact.add_at(value, Stage::PowerSum, i).unwrap();
            wide.add_at(value, Stage::PowerSum, i).unwrap();
        }
        wide.add_at(-tiny, Stage::PowerSum, 2).unwrap();
        assert!(
            matches!(compact.0, Representation::Compact { high: h, low: l }
            if h == high && l == low)
        );
        assert!(matches!(
            wide.0,
            Representation::Wide(Wide { negative: true, .. })
        ));
        assert_eq!(compact.total(), Some(high));
        assert_eq!(wide.total(), Some(high));
        assert_eq!(
            ExactSum::combine(&[(&compact, false), (&compact, false)]),
            Err(Error::Arithmetic {
                stage: Stage::PowerSum,
                index: 0,
            })
        );
        assert_eq!(
            ExactSum::combine(&[
                (&compact, false),
                (&compact, false),
                (&wide, true),
                (&compact, true),
            ])
            .map(f64::to_bits),
            Ok(1)
        );
    }

    #[test]
    fn all_words_represent_rounding_and_its_full_signed_remainder() {
        let half_ulp = 2.0_f64.powi(-53);
        let tiny = f64::from_bits(1);
        for sign in [1.0, -1.0] {
            let above_tie = sum([sign, sign * half_ulp, sign * tiny]);
            assert!(matches!(above_tie.0, Representation::Wide(_)));
            let mut words = above_tie.words();
            for expected in [sign * 1.0_f64.next_up(), -sign * half_ulp, sign * tiny] {
                assert_eq!(words.next(), Some(expected));
            }
            assert_eq!(words.next(), None);
            assert_eq!(words.next(), None);
        }
        let large = 2.0_f64.powi(54);
        let negative = sum([-large, -0.5, -tiny]);
        assert_eq!(negative.words().collect::<Vec<_>>(), [-large, -0.5, -tiny]);
        assert_eq!(sum([tiny, -tiny]).words().next(), None);
    }

    #[test]
    fn compact_words_skip_both_zero_signs_and_keep_slot_order() {
        for zero in [0.0, -0.0] {
            for (high, low, expected) in [
                (zero, 2.0, vec![2.0]),
                (1.0, zero, vec![1.0]),
                (1.0, -2.0, vec![1.0, -2.0]),
                (zero, zero, vec![]),
            ] {
                let sum = ExactSum(Representation::Compact { high, low });
                assert_eq!(sum.words().collect::<Vec<_>>(), expected);
            }
        }
    }

    #[test]
    fn compact_update_promotes_when_the_residual_needs_a_third_word() {
        let least = f64::from_bits(1);
        let half_ulp = 2.0_f64.powi(-53);
        assert_eq!(add_compact(1.0, least, half_ulp), None);
        let (high, low) = add_compact(1.0, -half_ulp, half_ulp).unwrap();
        assert_eq!((high.to_bits(), low.to_bits()), (1.0_f64.to_bits(), 0));
    }

    #[test]
    fn ordered_sum_retains_the_sign_of_two_negative_zeros() {
        let (high, low) = two_sum(-0.0, -0.0).unwrap();
        assert_eq!((high.to_bits(), low.to_bits()), ((-0.0_f64).to_bits(), 0));
    }
}
