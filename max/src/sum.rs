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
    assert!(!borrow);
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

/// Fixed storage for a small number of totals on allocation-free field steps.
#[cfg(feature = "field")]
#[derive(Clone)]
pub(crate) struct StackSum {
    words: [u64; WORD_COUNT],
    negative: bool,
}

#[cfg(feature = "field")]
impl StackSum {
    pub(crate) const ZERO: Self = Self {
        words: [0; WORD_COUNT],
        negative: false,
    };

    pub(crate) fn add(&mut self, value: f64) -> Option<()> {
        if value == 0.0 {
            return Some(());
        }
        value.is_finite().then_some(())?;
        add_value(&mut self.words, &mut self.negative, value)
    }

    /// Include the rounding residual of a product. Leave room for all
    /// 106 product bits above the smallest subnormal before using FMA.
    fn product(a: f64, b: f64) -> Option<[f64; 2]> {
        let high = a * b;
        if !high.is_finite()
            || (a != 0.0 && b != 0.0 && high.abs() < f64::MIN_POSITIVE * 2.0_f64.powi(54))
        {
            return None;
        }
        Some([high, a.mul_add(b, -high)])
    }

    pub(crate) fn add_product(&mut self, a: f64, b: f64) -> Option<()> {
        let [high, low] = Self::product(a, b)?;
        self.add(high)?;
        self.add(low)
    }

    pub(crate) fn add_triple(&mut self, a: f64, b: f64, c: f64) -> Option<()> {
        let [high, low] = Self::product(a, b)?;
        self.add_product(high, c)?;
        self.add_product(low, c)
    }

    /// Scale the whole sum, including the residual below its leading word.
    pub(crate) fn add_scaled(&mut self, sum: &Self, scale: f64) -> Option<()> {
        if scale.abs() == 1.0 {
            return add_signed_words(
                &mut self.words,
                &mut self.negative,
                &sum.words,
                sum.negative ^ scale.is_sign_negative(),
            );
        }
        for word in sum.expansion()? {
            self.add_product(word, scale)?;
        }
        Some(())
    }

    fn expansion(&self) -> Option<WordExpansion> {
        // A finite leading word guarantees every smaller remainder fits.
        self.total()?;
        Some(WordExpansion::Wide {
            magnitude: self.words,
            negative: self.negative,
        })
    }

    // Cancel a positive odd divisor against the exact magnitude.
    // Powers of two leave its common factors unchanged. Each pass
    // carries less than one limb into the next pair.
    fn cancel_odd(mut self, divisor: u64) -> Option<(Self, u64)> {
        if divisor & 1 == 0 {
            return None;
        }
        if divisor == 1 {
            return Some((self, 1));
        }
        let mut common = u128::from(divisor);
        let mut remainder = 0;
        let mut i = WORD_COUNT;
        while i != 0 {
            i -= 1;
            remainder = ((remainder << 64) | u128::from(self.words[i])) % common;
        }
        while remainder != 0 {
            (common, remainder) = (remainder, common % remainder);
        }
        if common != 1 {
            i = WORD_COUNT;
            while i != 0 {
                i -= 1;
                let pair = (remainder << 64) | u128::from(self.words[i]);
                self.words[i] = (pair / common) as u64;
                remainder = pair % common;
            }
            if remainder != 0 {
                return None;
            }
        }
        Some((self, divisor / common as u64))
    }

    fn scaled(self, factor: f64) -> Option<Self> {
        if factor == 1.0 {
            return Some(self);
        }
        let mut result = Self::ZERO;
        result.add_scaled(&self, factor)?;
        Some(result)
    }

    /// Accumulate `(a - b) * x * y` without rounding the difference first.
    pub(crate) fn add_change(&mut self, a: f64, b: f64, x: f64, y: f64) -> Option<()> {
        let (high, low) = two_sum(a, -b)?;
        self.add_triple(high, x, y)?;
        if low != 0.0 {
            self.add_triple(low, x, y)?;
        }
        Some(())
    }

    pub(crate) fn total(&self) -> Option<f64> {
        round(&self.words, self.negative)
    }
}

/// Exact signed sum of edge defects divided by area and load. Only zero
/// is observable. A common denominator that outgrows the stack refuses.
#[cfg(feature = "field")]
pub(crate) struct QuotientSum {
    numerator: StackSum,
    /// Positive odd integer, stored in the same units as any other sum.
    denominator: StackSum,
}

#[cfg(feature = "field")]
impl QuotientSum {
    pub(crate) fn zero() -> Self {
        Self {
            numerator: StackSum::ZERO,
            denominator: StackSum {
                words: magnitude_words(1.0_f64.to_bits()),
                negative: false,
            },
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.numerator.words == [0; WORD_COUNT]
    }

    // d = odd * 2^k. The odd divisor fits in 53 bits and the multiplier
    // for the numerator is exactly 2^-k when it fits.
    fn split(d: f64) -> Option<(u64, f64)> {
        (d.is_normal() && d > 0.0).then_some(())?;
        let mantissa = (d.to_bits() & FRACTION) | IMPLICIT_BIT;
        let odd = mantissa >> mantissa.trailing_zeros();
        let scale = odd as f64 / d;
        scale.is_finite().then_some((odd, scale))
    }

    pub(crate) fn plus(self, defect: StackSum, area: f64, load: f64) -> Option<Self> {
        let (area, scale_area) = Self::split(area)?;
        let (load, scale_load) = Self::split(load)?;
        if defect.words == [0; WORD_COUNT] {
            return Some(self);
        }

        // Never round area * load. Reduce each factor separately,
        // including any repeated prime factors shared between them.
        let (term, area) = defect.cancel_odd(area)?;
        let (term, load) = term.cancel_odd(load)?;
        let term = term.scaled(scale_area)?.scaled(scale_load)?;

        // a/b + c/d = (a * (d/g) + c * (b/g)) / ((b/g) * d),
        // with d = area * load and g = gcd(b, d).
        let (multiple, by_area) = self.denominator.cancel_odd(area)?;
        let (multiple, by_load) = multiple.cancel_odd(load)?;
        let mut numerator = self
            .numerator
            .scaled(by_area as f64)?
            .scaled(by_load as f64)?;
        for word in multiple.expansion()? {
            numerator.add_scaled(&term, word)?;
        }
        if numerator.words == [0; WORD_COUNT] {
            return Some(Self::zero());
        }
        let denominator = multiple.scaled(area as f64)?.scaled(load as f64)?;
        denominator.total()?;
        Some(Self {
            numerator,
            denominator,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "field")]
    #[test]
    fn scaling_before_cancellation_keeps_every_residual() {
        let mut sum = StackSum::ZERO;
        let tail = 2.0_f64.powi(-180);
        for term in [1.0, -f64::EPSILON / 4.0, tail] {
            sum.add(term).unwrap();
        }
        assert_eq!(sum.total(), Some(1.0));
        for scale in [-1.0, 1.0, 0.625, -1.0 / 3.0] {
            let mut difference = StackSum::ZERO;
            difference.add_scaled(&sum, scale).unwrap();
            difference.add(-scale).unwrap();
            difference.add_product(scale, f64::EPSILON / 4.0).unwrap();
            assert_eq!(difference.total(), Some(tail * scale));
        }
        let mut tiny = StackSum::ZERO;
        tiny.add(f64::from_bits(1)).unwrap();
        let mut scaled = StackSum::ZERO;
        assert_eq!(scaled.add_scaled(&tiny, 0.5), None);
    }

    #[cfg(feature = "field")]
    fn contribution(value: f64) -> StackSum {
        let mut result = StackSum::ZERO;
        result.add(value).unwrap();
        result
    }

    #[cfg(feature = "field")]
    #[test]
    fn odd_reduction_preserves_a_signed_multiword_value() {
        let mut sum = contribution(-3.0);
        let tail = 2.0_f64.powi(-401);
        sum.add(3.0 * tail).unwrap();
        for invalid in [0, 2, u64::MAX - 1] {
            assert!(sum.clone().cancel_odd(invalid).is_none());
        }
        let (mut reduced, divisor) = sum.cancel_odd(15).unwrap();
        assert_eq!(divisor, 5);
        reduced.add(1.0).unwrap();
        assert_eq!(reduced.total(), Some(tail));
    }

    #[cfg(feature = "field")]
    #[test]
    fn unlike_divisors_cancel_only_with_the_entire_numerator() {
        // 1/3 + 1/5 = 8/15. The low word is invisible in a rounded quotient.
        for tail in [0.0, 2.0_f64.powi(-360)] {
            let mut last = contribution(-8.0);
            last.add(tail).unwrap();
            let sum = QuotientSum::zero()
                .plus(contribution(0.25), 1.0, 0.75)
                .unwrap()
                .plus(contribution(8.0), 1.0, 40.0)
                .unwrap()
                .plus(last, 1.0, 15.0)
                .unwrap();
            assert_eq!(sum.is_zero(), tail == 0.0);
        }
    }

    #[cfg(feature = "field")]
    #[test]
    fn a_zero_defect_still_requires_two_valid_divisors() {
        for bad in [0.0, -1.0, f64::from_bits(1), f64::INFINITY, f64::NAN] {
            for (area, load) in [(bad, 1.0), (1.0, bad)] {
                assert!(
                    QuotientSum::zero()
                        .plus(StackSum::ZERO, area, load)
                        .is_none()
                );
            }
        }
    }

    #[cfg(feature = "field")]
    #[test]
    fn an_area_load_product_that_rounds_to_one_is_not_one() {
        let a = 1.0 + f64::EPSILON;
        let b = 1.0 - f64::EPSILON;
        assert_eq!(a * b, 1.0);
        for (area, load, cancels) in [(1.0, 1.0, false), (b, a, true)] {
            let sum = QuotientSum::zero()
                .plus(contribution(1.0), a, b)
                .unwrap()
                .plus(contribution(-1.0), area, load)
                .unwrap();
            assert_eq!(sum.is_zero(), cancels);
        }
    }

    #[cfg(feature = "field")]
    #[test]
    fn proportional_loads_do_not_accumulate_spurious_factors() {
        let mut sum = QuotientSum::zero();
        for k in 0..1024 {
            let scale = f64::from(1_000_000_001 + 2 * k);
            sum = sum.plus(contribution(scale), 1.0, 3.0 * scale).unwrap();
        }
        assert!(sum.plus(contribution(-1024.0), 3.0, 1.0).unwrap().is_zero());
    }

    #[cfg(feature = "field")]
    #[test]
    fn crossing_many_divisors_preserves_exact_signs_or_refuses() {
        let mut sum = QuotientSum::zero();
        for sign in [1.0, -1.0] {
            for k in 0..12 {
                let load = f64::from(1_000_000_001 + 2 * k);
                sum = sum.plus(contribution(sign), 1.0, load).unwrap();
            }
        }
        assert!(sum.is_zero());
        let large = (0..64).try_fold(sum, |sum, k| {
            sum.plus(contribution(1.0), 1.0, f64::from(1_000_000_001 + 2 * k))
        });
        assert!(large.is_none());
    }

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
