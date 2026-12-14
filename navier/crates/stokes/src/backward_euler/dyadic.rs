//! Exact dyadic arithmetic for the cold backward-Euler path.

use core::{cmp::Ordering, mem::size_of};

use super::{BackwardEulerError, Complex64, StokesMode};

const WORD_BITS: usize = u64::BITS as usize;
const BINARY64_FRACTION: usize = 1074;
const LOWEST_UNIT: i32 = -1074;
const LOWEST_TIE: i32 = LOWEST_UNIT - 1;
const HIGHEST_EXPONENT: i32 = 1023;
const OVERFLOW_EXPONENT: i32 = HIGHEST_EXPONENT + 1;
const FRACTION_MASK: u64 = (1 << 52) - 1;
const HIDDEN_BIT: u64 = 1 << 52;
const SIGN_BIT: u64 = 1 << 63;

// Each finite binary64 word is an integer of magnitude < 2^2098 in units
// of 2^-1074. The norm and each part of the dot product add six products,
// using at most 4199 bits. The pressure denominator uses at most 6297
// bits. The projected numerator adds at most 18 triple products (6299
// bits); its denominator multiplies the norm by 1 + dt * rate (8396 bits).
// The scaled numerator and trial quotient product are at most 2^53 times
// the denominator, so at most 8396 + 53 bits are live in any integer.
const LIMBS: usize = (8396_usize + 53).div_ceil(WORD_BITS);

// Raw magnitudes of 2^-64 and 2^33 bound the compact exponent range.
const COMPACT_MIN: u64 = (1023 - 64) << 52;
const COMPACT_MAX: u64 = (1023 + 33) << 52;
const COMPACT_FRACTION: usize = 52 + 64;
// In units of 2^-116, an admitted input is smaller than 2^149.
// The norm adds six products (< 2^301), and 1 + dt * rate in
// two-factor units is less than 2^299. Their product bounds all
// denominators at 600 bits, leaving 53 more for rounding.
const COMPACT_LIMBS: usize = (600_usize + 53).div_ceil(WORD_BITS);

struct Workspace<const N: usize, const FRACTION: usize> {
    norm: Integer<N, FRACTION>,
    dot_real: Integer<N, FRACTION>,
    dot_imaginary: Integer<N, FRACTION>,
    denominator: Integer<N, FRACTION>,
    numerator: Integer<N, FRACTION>,
    term: Integer<N, FRACTION>,
}

impl<const N: usize, const FRACTION: usize> Workspace<N, FRACTION> {
    const fn new() -> Self {
        Self {
            norm: Integer::ZERO,
            dot_real: Integer::ZERO,
            dot_imaginary: Integer::ZERO,
            denominator: Integer::ZERO,
            numerator: Integer::ZERO,
            term: Integer::ZERO,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum ExactPlan {
    Compact,
    Wide,
}

impl ExactPlan {
    pub(super) fn select(
        gradient: &[Complex64; 3],
        rhs: &[Complex64; 3],
        timestep: f64,
        viscous_rate: f64,
    ) -> Self {
        if compact_admits(gradient, rhs, timestep, viscous_rate) {
            Self::Compact
        } else {
            Self::Wide
        }
    }

    pub(super) const fn workspace_values(self) -> usize {
        let bytes = match self {
            Self::Compact => size_of::<Workspace<COMPACT_LIMBS, COMPACT_FRACTION>>(),
            Self::Wide => size_of::<Workspace<LIMBS, BINARY64_FRACTION>>(),
        };
        bytes.div_ceil(size_of::<f64>())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn solve(
        self,
        gradient: [Complex64; 3],
        rhs: [Complex64; 3],
        timestep: f64,
        viscous_rate: f64,
    ) -> Result<StokesMode, BackwardEulerError> {
        match self {
            Self::Compact => {
                #[cfg(test)]
                tests::count_compact();
                evaluate::<COMPACT_LIMBS, COMPACT_FRACTION>(gradient, rhs, timestep, viscous_rate)
            }
            Self::Wide => {
                evaluate::<LIMBS, BINARY64_FRACTION>(gradient, rhs, timestep, viscous_rate)
            }
        }
    }
}

fn compact_admits(
    gradient: &[Complex64; 3],
    rhs: &[Complex64; 3],
    timestep: f64,
    viscous_rate: f64,
) -> bool {
    let compact = |value: f64| {
        let magnitude = value.to_bits() & !SIGN_BIT;
        magnitude == 0 || (COMPACT_MIN..COMPACT_MAX).contains(&magnitude)
    };
    compact(timestep)
        && compact(viscous_rate)
        && gradient
            .iter()
            .chain(rhs)
            .all(|word| compact(word.re) && compact(word.im))
}

#[inline(never)]
fn evaluate<const N: usize, const FRACTION: usize>(
    gradient: [Complex64; 3],
    rhs: [Complex64; 3],
    timestep: f64,
    viscous_rate: f64,
) -> Result<StokesMode, BackwardEulerError> {
    let mut workspace = Workspace::<N, FRACTION>::new();
    let Workspace {
        norm,
        dot_real,
        dot_imaginary,
        denominator,
        numerator,
        term,
    } = &mut workspace;

    norm.sum_products(
        term,
        gradient
            .into_iter()
            .flat_map(|g| [(g.re, g.re, false), (g.im, g.im, false)]),
    );
    denominator.assign_scaled(norm, timestep);
    // Compact admission gives dt * norm in [2^-192, 2^102) and
    // 1 + dt * rate in [1, 2^67). Check the rounding bounds for the
    // full-range inputs, which can approach the binary64 limits.
    if FRACTION != COMPACT_FRACTION {
        if !denominator.rounds_positive_finite(3 * FRACTION) {
            return Err(BackwardEulerError::PressureDenominator);
        }
        term.set_product(timestep, viscous_rate);
        numerator.set_small(1, 2 * FRACTION, false);
        term.add(numerator, false);
        if !term.rounds_positive_finite(2 * FRACTION) {
            return Err(BackwardEulerError::VelocityDenominator);
        }
    }

    dot_real.sum_products(
        term,
        gradient
            .into_iter()
            .zip(rhs)
            .flat_map(|(g, r)| [(g.re, r.re, false), (g.im, r.im, false)]),
    );
    dot_imaginary.sum_products(
        term,
        gradient
            .into_iter()
            .zip(rhs)
            .flat_map(|(g, r)| [(g.re, r.im, false), (g.im, r.re, true)]),
    );
    numerator.assign(dot_real);
    let pressure_real = numerator.round_ratio(denominator, term)?;
    numerator.assign(dot_imaginary);
    let pressure = Complex64::new(pressure_real, numerator.round_ratio(denominator, term)?);

    // Norm * (1 + dt * rate) in the four-factor unit. Reuse the
    // pressure denominator norm * dt.
    term.assign(denominator);
    term.multiply(viscous_rate);
    denominator.assign(norm);
    denominator.shift_left(2 * FRACTION);
    denominator.add(term, false);

    let projection = if FRACTION == COMPACT_FRACTION {
        Some(ProjectionPrefixes {
            norm: norm.prefix(),
            dot_real: dot_real.prefix(),
            dot_imaginary: dot_imaginary.prefix(),
            denominator: denominator.prefix(),
        })
    } else {
        None
    };
    let damping = 1.0 + timestep * viscous_rate;
    let mut velocity = rhs;
    for ((coefficient, g), r) in velocity.iter_mut().zip(gradient).zip(rhs) {
        let [real, imaginary] = projection.map_or([None; 2], |prefixes| {
            prefixes.certify(r, g, (r - timestep * g * pressure) / damping)
        });
        if let Some(real) = real {
            coefficient.re = real;
        } else {
            // Subtract g * dot from rhs * norm before rounding either term.
            numerator.assign_scaled(norm, r.re);
            term.assign_scaled(dot_real, g.re);
            numerator.add(term, true);
            term.assign_scaled(dot_imaginary, g.im);
            numerator.add(term, false);
            coefficient.re = numerator.round_ratio(denominator, term)?;
        }

        if let Some(imaginary) = imaginary {
            coefficient.im = imaginary;
        } else {
            numerator.assign_scaled(norm, r.im);
            term.assign_scaled(dot_imaginary, g.re);
            numerator.add(term, true);
            term.assign_scaled(dot_real, g.im);
            numerator.add(term, true);
            coefficient.im = numerator.round_ratio(denominator, term)?;
        }

        if g == Complex64::new(0.0, 0.0) {
            // Preserve the ordinary zero signs on untouched axes.
            let zero_correction = g * pressure;
            if r.re == 0.0 {
                coefficient.re = r.re - zero_correction.re;
            }
            if r.im == 0.0 {
                coefficient.im = r.im - zero_correction.im;
            }
        }
    }
    Ok(StokesMode { velocity, pressure })
}

#[derive(Clone, Copy)]
struct LeadingWord {
    word: u64,
    shift: i32,
    negative: bool,
}

struct ProductBounds {
    lower: u128,
    upper: u128,
    shift: i32,
    negative: bool,
}

impl LeadingWord {
    fn product(self, factor: f64) -> ProductBounds {
        let (mantissa, shift, negative) = decode::<COMPACT_FRACTION>(factor);
        // The original magnitude is (word + tail) * 2^shift with
        // 0 <= tail < 1. Keep a closed interval in the product's unit.
        let lower = u128::from(self.word) * u128::from(mantissa);
        let upper = if lower == 0 {
            0
        } else {
            lower + u128::from(mantissa)
        };
        ProductBounds {
            lower,
            upper,
            shift: self.shift + exponent(shift),
            negative: self.negative ^ negative,
        }
    }
}

impl ProductBounds {
    fn at_scale(&self, shift: i32) -> Option<[u128; 2]> {
        if self.upper == 0 {
            return Some([0, 0]);
        }
        let distance = u32::try_from(shift - self.shift).ok()?;
        // The correction must be well below the leading product. A
        // nonzero leading product has at least 116 bits, and an aligned
        // correction here has at most 85 bits.
        if distance < 32 {
            return None;
        }
        let lower = self.lower.checked_shr(distance).unwrap_or(0);
        let upper = self.upper.checked_shr(distance).unwrap_or(0) + 1;
        Some([lower, upper])
    }
}

#[derive(Clone, Copy)]
struct ProjectionPrefixes {
    norm: LeadingWord,
    dot_real: LeadingWord,
    dot_imaginary: LeadingWord,
    denominator: LeadingWord,
}

impl ProjectionPrefixes {
    fn certify(self, rhs: Complex64, gradient: Complex64, estimate: Complex64) -> [Option<f64>; 2] {
        [
            self.component(
                rhs.re,
                [
                    (self.dot_real, -gradient.re),
                    (self.dot_imaginary, gradient.im),
                ],
                estimate.re,
            ),
            self.component(
                rhs.im,
                [
                    (self.dot_imaginary, -gradient.re),
                    (self.dot_real, -gradient.im),
                ],
                estimate.im,
            ),
        ]
    }

    fn component(
        self,
        rhs: f64,
        correction: [(LeadingWord, f64); 2],
        estimate: f64,
    ) -> Option<f64> {
        if rhs == 0.0 || !estimate.is_normal() {
            return None;
        }
        // Bound the exact projected numerator in units of its leading
        // rhs * norm product. That term also determines the final sign.
        let base = self.norm.product(rhs);
        let mut lower = base.lower;
        let mut upper = base.upper;
        for (prefix, factor) in correction {
            let product = prefix.product(factor);
            let [low, high] = product.at_scale(base.shift)?;
            if product.negative == base.negative {
                lower += low;
                upper += high;
            } else {
                lower = lower.checked_sub(high)?;
                upper = upper.checked_sub(low)?;
            }
        }

        let word = estimate.to_bits();
        let exponent_word = i32::try_from((word >> 52) & 0x7ff).expect("binary64 exponent field");
        let mut significand = word & FRACTION_MASK | HIDDEN_BIT;
        let unit = exponent_word - 1023 - 52;
        let shift = base.shift - self.denominator.shift + exponent(COMPACT_FRACTION) - unit;
        // The numerator bounds use at most 118 bits, and each midpoint
        // product at most 118. A short shift fits both in u128.
        if !(-4..=4).contains(&shift) {
            return None;
        }
        let lower = lower << (1 + shift.max(0));
        let upper = upper << (1 + shift.max(0));
        let divisor_shift = (-shift).max(0);
        let divisor = u128::from(self.denominator.word) << divisor_shift;
        let midpoint = 2 * u128::from(significand);
        let mut center = midpoint * divisor;
        // Try one adjacent significand when the interval lies entirely
        // past a midpoint. The denominator tail adds less than
        // 2^divisor_shift to the divisor.
        if lower > center + divisor + ((midpoint + 1) << divisor_shift) {
            significand += 1;
            center += 2 * divisor;
        } else if upper < center - divisor {
            significand -= 1;
            center -= 2 * divisor;
        }
        let midpoint = 2 * u128::from(significand);
        // Both rounding midpoints must strictly bracket the ratio even
        // at the extreme numerator and divisor bounds. At a power of
        // two the predecessor spacing changes, so use exact division.
        if significand > HIDDEN_BIT
            && significand < 2 * HIDDEN_BIT
            && lower > center - divisor + ((midpoint - 1) << divisor_shift)
            && upper < center + divisor
        {
            #[cfg(test)]
            tests::count_projection();
            return Some(f64::from_bits(
                (u64::from(base.negative) << 63)
                    | (word & !(SIGN_BIT | FRACTION_MASK))
                    | (significand - HIDDEN_BIT),
            ));
        }
        None
    }
}

fn decode<const FRACTION: usize>(word: f64) -> (u64, usize, bool) {
    let bits = word.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as usize;
    let mut significand = bits & FRACTION_MASK;
    if exponent != 0 {
        significand |= HIDDEN_BIT;
    }
    (
        significand,
        exponent.saturating_sub(1 + BINARY64_FRACTION - FRACTION),
        bits & SIGN_BIT != 0,
    )
}

// Only limbs in first..end are live, with each endpoint nonzero. Tracking
// that range also keeps sparse products and the division remainder cheap.
struct Integer<const N: usize, const FRACTION: usize> {
    words: [u64; N],
    first: usize,
    end: usize,
    negative: bool,
}

impl<const N: usize, const FRACTION: usize> Integer<N, FRACTION> {
    const ZERO: Self = Self {
        words: [0; N],
        first: 0,
        end: 0,
        negative: false,
    };

    fn clear(&mut self) {
        self.first = 0;
        self.end = 0;
        self.negative = false;
    }

    fn is_zero(&self) -> bool {
        self.end == 0
    }

    fn trim(&mut self) {
        while self.first < self.end && self.words[self.end - 1] == 0 {
            self.end -= 1;
        }
        if self.first == self.end {
            self.clear();
        } else {
            while self.words[self.first] == 0 {
                self.first += 1;
            }
        }
    }

    fn word(&self, index: usize) -> u64 {
        if (self.first..self.end).contains(&index) {
            self.words[index]
        } else {
            0
        }
    }

    fn bits(&self) -> usize {
        if self.is_zero() {
            0
        } else {
            self.end * WORD_BITS - self.words[self.end - 1].leading_zeros() as usize
        }
    }

    fn shifted_word(&self, index: usize, shift: usize) -> u64 {
        let Some(index) = index.checked_sub(shift / WORD_BITS) else {
            return 0;
        };
        let bits = shift % WORD_BITS;
        let low = self.word(index) << bits;
        if bits == 0 || index == 0 {
            low
        } else {
            low | self.word(index - 1) >> (WORD_BITS - bits)
        }
    }

    fn shift_left(&mut self, shift: usize) {
        if shift == 0 || self.is_zero() {
            return;
        }
        let offset = shift / WORD_BITS;
        let bits = shift % WORD_BITS;
        if bits == 0 {
            self.words
                .copy_within(self.first..self.end, self.first + offset);
            self.first += offset;
            self.end += offset;
            return;
        }
        let spill_shift = WORD_BITS - bits;
        let mut upper = self.words[self.end - 1];
        let carry = upper >> spill_shift;
        // Write high to low so every source limb is read before it moves.
        for source in (self.first..self.end - 1).rev() {
            let lower = self.words[source];
            self.words[source + offset + 1] = (upper << bits) | (lower >> spill_shift);
            upper = lower;
        }
        let low = upper << bits;
        self.words[self.first + offset] = low;
        self.first += offset + usize::from(low == 0);
        self.end += offset;
        if carry != 0 {
            self.words[self.end] = carry;
            self.end += 1;
        }
    }

    fn assign(&mut self, other: &Self) {
        self.first = other.first;
        self.end = other.end;
        self.negative = other.negative;
        self.words[self.first..self.end].copy_from_slice(&other.words[self.first..self.end]);
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "Each limb takes the low word at its position."
    )]
    fn set_small(&mut self, value: u128, shift: usize, negative: bool) {
        if value == 0 {
            self.clear();
            return;
        }
        let offset = shift / WORD_BITS;
        let bits = shift % WORD_BITS;
        let length = u128::BITS as usize - value.leading_zeros() as usize;
        let live = (bits + length).div_ceil(WORD_BITS);
        let shifted = value << bits;
        self.words[offset] = shifted as u64;
        if live > 1 {
            self.words[offset + 1] = (shifted >> WORD_BITS) as u64;
        }
        if live > 2 {
            self.words[offset + 2] = (value >> (2 * WORD_BITS - bits)) as u64;
        }
        self.first = offset + (bits + value.trailing_zeros() as usize) / WORD_BITS;
        self.end = offset + live;
        self.negative = negative;
    }

    fn set_product(&mut self, a: f64, b: f64) {
        let (a, a_shift, a_negative) = decode::<FRACTION>(a);
        let (b, b_shift, b_negative) = decode::<FRACTION>(b);
        self.set_small(
            u128::from(a) * u128::from(b),
            a_shift + b_shift,
            a_negative != b_negative,
        );
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "Each limb takes the low word at its position."
    )]
    fn assign_scaled(&mut self, other: &Self, factor: f64) {
        let (significand, shift, negative) = decode::<FRACTION>(factor);
        if significand == 0 || other.is_zero() {
            self.clear();
            return;
        }
        let offset = shift / WORD_BITS;
        let bits = shift % WORD_BITS;
        self.first = other.first + offset;
        self.end = other.end + offset;
        self.negative = other.negative ^ negative;
        let mut product_carry = 0;
        let mut shift_carry = 0;
        // Place each word at its destination while carrying the exact
        // product and its residual bit shift independently.
        for (word, output) in other.words[other.first..other.end]
            .iter()
            .zip(&mut self.words[self.first..self.end])
        {
            let product = u128::from(*word) * u128::from(significand) + product_carry;
            let limb = u128::from(product as u64) << bits;
            *output = limb as u64 | shift_carry;
            product_carry = product >> WORD_BITS;
            shift_carry = (limb >> WORD_BITS) as u64;
        }
        let tail = (product_carry << bits) | u128::from(shift_carry);
        if tail != 0 {
            self.words[self.end] = tail as u64;
            self.end += 1;
            let high = tail >> WORD_BITS;
            if high != 0 {
                self.words[self.end] = high as u64;
                self.end += 1;
            }
        }
        self.trim();
    }

    fn multiply(&mut self, factor: f64) {
        let (significand, shift, negative) = decode::<FRACTION>(factor);
        self.multiply_parts(significand, shift, negative);
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "Keep the high word as the carry."
    )]
    fn multiply_parts(&mut self, significand: u64, shift: usize, negative: bool) {
        if significand == 0 || self.is_zero() {
            self.clear();
            return;
        }
        let mut carry = 0;
        for limb in &mut self.words[self.first..self.end] {
            let product = u128::from(*limb) * u128::from(significand) + carry;
            *limb = product as u64;
            carry = product >> WORD_BITS;
        }
        if carry != 0 {
            self.words[self.end] = carry as u64;
            self.end += 1;
        }
        self.negative ^= negative;
        self.trim();
        self.shift_left(shift);
    }

    fn compare_shifted(&self, other: &Self, shift: usize) -> Ordering {
        if other.is_zero() {
            return self.bits().cmp(&0);
        }
        match self.bits().cmp(&(other.bits() + shift)) {
            Ordering::Equal => {
                let first = self.first.min(other.first + shift / WORD_BITS);
                (first..self.end).rev().map(|i| self.word(i)).cmp(
                    (first..self.end)
                        .rev()
                        .map(|i| other.shifted_word(i, shift)),
                )
            }
            order => order,
        }
    }

    fn add_product(&mut self, term: &mut Self, a: f64, b: f64, subtract: bool) {
        term.set_product(a, b);
        self.add(term, subtract);
    }

    fn sum_products(&mut self, term: &mut Self, products: impl Iterator<Item = (f64, f64, bool)>) {
        if FRACTION == COMPACT_FRACTION {
            self.sum_compact_products(products);
        } else {
            self.clear();
            for (a, b, subtract) in products {
                self.add_product(term, a, b, subtract);
            }
        }
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "Store the selected 64-bit limb."
    )]
    fn sum_compact_products(&mut self, products: impl Iterator<Item = (f64, f64, bool)>) {
        // Even the sum of the six product magnitudes has at most 301 bits.
        // Accumulating in two's complement therefore keeps every signed
        // intermediate and avoids comparing magnitudes before subtraction.
        const SUM_LIMBS: usize = (301_usize + 1).div_ceil(WORD_BITS);
        let words = &mut self.words[..SUM_LIMBS];
        words.fill(0);
        for (left, right, subtract) in products {
            let (left, left_shift, left_negative) = decode::<FRACTION>(left);
            let (right, right_shift, right_negative) = decode::<FRACTION>(right);
            let value = u128::from(left) * u128::from(right);
            if value == 0 {
                continue;
            }
            let shift = left_shift + right_shift;
            let bits = shift % WORD_BITS;
            let shifted = value << bits;
            let high = if bits == 0 {
                0
            } else {
                value >> (2 * WORD_BITS - bits)
            };
            let digits = [shifted as u64, (shifted >> WORD_BITS) as u64, high as u64];
            let row = &mut words[shift / WORD_BITS..];
            let width = digits.len().min(row.len());
            let (product, extension) = row.split_at_mut(width);
            let negative = left_negative ^ right_negative ^ subtract;
            let mask = if negative { u64::MAX } else { 0 };
            let mut carry = negative;
            for (word, digit) in product.iter_mut().zip(digits) {
                (*word, carry) = word.carrying_add(digit ^ mask, carry);
            }
            for word in extension {
                if carry == negative {
                    break;
                }
                (*word, carry) = word.carrying_add(mask, carry);
            }
        }
        self.first = 0;
        self.end = SUM_LIMBS;
        self.negative = words[SUM_LIMBS - 1] & SIGN_BIT != 0;
        if self.negative {
            let mut carry = true;
            for word in words {
                (*word, carry) = (!*word).carrying_add(0, carry);
            }
        }
        self.trim();
    }

    fn add(&mut self, other: &Self, subtract: bool) {
        if other.is_zero() {
            return;
        }
        let negative = other.negative ^ subtract;
        if self.is_zero() {
            self.assign(other);
            self.negative = negative;
        } else if self.negative == negative {
            self.add_magnitude(other);
        } else {
            match self.compare_shifted(other, 0) {
                Ordering::Less => {
                    self.subtract_magnitude(other, 0, true);
                    self.negative = negative;
                }
                Ordering::Equal => self.clear(),
                Ordering::Greater => self.subtract_magnitude(other, 0, false),
            }
        }
    }

    fn add_magnitude(&mut self, other: &Self) {
        let first = self.first.min(other.first);
        let end = self.end.max(other.end);
        let mut carry = false;
        for i in first..end {
            let (sum, overflow) = self.word(i).carrying_add(other.word(i), carry);
            self.words[i] = sum;
            carry = overflow;
        }
        self.first = first;
        self.end = end;
        if carry {
            self.words[end] = 1;
            self.end += 1;
        }
        self.trim();
    }

    fn subtract_magnitude(&mut self, other: &Self, shift: usize, reverse: bool) {
        let first = self.first.min(other.first + shift / WORD_BITS);
        // Reverse subtraction only occurs between unshifted magnitudes.
        let end = if reverse { other.end } else { self.end };
        let mut borrow = false;
        for i in first..end {
            let a = self.word(i);
            let b = other.shifted_word(i, shift);
            let (left, right) = if reverse { (b, a) } else { (a, b) };
            let (difference, underflow) = left.borrowing_sub(right, borrow);
            self.words[i] = difference;
            borrow = underflow;
        }
        debug_assert!(!borrow);
        self.first = first;
        self.end = end;
        self.trim();
    }

    fn rounds_positive_finite(&self, fraction: usize) -> bool {
        if self.is_zero() {
            return false;
        }
        let bits = self.bits();
        match exponent(bits - 1) - exponent(fraction) {
            ..LOWEST_TIE => false,
            LOWEST_TIE => {
                // A tie at half the smallest subnormal rounds to zero.
                self.end != self.first + 1 || !self.words[self.first].is_power_of_two()
            }
            HIGHEST_EXPONENT => {
                // The overflow midpoint's 54 leading bits are all ones,
                // and nearest-even maps the midpoint itself to infinity.
                let shift = bits - 54;
                let index = shift / WORD_BITS;
                let shift = shift % WORD_BITS;
                let mut leading = self.word(index) >> shift;
                if shift != 0 {
                    leading |= self.word(index + 1) << (WORD_BITS - shift);
                }
                leading != (1 << 54) - 1
            }
            OVERFLOW_EXPONENT.. => false,
            _ => true,
        }
    }

    fn round_ratio(
        &mut self,
        denominator: &Self,
        term: &mut Self,
    ) -> Result<f64, BackwardEulerError> {
        if self.is_zero() {
            return Ok(0.0);
        }
        let sign = if self.negative { SIGN_BIT } else { 0 };
        let difference = exponent(self.bits()) - exponent(denominator.bits());
        let alignment = difference.unsigned_abs() as usize;
        let cmp = if difference < 0 {
            denominator.compare_shifted(self, alignment).reverse()
        } else {
            self.compare_shifted(denominator, alignment)
        };

        // Each output numerator has one fewer binary64 factor than its
        // denominator, so the integer ratio carries the inverse limb unit.
        let mut top = difference + exponent(FRACTION) - i32::from(cmp == Ordering::Less);
        if top > HIGHEST_EXPONENT {
            return Err(BackwardEulerError::Solution);
        }
        if top < LOWEST_TIE {
            return Ok(f64::from_bits(sign));
        }
        let unit = (top - 52).max(LOWEST_UNIT);
        // In the compact range let R and G be the maxima of the absolute
        // rhs and gradient words. Pressure is bounded by 6R/(dt*G)
        // (< 2^164) and velocity by 13R (< 2^37), so the rounding
        // unit is at most 2^(163-52), below the scaling limit 2^116.
        let shift = usize::try_from(exponent(FRACTION) - unit).expect("positive scaling");
        let mut count = self.round_scaled_ratio(denominator, shift, term);

        // At the subnormal unit the count also encodes the first normal
        // binade, including a carry into the next exponent.
        if unit == LOWEST_UNIT {
            return Ok(f64::from_bits(sign | count));
        }
        if count == HIDDEN_BIT << 1 {
            top += 1;
            count >>= 1;
        }
        if top > HIGHEST_EXPONENT {
            return Err(BackwardEulerError::Solution);
        }
        let biased = u64::try_from(top + HIGHEST_EXPONENT).expect("normal exponent");
        Ok(f64::from_bits(sign | biased << 52 | (count - HIDDEN_BIT)))
    }

    fn round_scaled_ratio(&mut self, denominator: &Self, scale: usize, term: &mut Self) -> u64 {
        // Truncate both scaled operands at the same bit. The denominator
        // prefix d has at most 64 bits, and the numerator prefix n has
        // at most 117 bits since the scaled ratio is below 2^53.
        let shift = denominator.bits().saturating_sub(WORD_BITS);
        let d = denominator.words_above(shift);
        let n = if shift >= scale {
            self.words_above(shift - scale)
        } else {
            self.words_above(0) << (scale - shift)
        };
        let quotient = n / d;
        let twice_remainder = 2 * (n - quotient * d);
        let estimate = u64::try_from(quotient).expect("bounded quotient estimate");
        if shift == 0 {
            // The prefixes include both operands in full.
            #[cfg(test)]
            tests::count_prefix_rounding();
            return round_above_midpoint(estimate, twice_remainder.cmp(&d));
        }

        // With discarded bits, d >= 2^63. The exact ratio lies strictly
        // between q - 1/2 and q + 1 for q = n/d. Indeed n/(d+1) >=
        // q*d/(d+1) > q - 1/2 and (n+1)/d <= q + 1. The midpoint
        // comparison has the sign of 2r - d + 2a - (2q + 1)b, where
        // r = n % d and the discarded tails a,b are in [0,1).
        if twice_remainder + 2 <= d {
            #[cfg(test)]
            tests::count_prefix_rounding();
            return estimate;
        }
        if twice_remainder > d + 2 * quotient {
            #[cfg(test)]
            tests::count_prefix_rounding();
            return estimate + 1;
        }

        self.shift_left(scale);
        let quotient = self.divide_with_estimate(denominator, term, estimate);
        round_above_midpoint(quotient, denominator.compare_shifted(self, 1).reverse())
    }

    fn words_above(&self, shift: usize) -> u128 {
        let index = shift / WORD_BITS;
        let offset = shift % WORD_BITS;
        let pair = u128::from(self.word(index)) | (u128::from(self.word(index + 1)) << WORD_BITS);
        if offset == 0 {
            pair
        } else {
            (pair >> offset) | (u128::from(self.word(index + 2)) << (2 * WORD_BITS - offset))
        }
    }

    fn prefix(&self) -> LeadingWord {
        let shift = exponent(self.bits()) - exponent(WORD_BITS);
        let discard = usize::try_from(shift.max(0)).expect("nonnegative prefix discard");
        let word = self.words_above(discard) << (-shift).max(0);
        LeadingWord {
            word: u64::try_from(word).expect("leading word"),
            shift,
            negative: self.negative,
        }
    }

    // Subtract a trial product only after proving it is at most the
    // numerator. A remainder below the denominator certifies the quotient.
    // Otherwise binary division completes the exact remaining work.
    fn divide_with_estimate(
        &mut self,
        denominator: &Self,
        term: &mut Self,
        mut quotient: u64,
    ) -> u64 {
        if quotient > HIDDEN_BIT << 1 {
            return self.divide_binary(denominator);
        }
        term.assign(denominator);
        term.multiply_parts(quotient, 0, false);
        if self.compare_shifted(term, 0) == Ordering::Less {
            term.subtract_magnitude(denominator, 0, false);
            quotient -= 1;
            if self.compare_shifted(term, 0) == Ordering::Less {
                return self.divide_binary(denominator);
            }
        }
        self.subtract_magnitude(term, 0, false);
        if self.compare_shifted(denominator, 0) == Ordering::Less {
            #[cfg(test)]
            tests::count_estimated_division();
            quotient
        } else {
            quotient + self.divide_binary(denominator)
        }
    }

    // The shifted denominator is read in place.
    fn divide_binary(&mut self, denominator: &Self) -> u64 {
        #[cfg(test)]
        tests::count_binary_division();
        let shift = self.bits().saturating_sub(denominator.bits());
        debug_assert!(shift <= 53);
        let mut quotient = 0;
        for bit in (0..=shift).rev() {
            if self.compare_shifted(denominator, bit) != Ordering::Less {
                self.subtract_magnitude(denominator, bit, false);
                quotient |= 1 << bit;
            }
        }
        quotient
    }
}

fn round_above_midpoint(quotient: u64, remainder_to_half: Ordering) -> u64 {
    quotient
        + u64::from(
            remainder_to_half == Ordering::Greater
                || (remainder_to_half == Ordering::Equal && quotient & 1 != 0),
        )
}

fn exponent(bits: usize) -> i32 {
    i32::try_from(bits).expect("bounded binary64 exponent")
}

#[cfg(test)]
mod tests {
    extern crate std;

    use core::{cell::Cell, mem::size_of};

    use super::{
        BINARY64_FRACTION, BackwardEulerError, COMPACT_FRACTION, COMPACT_LIMBS, COMPACT_MAX,
        COMPACT_MIN, ExactPlan, LIMBS, LeadingWord, ProjectionPrefixes, SIGN_BIT, WORD_BITS,
        Workspace, compact_admits, evaluate,
    };

    type Integer = super::Integer<LIMBS, BINARY64_FRACTION>;

    std::thread_local! {
        static DIVISIONS: Cell<(usize, usize, usize)> = const { Cell::new((0, 0, 0)) };
        static COMPACT_EVALUATIONS: Cell<usize> = const { Cell::new(0) };
        static CERTIFIED_VELOCITIES: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) fn count_compact() {
        COMPACT_EVALUATIONS.with(|count| count.set(count.get() + 1));
    }

    pub(super) fn count_projection() {
        CERTIFIED_VELOCITIES.with(|count| count.set(count.get() + 1));
    }

    pub(super) fn count_prefix_rounding() {
        DIVISIONS.with(|counts| {
            let (prefix, estimated, binary) = counts.get();
            counts.set((prefix + 1, estimated, binary));
        });
    }

    pub(super) fn count_estimated_division() {
        DIVISIONS.with(|counts| {
            let (prefix, estimated, binary) = counts.get();
            counts.set((prefix, estimated + 1, binary));
        });
    }

    pub(super) fn count_binary_division() {
        DIVISIONS.with(|counts| {
            let (prefix, estimated, binary) = counts.get();
            counts.set((prefix, estimated, binary + 1));
        });
    }

    fn rounded(
        magnitude: u128,
        divisor_shift: usize,
        negative: bool,
    ) -> Result<u64, BackwardEulerError> {
        let mut numerator = Integer::ZERO;
        let mut denominator = Integer::ZERO;
        numerator.set_small(magnitude, 0, negative);
        let mut term = Integer::ZERO;
        denominator.set_small(1, divisor_shift, false);
        numerator
            .round_ratio(&denominator, &mut term)
            .map(f64::to_bits)
    }

    #[test]
    fn placing_and_shifting_products_preserve_the_live_limbs() {
        let mut direct = Integer::ZERO;
        let mut shifted = Integer::ZERO;
        for shift in [0, 1, 63, 64, 65, 127, 128, 8321, LIMBS * WORD_BITS - 128] {
            for value in [0, 1, 1 << 63, 1 << 64, 1 << 127, (1 << 127) | 5, u128::MAX] {
                direct.set_small(value, shift, true);
                shifted.set_small(value, shift / 2, true);
                shifted.shift_left(shift - shift / 2);
                let mut expected = [0_u64; LIMBS];
                for bit in 0..u128::BITS as usize {
                    if value & (1_u128 << bit) != 0 {
                        let position = shift + bit;
                        expected[position / WORD_BITS] |= 1 << (position % WORD_BITS);
                    }
                }
                for integer in [&direct, &shifted] {
                    assert_eq!(integer.negative, value != 0);
                    assert_eq!(
                        integer.first,
                        expected.iter().position(|&limb| limb != 0).unwrap_or(0)
                    );
                    assert_eq!(
                        integer.end,
                        expected
                            .iter()
                            .rposition(|&limb| limb != 0)
                            .map_or(0, |index| index + 1)
                    );
                    for (index, limb) in expected.into_iter().enumerate() {
                        assert_eq!(integer.word(index), limb, "{value:#x} << {shift}");
                    }
                }
            }
        }
    }

    #[test]
    fn rounds_ties_even_through_zero_and_the_normal_binades() {
        assert_eq!(rounded(1, 2150, true), Ok(SIGN_BIT));
        assert_eq!(rounded(1, 2149, true), Ok(SIGN_BIT));
        assert_eq!(rounded(3, 2149, true), Ok(SIGN_BIT | 2));
        assert_eq!(rounded(1, 2148, false), Ok(1));
        assert_eq!(rounded((1 << 53) - 1, 2149, false), Ok(1 << 52));
        assert_eq!(rounded((1 << 53) + 1, 1127, false), Ok(1.0_f64.to_bits()));
        assert_eq!(
            rounded((1 << 53) + 3, 1127, false),
            Ok(1.0_f64.to_bits() + 2)
        );
        assert_eq!(rounded((1 << 54) - 1, 1127, false), Ok(2.0_f64.to_bits()));
    }

    #[test]
    fn rounds_up_to_max_and_rejects_the_overflow_midpoint() {
        assert_eq!(rounded((1 << 55) - 3, 105, false), Ok(f64::MAX.to_bits()));
        assert_eq!(rounded((1 << 55) - 3, 105, true), Ok((-f64::MAX).to_bits()));
        assert_eq!(
            rounded((1 << 54) - 1, 104, false),
            Err(BackwardEulerError::Solution)
        );
    }

    #[test]
    fn compact_exact_words_match_wide_at_the_admission_boundaries() {
        use crate::Complex64 as C;

        let lo = f64::from_bits(COMPACT_MIN);
        let hi = f64::from_bits(COMPACT_MAX - 1);
        let zero = C::new(-0.0, 0.0);
        let cases = [
            (
                [C::new(lo, -lo), zero, zero],
                [C::new(hi, hi), C::new(-hi, lo), zero],
                lo,
                hi,
            ),
            (
                [C::new(hi, hi), C::new(hi, -hi), C::new(lo, 0.0)],
                [C::new(hi, -hi), C::new(-hi, hi), C::new(0.0, lo)],
                hi,
                hi,
            ),
            (
                [C::new(hi, lo), C::new(lo, hi), C::new(lo, -lo)],
                [C::new(lo, hi), C::new(-lo, hi), C::new(lo, -hi)],
                lo,
                lo,
            ),
        ];
        for (gradient, rhs, timestep, rate) in cases {
            assert!(compact_admits(&gradient, &rhs, timestep, rate));
            let compact =
                evaluate::<COMPACT_LIMBS, COMPACT_FRACTION>(gradient, rhs, timestep, rate);
            let wide = evaluate::<LIMBS, BINARY64_FRACTION>(gradient, rhs, timestep, rate);
            assert_eq!(mode_words(compact.unwrap()), mode_words(wide.unwrap()));
        }
        let (gradient, rhs, timestep, rate) = cases[0];
        for outside in [f64::from_bits(COMPACT_MIN - 1), f64::from_bits(COMPACT_MAX)] {
            assert!(!compact_admits(&gradient, &rhs, timestep, outside));
            assert!(!compact_admits(
                &[C::new(-outside, 0.0); 3],
                &rhs,
                timestep,
                rate
            ));
        }
        assert!(
            size_of::<Workspace<COMPACT_LIMBS, COMPACT_FRACTION>>()
                < size_of::<Workspace<LIMBS, BINARY64_FRACTION>>()
        );
    }

    fn mode_words(mode: crate::StokesMode) -> [[u64; 2]; 4] {
        let [x, y, z] = mode.velocity;
        [x, y, z, mode.pressure].map(|word| [word.re.to_bits(), word.im.to_bits()])
    }

    #[test]
    fn scaled_products_match_multiply_and_shift_across_limb_boundaries() {
        let mut other = Integer::ZERO;
        let mut direct = Integer::ZERO;
        let mut reference = Integer::ZERO;
        for shift in [0, 63, 64, 127, 1023, 5250] {
            for value in [0, 1 << 63, (1 << 127) | 1, u128::MAX] {
                other.set_small(value, shift, true);
                for factor in [0.0, -0.0, f64::from_bits(1), -1.75, f64::MAX] {
                    direct.assign_scaled(&other, factor);
                    reference.assign(&other);
                    reference.multiply(factor);
                    assert_eq!(direct.negative, reference.negative);
                    assert_eq!(
                        direct.compare_shifted(&reference, 0),
                        core::cmp::Ordering::Equal
                    );
                }
            }
        }
    }

    #[test]
    fn velocity_rounding_certificate_requires_strict_midpoint_bounds() {
        let norm = LeadingWord {
            word: 1 << 63,
            shift: 2 * 116 - 63,
            negative: false,
        };
        let zero = LeadingWord {
            word: 0,
            shift: 0,
            negative: false,
        };
        let mut prefixes = ProjectionPrefixes {
            norm,
            dot_real: zero,
            dot_imaginary: zero,
            denominator: LeadingWord {
                shift: 4 * 116 - 63,
                ..norm
            },
        };
        let correction = [(zero, 0.0); 2];
        let rhs = 1.5_f64;
        assert_eq!(
            prefixes.component(rhs, correction, rhs.next_up()),
            Some(rhs)
        );
        assert_eq!(prefixes.component(-rhs, correction, rhs), Some(-rhs));
        assert_eq!(
            prefixes.component(rhs, correction, rhs.next_up().next_up()),
            None
        );
        assert_eq!(prefixes.component(1.0, correction, 1.0), None);
        assert_eq!(
            prefixes.component(rhs, [(norm, -rhs), (zero, 0.0)], rhs),
            None
        );

        // The ratio 1 - 2^-54 is the midpoint below 1.0.
        prefixes.norm.word = u64::MAX - ((1 << 10) - 1);
        prefixes.norm.shift -= 1;
        assert_eq!(
            prefixes.component(1.0, correction, 1.0_f64.next_down()),
            None
        );
    }

    #[test]
    fn trial_division_corrects_estimates_or_uses_the_exact_fallback() {
        let denominator_value = (1_u128 << 64) + 3;
        let quotient = (1_u64 << 52) + 51;
        let remainder_value = denominator_value / 2;
        let numerator_value = u128::from(quotient) * denominator_value + remainder_value;
        for shift in [0, 1, 63, 64, 8331] {
            let mut denominator = Integer::ZERO;
            let mut remainder = Integer::ZERO;
            let mut term = Integer::ZERO;
            denominator.set_small(denominator_value, shift, false);
            remainder.set_small(remainder_value, shift, true);
            for (estimate, counts) in [
                (quotient, (0, 1, 0)),
                (quotient + 1, (0, 1, 0)),
                (quotient + 2, (0, 0, 1)),
                (quotient - 1, (0, 0, 1)),
                (u64::MAX, (0, 0, 1)),
            ] {
                let mut numerator = Integer::ZERO;
                numerator.set_small(numerator_value, shift, true);
                DIVISIONS.with(|counter| counter.set((0, 0, 0)));
                assert_eq!(
                    numerator.divide_with_estimate(&denominator, &mut term, estimate),
                    quotient
                );
                assert_eq!(
                    numerator.compare_shifted(&remainder, 0),
                    core::cmp::Ordering::Equal
                );
                assert!(numerator.negative);
                assert_eq!(DIVISIONS.with(Cell::get), counts);
            }
        }
    }

    #[test]
    fn leading_words_can_overestimate_by_one_at_a_limb_boundary() {
        let denominator_value = (1_u128 << 64) + 1;
        let quotient = 1_u64 << 52;
        let numerator_value = u128::from(quotient) * denominator_value - 1;
        let mut denominator = Integer::ZERO;
        let mut numerator = Integer::ZERO;
        let mut remainder = Integer::ZERO;
        let mut term = Integer::ZERO;
        denominator.set_small(denominator_value, 63, false);
        numerator.set_small(numerator_value, 63, false);
        remainder.set_small(denominator_value - 1, 63, false);
        DIVISIONS.with(|counter| counter.set((0, 0, 0)));
        let shift = denominator.bits() - 64;
        let estimate = numerator.words_above(shift) / denominator.words_above(shift);
        assert_eq!(estimate, u128::from(quotient));
        assert_eq!(
            numerator.divide_with_estimate(&denominator, &mut term, quotient),
            quotient - 1
        );
        assert_eq!(
            numerator.compare_shifted(&remainder, 0),
            core::cmp::Ordering::Equal
        );
        assert_eq!(DIVISIONS.with(Cell::get), (0, 1, 0));
    }

    #[test]
    fn a_midpoint_hidden_in_discarded_limbs_uses_the_exact_remainder() {
        let denominator_value = (1_u128 << 66) + 2;
        let mut denominator = Integer::ZERO;
        let mut term = Integer::ZERO;
        denominator.set_small(denominator_value, 63, false);
        for quotient in [1_u64 << 52, (1_u64 << 52) + 1] {
            let midpoint = u128::from(quotient) * denominator_value + denominator_value / 2;
            for (numerator_value, expected) in [
                (midpoint - 1, quotient),
                (midpoint, quotient + (quotient & 1)),
                (midpoint + 1, quotient + 1),
            ] {
                let mut numerator = Integer::ZERO;
                numerator.set_small(numerator_value, 63, false);
                DIVISIONS.with(|counter| counter.set((0, 0, 0)));
                assert_eq!(
                    numerator.round_scaled_ratio(&denominator, 0, &mut term),
                    expected
                );
                assert_eq!(DIVISIONS.with(Cell::get), (0, 1, 0));
            }
        }
    }

    fn transverse_gradient(
        coordinate: [u32; 3],
        inverse: [f64; 3],
        side: u32,
    ) -> [crate::Complex64; 3] {
        use crate::Complex64;
        use core::f64::consts::TAU;

        core::array::from_fn(|axis| {
            let mode = coordinate[axis];
            if mode == 0 {
                return Complex64::new(0.0, 0.0);
            }
            if mode == side / 2 {
                return Complex64::new(-2.0 * inverse[axis], 0.0);
            }
            let signed = if mode < side / 2 {
                f64::from(mode)
            } else {
                -f64::from(side - mode)
            };
            let phase = TAU * (signed / f64::from(side));
            Complex64::new(
                -2.0 * (phase / 2.0).sin().powi(2) * inverse[axis],
                phase.sin() * inverse[axis],
            )
        })
    }

    #[test]
    fn dense_transverse_modes_use_verified_quotients_without_binary_division() {
        use crate::{Complex64, StaggeredMode, solve_backward_euler_mode_with_admission};
        use core::{cmp::Ordering, f64::consts::PI};

        const SIDE: u32 = 32;
        let inverse = [3.0, 5.0, 7.0].map(|length| 1.0 / (length / f64::from(SIDE)));
        let viscous_rate = |coordinate: [u32; 3]| {
            (0..3)
                .map(|axis| {
                    let distance = coordinate[axis].min(SIDE - coordinate[axis]);
                    let angle = PI * (f64::from(distance) / f64::from(SIDE));
                    4.0 * (0.03125 * inverse[axis] * inverse[axis]) * angle.sin().powi(2)
                })
                .sum()
        };
        let mut exact = 0;
        let mut compact_admissions = 0;
        let mut representatives = std::vec::Vec::new();
        DIVISIONS.with(|counter| counter.set((0, 0, 0)));
        COMPACT_EVALUATIONS.with(|counter| counter.set(0));
        CERTIFIED_VELOCITIES.with(|counter| counter.set(0));
        for cell in 1..SIDE.pow(3) {
            let coordinate = [cell % SIDE, cell / SIDE % SIDE, cell / SIDE.pow(2)];
            let gradient = transverse_gradient(coordinate, inverse, SIDE);
            let opposite = coordinate.map(|k| (SIDE - k) % SIDE);
            let conjugate = opposite[0] + SIDE * (opposite[1] + SIDE * opposite[2]);
            let seed = cell.min(conjugate);
            let phase = match cell.cmp(&conjugate) {
                Ordering::Less => 1.0,
                Ordering::Equal => 0.0,
                Ordering::Greater => -1.0,
            };
            let first_amplitude = Complex64::new(
                f64::from(1 + seed % 17) / 16.0,
                phase * f64::from(1 + seed % 23) / 32.0,
            );
            let second_amplitude = Complex64::new(
                f64::from(1 + seed % 31) / 32.0,
                -phase * f64::from(1 + seed % 13) / 16.0,
            );
            // The conjugated gradient dotted into this velocity cancels
            // algebraically, so the ordinary pressure sum is ill conditioned.
            let [x, y, z] = gradient.map(|g| g.conj());
            let rhs = [
                y * first_amplitude,
                z * second_amplitude - x * first_amplitude,
                -y * second_amplitude,
            ];
            let rate = viscous_rate(coordinate);
            let mode = StaggeredMode::NonMean {
                gradient,
                viscous_rate: rate,
            };
            let before = exact;
            let solved = solve_backward_euler_mode_with_admission::<BackwardEulerError>(
                mode,
                rhs,
                0.125,
                |words| {
                    assert!(words <= ExactPlan::Wide.workspace_values());
                    exact += 1;
                    compact_admissions +=
                        usize::from(words == ExactPlan::Compact.workspace_values());
                    Ok(())
                },
            )
            .unwrap();
            if exact > before && cell.is_multiple_of(113) {
                representatives.push((cell, gradient, rhs, rate, solved));
            }
        }
        let (prefix, estimated, binary) = DIVISIONS.with(Cell::get);
        let compact = COMPACT_EVALUATIONS.with(Cell::get);
        let certified = CERTIFIED_VELOCITIES.with(Cell::get);
        assert!(exact >= 31_000, "{exact} exact modes");
        assert!(compact >= 30_000, "{compact} compact exact modes");
        assert_eq!(compact, compact_admissions);
        assert!(certified >= 150_000, "{certified} certified velocities");
        assert!(
            prefix + certified >= 220_000,
            "{prefix} prefix-certified quotients"
        );
        assert!(estimated <= 1024, "{estimated} full-width remainders");
        assert_eq!(binary, 0);
        std::println!(
            "{exact} exact modes ({compact} compact), {certified} certified velocities, {prefix} prefix-certified quotients, {estimated} verified remainders, {binary} binary divisions"
        );
        let sample_count = representatives.len();
        assert!(sample_count >= 250);
        for (cell, gradient, rhs, rate, solved) in representatives {
            let wide = evaluate::<LIMBS, BINARY64_FRACTION>(gradient, rhs, 0.125, rate).unwrap();
            assert_eq!(mode_words(solved), mode_words(wide), "dense mode {cell}");
        }
        std::println!("{sample_count} dense exact modes match the wide evaluator bit for bit");
    }

    #[test]
    fn denominator_admission_compares_exact_overflow_and_underflow_midpoints() {
        let mut denominator = Integer::ZERO;
        let fraction = 3 * BINARY64_FRACTION;
        denominator.set_small(1, fraction - 1075, false);
        assert!(!denominator.rounds_positive_finite(fraction));
        denominator.set_small(3, fraction - 1076, false);
        assert!(denominator.rounds_positive_finite(fraction));
        denominator.set_small((1 << 55) - 3, fraction + 969, false);
        assert!(denominator.rounds_positive_finite(fraction));
        denominator.set_small((1 << 54) - 1, fraction + 970, false);
        assert!(!denominator.rounds_positive_finite(fraction));
    }
}
