//! Integer kernel for the sparse two's-complement window. One digit is 64 bits.
//! The stored interval omits low zeros and high sign words.

/// The magnitude of a finite binary64 is `significand * 2^exponent`.
#[inline]
pub(super) fn unpack(bits: u64) -> (u64, i32) {
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & 0x000f_ffff_ffff_ffff;
    if exp == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exp - 1075)
    }
}

#[inline]
fn digit(x: u64, y: u64, carry: bool, subtract: bool) -> (u64, bool) {
    if subtract {
        let (low, first) = x.overflowing_sub(y);
        let (word, second) = low.overflowing_sub(carry as u64);
        (word, first || second)
    } else {
        let (low, first) = x.overflowing_add(y);
        let (word, second) = low.overflowing_add(carry as u64);
        (word, first || second)
    }
}

/// Add or subtract the sign-extended `src` at the low end of `dst`.
/// Both slices start at the same weight. Return the final carry or borrow.
#[inline]
pub(super) fn accumulate(dst: &mut [u64], src: &[u64], fill: u64, subtract: bool) -> bool {
    let mut carry = false;
    let mut i = 0;
    while i < dst.len() {
        let term = if i < src.len() {
            src[i]
        } else if fill == 0 && !carry {
            break;
        } else {
            fill
        };
        (dst[i], carry) = digit(dst[i], term, carry, subtract);
        i += 1;
    }
    carry
}

/// The first word beyond the active interval and its infinite sign extension.
#[inline]
pub(super) fn extend(left: u64, right: u64, carry: bool, subtract: bool) -> (u64, u64) {
    let (word, _) = digit(left, right, carry, subtract);
    let nonnegative = if subtract {
        (left == right && !carry) || (left == 0 && right != 0)
    } else {
        (left == 0 && right == 0) || (left != right && carry)
    };
    (word, if nonnegative { 0 } else { u64::MAX })
}

/// Shift up to four limbs left by less than a word. Return the nonzero span.
#[inline]
pub(super) fn shift(src: &[u64], bits: u32) -> ([u64; 5], usize) {
    let mut words = [0; 5];
    let mut carry = 0;
    let mut len = 0;
    while len < src.len() {
        let wide = (u128::from(src[len]) << bits) | carry;
        words[len] = wide as u64;
        carry = wide >> 64;
        len += 1;
    }
    words[len] = carry as u64;
    (words, used(&words, len + 1))
}

#[inline]
fn used(words: &[u64; 5], mut len: usize) -> usize {
    while len > 0 && words[len - 1] == 0 {
        len -= 1;
    }
    len
}

pub(super) const EXACT_WORDS: usize = 136;
type Storage = [u64; EXACT_WORDS];

/// Inclusive active interval, with zeros below it and sign extension above.
/// All stored words outside it are zero. Word 135 is the overflow guard.
#[derive(Debug, Clone, Copy)]
pub(super) struct Window {
    pub(super) lo: u16,
    pub(super) hi: u16,
    pub(super) sign_ext: u64,
}

pub(super) const EMPTY: Window = Window {
    lo: EXACT_WORDS as u16,
    hi: 0,
    sign_ext: 0,
};

#[inline]
fn widen(words: &mut Storage, mut end: usize, target: usize) {
    while end < target {
        words[end] = u64::MAX;
        end += 1;
    }
}

#[inline]
fn first_used(words: &Storage, mut lo: usize, hi: usize) -> usize {
    while lo < hi && words[lo] == 0 {
        lo += 1;
    }
    lo
}

#[inline]
fn last_used(words: &mut Storage, lo: usize, mut hi: usize, sign: u64) -> usize {
    while lo < hi && words[hi] == sign {
        words[hi] = 0;
        hi -= 1;
    }
    hi
}

/// The sign digit is present while scanning from below. In particular, -B^k
/// has a nonzero low word at k, independent of the previous active interval.
#[inline]
fn close(words: &mut Storage, lo: usize, top: usize, extra: u64, sign: u64) -> Window {
    words[top] = extra;
    let lo = first_used(words, lo, top);
    if words[lo] == 0 {
        EMPTY
    } else {
        let hi = last_used(words, lo, top, sign);
        Window {
            lo: lo as u16,
            hi: hi as u16,
            sign_ext: sign,
        }
    }
}

/// Update the active interval with a nonempty, aligned source ending below
/// the guard word. An active guard word signals overflow to the caller.
#[inline]
pub(super) fn update(
    words: &mut Storage,
    window: Window,
    start: usize,
    source: &[u64],
    fill: u64,
    subtract: bool,
) -> Window {
    let old_end = window.hi as usize + 1;
    let end = start + source.len();
    let top = if end > old_end { end } else { old_end };
    let old_lo = window.lo as usize;
    let lo = if start < old_lo { start } else { old_lo };
    if window.sign_ext != 0 {
        widen(words, old_end, top);
    }
    let carry = accumulate(&mut words[start..top], source, fill, subtract);
    let (extra, sign) = extend(window.sign_ext, fill, carry, subtract);
    close(words, lo, top, extra, sign)
}

impl Window {
    pub(super) fn is_empty(self) -> bool {
        self.lo > self.hi
    }
}

/// Word containing the units bit. Four binary64 factors leave 56 low bits
/// and 192 high bits before the overflow guard at word 135.
pub(super) const ZERO_WORD: usize = 68;

/// Add a finite binary64 word. Its significand occupies at most two words
/// and always lies strictly inside the window.
#[inline]
pub(super) fn add_bits(words: &mut Storage, window: Window, bits: u64) -> Window {
    let (m, e) = unpack(bits);
    if m == 0 {
        return window;
    }
    let bit = (e + 64 * ZERO_WORD as i32) as usize;
    let (data, len) = shift(&[m], (bit % 64) as u32);
    update(words, window, bit / 64, &data[..len], 0, bits >> 63 != 0)
}

/// Copying an entire nonempty partial sum into an empty one avoids a scan.
#[inline]
pub(super) fn merge(
    words: &mut Storage,
    window: Window,
    other: &Storage,
    rhs: Window,
    subtract: bool,
) -> Window {
    if rhs.is_empty() {
        return window;
    }
    if !subtract && window.is_empty() {
        *words = *other;
        return rhs;
    }
    let start = rhs.lo as usize;
    let end = rhs.hi as usize + 1;
    update(
        words,
        window,
        start,
        &other[start..end],
        rhs.sign_ext,
        subtract,
    )
}

/// A face average halves the exact product before insertion.
pub(super) enum Weight {
    Full,
    Half,
}

/// Little-endian unsigned magnitude times a signed power of two.
/// Two binary64 factors take at most 106 bits. One more word takes at most 170.
pub(super) struct Product<const N: usize> {
    pub(super) limbs: [u64; N],
    pub(super) exponent: i32,
    pub(super) negative: bool,
}

#[inline]
pub(super) fn pair(a: u64, b: u64, weight: Weight) -> Product<2> {
    let (ma, ea) = unpack(a);
    let (mb, eb) = unpack(b);
    let product = u128::from(ma) * u128::from(mb);
    let exponent = match weight {
        Weight::Full => ea + eb,
        Weight::Half => ea + eb - 1,
    };
    Product {
        limbs: [product as u64, (product >> 64) as u64],
        exponent,
        negative: (a >> 63 != 0) ^ (b >> 63 != 0),
    }
}

/// Multiply by a decoded factor or one digit of another accumulator.
#[inline]
pub(super) fn times_word(
    pair: &Product<2>,
    word: u64,
    exponent: i32,
    negative: bool,
) -> Product<3> {
    let low = u128::from(pair.limbs[0]) * u128::from(word);
    let high = u128::from(pair.limbs[1]) * u128::from(word) + (low >> 64);
    Product {
        limbs: [low as u64, high as u64, (high >> 64) as u64],
        exponent: pair.exponent + exponent,
        negative: pair.negative ^ negative,
    }
}

#[inline]
pub(super) fn triple(a: u64, b: u64, c: u64) -> Product<3> {
    let (m, e) = unpack(c);
    times_word(&pair(a, b, Weight::Full), m, e, c >> 63 != 0)
}

/// Placement errors refer to the incoming term, before cancellation
/// with the destination. The guard word checks the result separately.
pub(super) enum Insertion {
    Stored(Window),
    Below,
    Above,
}

/// A scaled partial can start below the window even when all its
/// nonzero bits fit. Only complete zero words may be dropped.
fn below(
    words: &mut Storage,
    window: Window,
    limbs: &[u64],
    distance: i64,
    negative: bool,
) -> Insertion {
    let skip = (distance + 63) / 64;
    let (data, len) = shift(limbs, (skip * 64 - distance) as u32);
    let mut i = 0;
    while i < skip as usize && i < len {
        if data[i] != 0 {
            return Insertion::Below;
        }
        i += 1;
    }
    if i == len {
        return Insertion::Stored(window);
    }
    Insertion::Stored(update(words, window, 0, &data[i..len], 0, negative))
}

/// Insert at most four little-endian limbs. The exponent is the
/// weight of bit zero, including any exact averaging factor.
#[inline]
pub(super) fn insert(
    words: &mut Storage,
    window: Window,
    limbs: &[u64],
    exponent: i32,
    negative: bool,
) -> Insertion {
    let bit = i64::from(exponent) + 64 * ZERO_WORD as i64;
    if bit < 0 {
        return below(words, window, limbs, -bit, negative);
    }
    let bit = bit as usize;
    let (data, len) = shift(limbs, (bit % 64) as u32);
    if len == 0 {
        return Insertion::Stored(window);
    }
    let start = bit / 64;
    if start + len >= EXACT_WORDS {
        return Insertion::Above;
    }
    Insertion::Stored(update(words, window, start, &data[..len], 0, negative))
}

/// In a nonempty canonical window the first active digit is nonzero.
/// Negating it consumes the carry. All later digits need only inversion.
#[inline]
pub(super) fn magnitude_digit(raw: u64, negative: bool, first: bool) -> u64 {
    if !negative {
        raw
    } else if first {
        0_u64.wrapping_sub(raw)
    } else {
        !raw
    }
}

/// One signed contribution to a scaled worker sum.
#[inline]
pub(super) fn scaled_digit(
    scale: &Product<2>,
    source: &Storage,
    window: Window,
    index: usize,
) -> Option<Product<3>> {
    let negative = window.sign_ext != 0;
    let digit = magnitude_digit(source[index], negative, index == window.lo as usize);
    if digit == 0 {
        return None;
    }
    let exponent = (index as i32 - ZERO_WORD as i32) * 64;
    Some(times_word(scale, digit, exponent, negative))
}

/// Add one digit at a time, stopping at the first placement or guard
/// failure. The caller stages multiword sources before the final merge.
pub(super) fn add_scaled(
    words: &mut Storage,
    mut current: Window,
    source: &Storage,
    window: Window,
    scale: &Product<2>,
) -> Insertion {
    let mut index = window.lo as usize;
    let last = window.hi as usize;
    while index <= last {
        if let Some(product) = scaled_digit(scale, source, window, index) {
            match insert(
                words,
                current,
                &product.limbs,
                product.exponent,
                product.negative,
            ) {
                Insertion::Stored(next) => current = next,
                error => return error,
            }
            if current.hi as usize == EXACT_WORDS - 1 {
                break;
            }
        }
        index += 1;
    }
    Insertion::Stored(current)
}

/// The exact value is ±words * 2^base. Empty words denote positive zero.
pub(super) struct SignedMagnitude<'a> {
    pub(super) words: &'a [u64],
    pub(super) base: i64,
    pub(super) negative: bool,
}

/// Borrow positive windows directly. Negative ones need only the active
/// part of scratch, since the low word always consumes the negation carry.
#[inline]
pub(super) fn magnitude<'a>(
    source: &'a Storage,
    window: Window,
    scratch: &'a mut Storage,
) -> SignedMagnitude<'a> {
    if window.is_empty() {
        return SignedMagnitude {
            words: &source[..0],
            base: 0,
            negative: false,
        };
    }
    let lo = window.lo as usize;
    let end = window.hi as usize + 1;
    let negative = window.sign_ext != 0;
    let words = if negative {
        let mut i = lo;
        while i < end {
            scratch[i] = magnitude_digit(source[i], true, i == lo);
            i += 1;
        }
        &scratch[lo..end]
    } else {
        &source[lo..end]
    };
    SignedMagnitude {
        words,
        base: (lo as i64 - ZERO_WORD as i64) * 64,
        negative,
    }
}

/// Two low words for division and two high words for the 106-bit factor.
pub(super) const REPORT_WORDS: usize = EXACT_WORDS + 4;

#[inline]
fn mul_add_digit(x: u64, factor: u64, carry: u64) -> (u64, u64) {
    let wide = u128::from(x) * u128::from(factor) + u128::from(carry);
    (wide as u64, (wide >> 64) as u64)
}

/// Stream the two single-word products. The unconsumed high part
/// after each column is exactly carry_a * b + carry_b.
#[inline]
fn padded_product(words: &[u64], a: u64, b: u64, out: &mut [u64]) {
    out[0] = 0;
    out[1] = 0;
    let mut carry_a = 0;
    let mut carry_b = 0;
    let mut i = 0;
    while i < words.len() {
        let (low, high_a) = mul_add_digit(words[i], a, carry_a);
        let (digit, high_b) = mul_add_digit(low, b, carry_b);
        out[i + 2] = digit;
        carry_a = high_a;
        carry_b = high_b;
        i += 1;
    }
    let (low, high) = mul_add_digit(carry_a, b, carry_b);
    out[i + 2] = low;
    out[i + 3] = high;
}

/// Divide high to low. The remainder fits in 32 bits, so the wide
/// numerator fits in 96 and the next quotient digit fits in 64.
#[inline]
fn divide(words: &mut [u64], divisor: u32) -> bool {
    divide_count(words, u64::from(divisor))
}

/// The remainder fits in one digit even for the largest nonzero population.
pub(super) fn divide_count(words: &mut [u64], divisor: u64) -> bool {
    if divisor == 1 {
        return false;
    }
    let d = u128::from(divisor);
    let mut rem = 0_u128;
    let mut i = words.len();
    while i > 0 {
        i -= 1;
        let wide = (rem << 64) | u128::from(words[i]);
        words[i] = (wide / d) as u64;
        rem = wide % d;
    }
    rem != 0
}

pub(super) struct Quotient<'a> {
    pub(super) words: &'a [u64],
    pub(super) base: i64,
    pub(super) negative: bool,
    pub(super) remainder: bool,
}

/// The caller supplies finite binary64 encodings and a nonzero divisor.
/// Shifting a nonzero product by 128 leaves at least 97 quotient bits
/// after division. A remainder lies strictly below the rounding guard.
#[inline]
pub(super) fn scaled<'a>(
    source: &Storage,
    window: Window,
    a: u64,
    b: u64,
    divisor: u32,
    scratch: &'a mut [u64; REPORT_WORDS],
) -> Quotient<'a> {
    let negative = (window.sign_ext != 0) ^ (a >> 63 != 0) ^ (b >> 63 != 0);
    let (ma, ea) = unpack(a);
    let (mb, eb) = unpack(b);
    if ma == 0 || mb == 0 || window.is_empty() {
        return Quotient {
            words: &scratch[..0],
            base: 0,
            negative,
            remainder: false,
        };
    }
    let mut buf = [0; EXACT_WORDS];
    let mag = magnitude(source, window, &mut buf);
    let words = &mut scratch[..mag.words.len() + 4];
    padded_product(mag.words, ma, mb, words);
    let remainder = divide(words, divisor);
    Quotient {
        words,
        base: mag.base + i64::from(ea) + i64::from(eb) - 128,
        negative,
        remainder,
    }
}

/// A nonempty canonical window cannot represent zero.
pub(super) fn sign(window: Window) -> i8 {
    if window.is_empty() {
        0
    } else if window.sign_ext != 0 {
        -1
    } else {
        1
    }
}

#[inline]
fn word_at(words: &Storage, window: Window, index: usize) -> u64 {
    if index > window.hi as usize {
        window.sign_ext
    } else {
        words[index]
    }
}

/// Signed ordering for finite windows. Below the first active limb both
/// arrays are already zero, including the entire empty representation.
#[inline]
pub(super) fn less(left: &Storage, a: Window, right: &Storage, b: Window) -> bool {
    if a.sign_ext != b.sign_ext {
        return a.sign_ext != 0;
    }
    let top = if a.hi > b.hi { a.hi } else { b.hi };
    let bottom = if a.lo < b.lo { a.lo } else { b.lo };
    let mut end = top as usize + 1;
    while end > bottom as usize {
        end -= 1;
        let x = word_at(left, a, end);
        let y = word_at(right, b, end);
        if x != y {
            return x < y;
        }
    }
    false
}

/// A nonzero extended magnitude with an optional signed tail. The tail
/// is smaller than one unit of the padded dividend after scaling.
/// An opposing tail places the exact dividend just below the integer,
/// so borrow one before dividing and keep the fractional part sticky.
fn scaled_wide<'a>(
    head: SignedMagnitude<'_>,
    tail: i8,
    scale: u64,
    divisor: u32,
    scratch: &'a mut [u64; REPORT_WORDS],
) -> Quotient<'a> {
    let (factor, shift) = unpack(scale);
    let words = &mut scratch[..head.words.len() + 4];
    padded_product(head.words, factor, 1, words);
    if tail != 0 && (tail < 0) != head.negative {
        accumulate(words, &[1], 0, true);
    }
    let remainder = divide(words, divisor);
    Quotient {
        words,
        base: head.base + i64::from(shift) - 128,
        negative: head.negative ^ (scale >> 63 != 0),
        remainder: remainder || tail != 0,
    }
}

/// A finite Wide value, normalized to [1, 2) in magnitude unless zero.
pub(super) struct Rate {
    pub(super) digits: u64,
    pub(super) power: i32,
    pub(super) weight: u32,
}

#[derive(Clone, Copy)]
struct Term {
    units: u128,
    power: i32,
    negative: bool,
}

fn weighted(rate: &Rate) -> Term {
    let (mantissa, _) = unpack(rate.digits);
    let units = u128::from(mantissa) * u128::from(rate.weight);
    Term {
        units,
        // Zero sorts below every live term, outside the closest group.
        power: if units == 0 { -(1 << 21) } else { rate.power },
        negative: rate.digits >> 63 != 0,
    }
}

fn order(a: Term, b: Term) -> (Term, Term) {
    if a.power < b.power { (b, a) } else { (a, b) }
}

/// At most 85 bits per weighted significand. Across a gap over 320
/// even two smaller terms total less than 2^-235 of one retained unit.
fn separated(a: Term, b: Term) -> bool {
    a.power - b.power > 320
}

fn add_term(words: &mut Storage, window: Window, t: Term, base: i32) -> Window {
    let limbs = [t.units as u64, (t.units >> 64) as u64];
    // The exponent is in 0..=640. The sum occupies at most 727 bits.
    let Insertion::Stored(next) = insert(words, window, &limbs, t.power - base, t.negative) else {
        unreachable!()
    };
    next
}

fn pair_at(words: &mut Storage, a: Term, b: Term, base: i32) -> Window {
    let w = add_term(words, EMPTY, a, base);
    add_term(words, w, b, base)
}

fn polarity(t: Term) -> i8 {
    if t.units == 0 {
        0
    } else if t.negative {
        -1
    } else {
        1
    }
}

/// Two distant terms can cancel each other, even at a rounding midpoint.
fn tail_sign(b: Term, c: Term) -> i8 {
    if separated(b, c) {
        return polarity(b);
    }
    let mut words = [0; EXACT_WORDS];
    sign(pair_at(&mut words, b, c, c.power))
}

pub(super) enum StageSum {
    Zero {
        negative: bool,
    },
    Live {
        window: Window,
        shift: i32,
        tail: i8,
    },
}

fn aligned(words: &mut Storage, a: Term, b: Term, c: Term) -> (Window, i32, i8) {
    if separated(a, b) {
        let w = add_term(words, EMPTY, a, a.power);
        return (w, a.power, tail_sign(b, c));
    }
    if separated(b, c) {
        let w = pair_at(words, a, b, b.power);
        if w.is_empty() {
            // Cancellation exposes the third term at its own exponent.
            return (add_term(words, EMPTY, c, c.power), c.power, 0);
        }
        return (w, b.power, polarity(c));
    }
    let w = pair_at(words, a, b, c.power);
    (add_term(words, w, c, c.power), c.power, 0)
}

fn negative_or_unused(rate: &Rate) -> bool {
    rate.weight == 0 || rate.digits == 1_u64 << 63
}

/// A nonempty sum of negative zeros keeps their sign. Exact
/// cancellation of nonzero terms and an empty sum both give +0.
fn zero_sign(x: &Rate, y: &Rate, z: &Rate) -> bool {
    let any = x.weight != 0 || y.weight != 0 || z.weight != 0;
    any && negative_or_unused(x) && negative_or_unused(y) && negative_or_unused(z)
}

/// The caller supplies zeroed storage and normalized, finite digits.
pub(super) fn stage_sum(words: &mut Storage, x: Rate, y: Rate, z: Rate) -> StageSum {
    let (a, b) = order(weighted(&x), weighted(&y));
    let (b, c) = order(b, weighted(&z));
    let (a, b) = order(a, b);
    let (window, base, tail) = aligned(words, a, b, c);
    if window.is_empty() {
        StageSum::Zero {
            negative: zero_sign(&x, &y, &z),
        }
    } else {
        StageSum::Live {
            window,
            shift: base - 52,
            tail,
        }
    }
}

/// Return the exact quotient and remainder information for a single
/// binary64 rounding. All inputs must be finite and the divisor nonzero.
pub(super) fn scaled_rates(
    x: Rate,
    y: Rate,
    z: Rate,
    scale: u64,
    divisor: u32,
    scratch: &mut [u64; REPORT_WORDS],
) -> Quotient<'_> {
    let mut words = [0; EXACT_WORDS];
    let negative = match stage_sum(&mut words, x, y, z) {
        StageSum::Zero { negative } => negative,
        StageSum::Live {
            window,
            shift,
            tail,
        } => {
            if unpack(scale).0 != 0 {
                let mut buf = [0; EXACT_WORDS];
                let mut head = magnitude(&words, window, &mut buf);
                head.base += i64::from(shift);
                return scaled_wide(head, tail, scale, divisor, scratch);
            }
            window.sign_ext != 0
        }
    };
    // Both a zero sum and a zero multiplier keep the product sign.
    Quotient {
        words: &scratch[..0],
        base: 0,
        negative: negative ^ (scale >> 63 != 0),
        remainder: false,
    }
}

/// Before normalization the storage holds only nonnegative squares.
/// Fewer than 2^64 faces at less than 2^2048 each cannot reach bit
/// 2112. Defer finding the active words until all faces are visited.
#[inline]
pub(super) fn add_square(words: &mut Storage, bits: u64) {
    let product = pair(bits, bits, Weight::Full);
    let bit = (i64::from(product.exponent) + 64 * ZERO_WORD as i64) as usize;
    let (data, _) = shift(&product.limbs, (bit % 64) as u32);
    let dst = &mut words[bit / 64..EXACT_WORDS - 1];
    // A shifted 106-bit product spans at most three words.
    assert!(!accumulate(dst, &data[..3], 0, false));
}

pub(super) fn squares_window(words: &mut Storage) -> Window {
    close(words, 0, EXACT_WORDS - 1, 0, 0)
}
