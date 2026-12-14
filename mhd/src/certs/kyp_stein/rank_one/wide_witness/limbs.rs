//! Checked sign-magnitude integers for exact wide witness arithmetic.

#![allow(clippy::question_mark)]

type Words = [u64; 48];

/// A signed integer with a 3072-bit little-endian magnitude.
///
/// Both sign bits represent the same integer when the magnitude is zero.
#[derive(Clone, Copy)]
pub(super) struct Int {
    negative: bool,
    words: Words,
}

pub(super) fn from_i128(x: i128) -> Int {
    let negative = x < 0;
    let magnitude = if negative {
        // Move one step toward zero before negating i128::MIN.
        (-(x + 1) as u128) + 1
    } else {
        x as u128
    };
    let mut words = [0; 48];
    words[0] = magnitude as u64;
    words[1] = (magnitude >> 64) as u64;
    Int { negative, words }
}

pub(super) fn neg(x: Int) -> Int {
    Int {
        negative: !x.negative,
        words: x.words,
    }
}

fn used_words(words: Words) -> usize {
    let mut i = 48;
    while i > 0 {
        if words[i - 1] != 0 {
            return i;
        }
        i -= 1;
    }
    0
}

pub(super) fn positive(x: Int) -> bool {
    !x.negative && used_words(x.words) != 0
}

fn add_words(a: Words, b: Words) -> Option<Words> {
    let mut out = [0; 48];
    let mut carry = 0_u128;
    let mut i = 0;
    while i < 48 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry == 0 { Some(out) } else { None }
}

fn sub_words(a: Words, b: Words) -> Option<Words> {
    let mut out = [0; 48];
    let mut borrow = 0_u128;
    let mut i = 0;
    while i < 48 {
        // The radix bias makes both subtractions nonnegative.
        let diff = 0x1_0000_0000_0000_0000_u128 + (a[i] as u128) - (b[i] as u128) - borrow;
        out[i] = diff as u64;
        borrow = 1 - (diff >> 64);
        i += 1;
    }
    if borrow == 0 { Some(out) } else { None }
}

pub(super) fn add(a: Int, b: Int) -> Option<Int> {
    if a.negative == b.negative {
        let Some(words) = add_words(a.words, b.words) else {
            return None;
        };
        Some(Int {
            negative: a.negative,
            words,
        })
    } else if let Some(words) = sub_words(a.words, b.words) {
        Some(Int {
            negative: a.negative,
            words,
        })
    } else {
        let Some(words) = sub_words(b.words, a.words) else {
            return None;
        };
        Some(Int {
            negative: b.negative,
            words,
        })
    }
}

pub(super) fn sub(a: Int, b: Int) -> Option<Int> {
    add(a, neg(b))
}

/// Compute one Horner step, multiplying the accumulator by the radix and
/// adding the multiplicand times a single word.
fn mul_step(acc: Words, b: Words, digit: u64) -> Option<Words> {
    let mut out = [0; 48];
    let mut shifted = 0_u64;
    let mut carry = 0_u128;
    let mut i = 0;
    while i < 48 {
        let sum = (b[i] as u128) * (digit as u128) + (shifted as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        shifted = acc[i];
        i += 1;
    }
    if shifted == 0 && carry == 0 {
        Some(out)
    } else {
        None
    }
}

pub(super) fn mul(a: Int, b: Int) -> Option<Int> {
    let mut i = used_words(a.words);
    let mut out = [0; 48];
    while i > 0 {
        i -= 1;
        let Some(next) = mul_step(out, b.words, a.words[i]) else {
            return None;
        };
        out = next;
    }
    Some(Int {
        negative: a.negative != b.negative,
        words: out,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn minimum_input_and_signed_zero() {
        let minimum = from_i128(i128::MIN);
        assert!(minimum.negative);
        assert_eq!(&minimum.words[..2], &[0, 1_u64 << 63]);
        assert!(minimum.words[2..].iter().all(|&word| word == 0));
        assert!(positive(neg(minimum)));
        let zero = add(minimum, neg(minimum)).unwrap();
        assert!(!positive(zero));
        assert!(!positive(neg(zero)));
        assert!(zero.words.iter().all(|&word| word == 0));
    }

    #[test]
    fn carries_and_borrows_at_capacity() {
        let one = from_i128(1);
        let maximum = Int {
            negative: false,
            words: [u64::MAX; 48],
        };
        assert!(add(maximum, one).is_none());
        assert!(mul(maximum, from_i128(2)).is_none());
        assert_eq!(mul(maximum, one).unwrap().words, maximum.words);

        let mut high = from_i128(0);
        high.words[47] = 1;
        let difference = sub(high, one).unwrap();
        assert_eq!(&difference.words[..47], &[u64::MAX; 47]);
        assert_eq!(difference.words[47], 0);
        assert_eq!(add(difference, one).unwrap().words, high.words);
        let reversed = sub(one, high).unwrap();
        assert!(reversed.negative);
        assert_eq!(reversed.words, difference.words);

        let maximal_word = from_i128(u64::MAX as i128);
        let square = mul(maximal_word, maximal_word).unwrap();
        assert_eq!(&square.words[..2], &[1, u64::MAX - 1]);
        assert!(square.words[2..].iter().all(|&word| word == 0));
    }
}
