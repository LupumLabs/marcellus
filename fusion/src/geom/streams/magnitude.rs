//! Exact nonnegative terms for comparisons of squared displacements.
//!
//! Lattice coordinates and steps use units of 2^-1074 and binary32 widths
//! use 2^-149. Scaled Whitney coefficients use 2^-711 (2^512 times
//! a coordinate times a binary32 cochain value), with < 1364 bits.
//! Clearing the inverse metric adds four widths to each coefficient.
//! Squaring a physical component needs < 5500 bits. Multiplication by
//! a squared double coordinate difference needs < 2200 further bits.

use core::cmp::Ordering;
use hce::{ExactSum64, ExactSumError};

const WORDS: usize = 124;

/// A magnitude in fixed units. Only nonzero ranges need to be multiplied.
pub(super) struct Magnitude {
    words: [u64; WORDS],
    first: usize,
    end: usize,
}

impl Magnitude {
    pub(super) const ZERO: Self = Self {
        words: [0; WORDS],
        first: WORDS,
        end: 0,
    };

    pub(super) fn coordinate(x: f64) -> Self {
        let mut out = Self::ZERO;
        out.add_scaled(x, 1074);
        out
    }

    pub(super) fn width(h: f64) -> Self {
        let mut out = Self::ZERO;
        out.add_scaled(h, 149);
        out
    }

    pub(super) fn coefficient(mut x: ExactSum64) -> Result<Self, ExactSumError> {
        if x.is_negative() {
            x.negate()?;
        }
        let mut out = Self::ZERO;
        // Each downward rounding removes at least 53 leading bits.
        for _ in 0..26 {
            if x.is_zero() {
                break;
            }
            let word = x.to_f64_bounds().0;
            out.add_scaled(word, 711);
            x.sub(word)?;
        }
        debug_assert!(x.is_zero());
        Ok(out)
    }

    // All inputs are dyadic multiples of 2^-scale.
    fn add_scaled(&mut self, x: f64, scale: i32) {
        if x == 0. {
            return;
        }
        let bits = x.abs().to_bits();
        let exponent = (bits >> 52) as i32;
        let hidden = 1_u64 << 52;
        let mantissa = (bits & (hidden - 1)) | (u64::from(exponent != 0) * hidden);
        let shift = exponent.max(1) - 1075 + scale;
        let shift_right = (-shift).max(0) as u32;
        debug_assert!(mantissa.trailing_zeros() >= shift_right);
        let offset = shift.max(0) as usize;
        let value = u128::from(mantissa >> shift_right) << (offset % 64);
        self.add_word(offset / 64, value as u64);
        self.add_word(offset / 64 + 1, (value >> 64) as u64);
    }

    fn add_word(&mut self, mut i: usize, mut x: u64) {
        while x != 0 {
            self.first = self.first.min(i);
            self.end = self.end.max(i + 1);
            let (sum, carry) = self.words[i].overflowing_add(x);
            self.words[i] = sum;
            x = u64::from(carry);
            i += 1;
        }
    }

    pub(super) fn add(&mut self, rhs: &Self) {
        if let Some(words) = rhs.words.get(rhs.first..rhs.end) {
            for (offset, &word) in words.iter().enumerate() {
                self.add_word(rhs.first + offset, word);
            }
        }
    }

    pub(super) fn compare(&self, rhs: &Self) -> Ordering {
        let end = self.end.max(rhs.end);
        self.words[..end]
            .iter()
            .rev()
            .cmp(rhs.words[..end].iter().rev())
    }

    // Absolute difference, exact even across widely separated exponents.
    pub(super) fn gap(&self, rhs: &Self) -> Self {
        let (hi, lo) = if self.compare(rhs).is_lt() {
            (rhs, self)
        } else {
            (self, rhs)
        };
        let mut out = Self::ZERO;
        let mut borrow = false;
        for i in hi.first.min(lo.first)..hi.end {
            let (value, next) = hi.words[i].borrowing_sub(lo.words[i], borrow);
            out.add_word(i, value);
            borrow = next;
        }
        debug_assert!(!borrow);
        out
    }

    pub(super) fn times(&self, rhs: &Self) -> Self {
        let mut out = Self::ZERO;
        let (Some(lhs_words), Some(rhs_words)) = (
            self.words.get(self.first..self.end),
            rhs.words.get(rhs.first..rhs.end),
        ) else {
            return out;
        };
        for (i_off, &lhs_word) in lhs_words.iter().enumerate() {
            if lhs_word == 0 {
                continue;
            }
            let i = self.first + i_off;
            for (j_off, &rhs_word) in rhs_words.iter().enumerate() {
                let product = u128::from(lhs_word) * u128::from(rhs_word);
                out.add_word(i + rhs.first + j_off, product as u64);
                out.add_word(i + rhs.first + j_off + 1, (product >> 64) as u64);
            }
        }
        out
    }

    pub(super) fn square(&self) -> Self {
        self.times(self)
    }
}
