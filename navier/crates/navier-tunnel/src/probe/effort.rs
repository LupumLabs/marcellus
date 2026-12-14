use crate::grid::precision::{
    Compensated,
    rounding::{
        DyadicFlight, FRACTION_BITS, MIN_EXPONENT, WIDENED_BITS, binary64_parts, round_binary64,
    },
};

use super::MAX_TICKS;

const PRODUCT_EXPONENT: i32 = 2 * MIN_EXPONENT - WIDENED_BITS;
const WORD_BITS: usize = u128::BITS as usize;

// A hold costs less than 2^1024 because its exact charge is bounded by the
// accepted budget. Leave room for the finest possible product of a
// binary64 speed and a duration retained in widened units.
const SUM_BITS: usize = (f64::MAX_EXP + MAX_TICKS.ilog2() as i32 - PRODUCT_EXPONENT) as usize;
const SUM_WORDS: usize = SUM_BITS.div_ceil(WORD_BITS);

#[derive(Debug)]
pub(super) struct Effort {
    words: [u128; SUM_WORDS],
    budget: Product,
    budget_m: f64,
    terminal_readout: Option<[f64; 2]>,
}

impl Effort {
    pub(super) fn new(limit_m_s: f64, horizon_s: f64) -> Option<Self> {
        let budget_m = limit_m_s * horizon_s;
        (budget_m.is_finite() && budget_m > 0.0).then(|| Self {
            words: [0; SUM_WORDS],
            budget: Product::new(limit_m_s, horizon_s, WIDENED_BITS as usize),
            budget_m,
            terminal_readout: None,
        })
    }

    pub(super) fn reset(&mut self) {
        self.words.fill(0);
        self.terminal_readout = None;
    }

    pub(super) fn record(
        &mut self,
        command_m_s: f64,
        duration_s: Compensated,
        lifted_s: Compensated,
    ) {
        debug_assert!(duration_s >= Compensated::ZERO);
        let speed_m_s = command_m_s.abs();
        if speed_m_s == 0.0 {
            return;
        }
        // Charge the rounded duration first so a negative residual can only
        // subtract from a nonnegative balance.
        self.record_component(speed_m_s, duration_s.rounded(), WIDENED_BITS as usize);
        self.record_component(speed_m_s, duration_s.residual(), WIDENED_BITS as usize);
        self.record_component(speed_m_s, lifted_s.rounded(), 0);
        self.record_component(speed_m_s, lifted_s.residual(), 0);
    }

    pub(super) fn record_projected_terminal(
        &mut self,
        command_m_s: f64,
        flight: DyadicFlight,
    ) -> Option<()> {
        if command_m_s == 0.0 {
            return Some(());
        }
        let cost = flight
            .project(
                Compensated::ZERO,
                Compensated::from_f64(command_m_s.abs()),
                1.0,
            )
            .with_packed_offset(&self.words, PRODUCT_EXPONENT)?;
        let metres = cost.rounded()?.min(self.budget_m);
        let fraction = cost
            .divided_by_significand(
                self.budget.significand,
                PRODUCT_EXPONENT + self.budget.shift as i32,
            )?
            .rounded()?
            .min(1.0);
        // The terminal charge has been rounded with the complete prior sum.
        self.terminal_readout = Some([metres, fraction]);
        Some(())
    }

    fn record_component(&mut self, speed_m_s: f64, duration_s: f64, scale_bits: usize) {
        if duration_s == 0.0 {
            return;
        }
        let product = Product::new(speed_m_s, duration_s.abs(), scale_bits);
        let word = product.shift / WORD_BITS;
        let offset = (product.shift % WORD_BITS) as u32;
        let upper = product
            .significand
            .checked_shr(u128::BITS - offset)
            .unwrap_or(0);
        let subtract = duration_s < 0.0;
        self.update_word(word, product.significand << offset, subtract);
        self.update_word(word + 1, upper, subtract);
    }

    pub(super) fn metres(&self) -> f64 {
        if let Some([metres, _]) = self.terminal_readout {
            return metres;
        }
        let shift =
            (self.bit_len() - f64::MANTISSA_DIGITS as i32).max(MIN_EXPONENT - PRODUCT_EXPONENT);
        let guard = shift - 1;
        round_binary64(
            self.bits_at(guard) as u64,
            self.has_bits_below(guard),
            shift + PRODUCT_EXPONENT,
        )
        .min(self.budget_m)
    }

    pub(super) fn fraction(&self) -> f64 {
        if let Some([_, fraction]) = self.terminal_readout {
            return fraction;
        }
        let dividend_bits = self.bit_len();
        if dividend_bits == 0 {
            return 0.0;
        }

        // Align the budget to the leading bit of the accumulated charge, then
        // find the leading bit of their quotient before rounding.
        let divisor = self.budget.significand;
        let divisor_bits = (u128::BITS - divisor.leading_zeros()) as i32;
        let mut shift = dividend_bits - divisor_bits;
        if self.bits_at(shift) < divisor {
            shift -= 1;
        }
        let exponent = shift - self.budget.shift as i32;
        if exponent >= 0 {
            return 1.0;
        }
        if exponent < MIN_EXPONENT - 1 {
            return 0.0;
        }
        let output_exponent = (exponent - FRACTION_BITS as i32).max(MIN_EXPONENT);

        // Divide just far enough to get the rounding bit. The remainder and
        // unexamined dividend bits distinguish a tie from a value above it.
        let mut quotient = 1_u64;
        let mut remainder = self.bits_at(shift) - divisor;
        for _ in 0..(exponent - output_exponent + 1) {
            shift -= 1;
            remainder = (remainder << 1) | (self.bits_at(shift) & 1);
            let bit = remainder >= divisor;
            if bit {
                remainder -= divisor;
            }
            quotient = (quotient << 1) | u64::from(bit);
        }
        round_binary64(
            quotient,
            remainder != 0 || self.has_bits_below(shift),
            output_exponent,
        )
    }

    fn update_word(&mut self, mut index: usize, mut amount: u128, subtract: bool) {
        while amount != 0 {
            let (word, propagate) = if subtract {
                self.words[index].overflowing_sub(amount)
            } else {
                self.words[index].overflowing_add(amount)
            };
            self.words[index] = word;
            amount = u128::from(propagate);
            index += 1;
        }
    }

    fn bit_len(&self) -> i32 {
        self.words
            .iter()
            .rposition(|&word| word != 0)
            .map_or(0, |index| {
                (index * WORD_BITS) as i32 + (u128::BITS - self.words[index].leading_zeros()) as i32
            })
    }

    /// The word starting at `shift`. Negative indices pad with zero bits.
    fn bits_at(&self, shift: i32) -> u128 {
        if shift < 0 {
            return self.words[0].checked_shl((-shift) as u32).unwrap_or(0);
        }
        let shift = shift as usize;
        let index = shift / WORD_BITS;
        let offset = (shift % WORD_BITS) as u32;
        let upper = self.words.get(index + 1).copied().unwrap_or(0);
        (self.words[index] >> offset) | upper.checked_shl(u128::BITS - offset).unwrap_or(0)
    }

    fn has_bits_below(&self, shift: i32) -> bool {
        if shift <= 0 {
            return false;
        }
        let shift = shift as usize;
        let index = shift / WORD_BITS;
        self.words[index].trailing_zeros() < (shift % WORD_BITS) as u32
            || self.words[..index].iter().any(|&word| word != 0)
    }
}

#[derive(Debug)]
struct Product {
    significand: u128,
    shift: usize,
}

impl Product {
    fn new(a: f64, b: f64, scale_bits: usize) -> Self {
        let (a, a_shift) = binary64_parts(a);
        let (b, b_shift) = binary64_parts(b);
        Self {
            significand: u128::from(a) * u128::from(b),
            shift: a_shift + b_shift + scale_bits,
        }
    }
}
