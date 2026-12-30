//! Evaluate coordinates from the two scalar distances, retaining the
//! weighted numerator until after cancellation.

use super::{ContourError, Key, SurfaceVertex};
use hce::{ExactSum64, ExactSumError};

#[derive(Clone, Copy)]
pub(super) struct Crossing {
    pub(super) key: Key,
    low: f64,
    high: f64,
    level: f64,
}

impl Crossing {
    pub(super) fn new(key: Key, values: &[f32], level: f32) -> Self {
        let Key(lo, hi) = key;
        if lo == hi {
            return Self {
                key,
                low: 0.,
                level: 0.,
                high: 1.,
            };
        }
        let low = f64::from(values[lo as usize]);
        let high = f64::from(values[hi as usize]);
        // Remove a power of two so each positive span is about one.
        // Every scaled input still has at most 24 significant bits.
        let scale = f64::from_bits((high - low).to_bits() & (0x7ff << 52));
        Self {
            key,
            low: low / scale,
            high: high / scale,
            level: f64::from(level) / scale,
        }
    }

    pub(super) fn span(self) -> [f64; 2] {
        [self.high, -self.low]
    }

    pub(super) fn numerator(self, data: &[[f32; 3]], k: usize) -> [f64; 4] {
        let Key(a, b) = self.key;
        let p = f64::from(data[a as usize][k]);
        let q = f64::from(data[b as usize][k]);
        [
            self.high * p,
            -self.level * p,
            self.level * q,
            -self.low * q,
        ]
    }

    pub(super) fn vertex(self, data: &[[f32; 3]]) -> Result<SurfaceVertex, ContourError> {
        let Key(a, b) = self.key;
        let (lo, hi) = (self.level - self.low, self.high - self.level);
        let edge = if lo <= hi { [a, b] } else { [b, a] };
        let fraction = lo.min(hi) / (self.high - self.low);
        let mut position = [0.; 3];
        for (k, value) in position.iter_mut().enumerate() {
            let mut numerator = ExactSum64::ZERO;
            numerator.add_slice(&self.numerator(data, k))?;
            *value = self.round(numerator)?;
        }
        if a != b
            && edge
                .iter()
                .any(|&i| position == data[i as usize].map(f64::from))
        {
            return Err(ContourError::Singular);
        }
        Ok(SurfaceVertex {
            edge,
            fraction,
            position,
            normal: [0.; 3],
        })
    }

    fn subtract(self, numerator: &mut ExactSum64, word: f64) -> Result<(), ExactSumError> {
        numerator.sub_product(word, self.high)?;
        numerator.add_product(word, self.low)
    }

    // Check the rounded ratio against the exact midpoint to its neighbor.
    // Binary32 inputs keep a nonzero coordinate and its half ulp normal.
    fn round(self, numerator: ExactSum64) -> Result<f64, ContourError> {
        let mut x = numerator.to_f64() / (self.high - self.low);
        for _ in 0..4 {
            let mut r = numerator;
            self.subtract(&mut r, x)?;
            if r.is_zero() {
                return Ok(x);
            }
            let next = if r.is_negative() {
                x.next_down()
            } else {
                x.next_up()
            };
            let sign = r.signum();
            self.subtract(&mut r, (next - x) * 0.5)?;
            if r.signum() == -sign || (r.is_zero() && x.to_bits() & 1 == 0) {
                return Ok(x);
            }
            x = next;
        }
        Err(ContourError::Singular)
    }
}
