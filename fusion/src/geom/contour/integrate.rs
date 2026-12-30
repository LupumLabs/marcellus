//! Integrals on the computed binary64 triangles. No edge difference
//! or interpolated vector is rounded before the signed flux reduction.

use super::{ContourError, Crossing};
use hce::{ExactSum64, ExactSumError};

/// Signed integral over the stored triangles. The vectors use the original
/// scalar weights. Dividing by a span can yield a non-dyadic result.
pub struct SurfaceFlux {
    sixfold: ExactSum64,
    rounded: bool,
}

impl SurfaceFlux {
    pub(super) const ZERO: Self = Self {
        sixfold: ExactSum64::ZERO,
        rounded: false,
    };

    /// Approximation rounded to binary64 before division by six.
    /// Use the bounds for a sign decision near cancellation.
    pub fn value(&self) -> f64 {
        self.sixfold.to_f64() / 6.
    }

    /// Inclusive bounds for the flux on the stored positions. These do not
    /// include displacement of a rational crossing when it was stored.
    pub fn bounds(&self) -> [f64; 2] {
        let (mut lo, mut hi) = self.sixfold.to_f64_bounds();
        if self.rounded {
            lo = lo.next_down();
            hi = hi.next_up();
        }
        [(lo / 6.).next_down(), (hi / 6.).next_up()]
    }

    /// Six times the signed flux, only if every division terminated exactly.
    pub fn exact_sixfold(&self) -> Option<&ExactSum64> {
        (!self.rounded).then_some(&self.sixfold)
    }
}

// Scale the numerator before division to keep 96 guard bits below
// binary64's subnormal range. Each scaled area word is below 2^357.
const GUARD: f64 = (1_u128 << 96) as f64;

pub(super) fn twice_area(p: [[f64; 3]; 3]) -> Result<[ExactSum64; 3], ExactSumError> {
    // Sum p cross q around the boundary. Subtracting the origin first
    // can discard a small but significant component on a long triangle.
    let mut area = [ExactSum64::ZERO; 3];
    for [a, b] in [[0, 1], [1, 2], [2, 0]] {
        for (d, sum) in area.iter_mut().enumerate() {
            let (s, t) = ((d + 1) % 3, (d + 2) % 3);
            sum.add_product(p[a][s], p[b][t])?;
            sum.sub_product(p[a][t], p[b][s])?;
        }
    }
    Ok(area)
}

pub(super) fn accumulate_flux(
    total: &mut SurfaceFlux,
    area: &[ExactSum64; 3],
    edges: [Crossing; 3],
    vectors: &[[f32; 3]],
) -> Result<(), ContourError> {
    // Bring all three edge samples to one denominator before integration.
    // Products of two scaled binary32 terms are exact in binary64.
    let spans = edges.map(Crossing::span);
    let mut denominator = ExactSum64::ZERO;
    for x in spans[0] {
        for y in spans[1] {
            for z in spans[2] {
                denominator.add_product(x * y, z)?;
            }
        }
    }
    let mut numerator = ExactSum64::ZERO;
    for (k, weight) in area.iter().enumerate() {
        if weight.is_zero() {
            continue;
        }
        let mut sum = ExactSum64::ZERO;
        for (i, edge) in edges.iter().enumerate() {
            for y in spans[(i + 1) % 3] {
                for z in spans[(i + 2) % 3] {
                    if y * z != 0. {
                        for term in edge.numerator(vectors, k) {
                            sum.add_product(y * z, term)?;
                        }
                    }
                }
            }
        }
        parts(*weight, |w| {
            parts(sum, |v| Ok(numerator.add_product(w * GUARD, v)?))
        })?;
    }
    add_quotient(total, numerator, denominator)
}

// Subtract each quotient word exactly from the scaled numerator. The
// largest scaled numerator is below 2^500. At least 50 leading bits
// disappear per round while the residual is normal.
fn add_quotient(
    total: &mut SurfaceFlux,
    mut n: ExactSum64,
    d: ExactSum64,
) -> Result<(), ContourError> {
    let divisor = d.to_f64();
    if d.to_f64_bounds().0 < 0.5 {
        return Err(ContourError::Singular);
    }
    for _ in 0..32 {
        if n.is_zero() {
            return Ok(());
        }
        if n.to_f64().abs() < f64::MIN_POSITIVE {
            // Each omitted sixfold tail is below 2^(-1022 + 1 - 96).
            // Even all tails together are smaller than one binary64 ulp
            // at zero. Keep this uncertainty distinct from an exact zero.
            const { assert!(super::MAX_TRIANGLES <= 1 << 17) };
            total.rounded = true;
            return Ok(());
        }
        let q = n.to_f64() / divisor;
        total.sixfold.add_product(q, 1. / GUARD)?;
        parts(d, |word| Ok(n.sub_product(word, q)?))?;
    }
    Err(ContourError::Singular)
}

// Each subtraction removes at least 53 significant bits until the last
// subnormal word. Forty words cover the 2098 binary64 bit positions.
// Reject an operand outside that span instead of dropping a residual.
fn parts(
    mut sum: ExactSum64,
    mut apply: impl FnMut(f64) -> Result<(), ContourError>,
) -> Result<(), ContourError> {
    for _ in 0..40 {
        if sum.is_zero() {
            return Ok(());
        }
        let word = sum.to_f64();
        if word == 0. || !word.is_finite() {
            return Err(ContourError::Singular);
        }
        apply(word)?;
        sum.sub(word)?;
    }
    if sum.is_zero() {
        Ok(())
    } else {
        Err(ContourError::Singular)
    }
}
