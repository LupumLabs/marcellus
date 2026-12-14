//! Pure Hall midpoint bounds for signed material layers normal to x.
//!
//! One row represents a whole tangential plane. The fluctuation has zero
//! normal component. Put the constant normal field in the guide.

/// Common units for the periodic line. See [`produce`] for the normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    /// Signed numerator of the normalized step.
    pub numerator: i16,
    /// Positive denominator of the normalized step.
    pub denominator: u32,
    /// Normal guide component in the same units as the face densities.
    pub guide: i32,
    /// Positive upper bound on both dx/dy and dx/dz.
    pub aspect: u8,
}

/// One layer of material and face densities, ordered along the periodic x axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer {
    /// Signed Hall coefficient in material units.
    pub material: i16,
    /// Initial transverse y fluctuation.
    pub initial_y: i32,
    /// Initial transverse z fluctuation.
    pub initial_z: i32,
    /// Proposed midpoint y fluctuation.
    pub trial_y: i32,
    /// Proposed midpoint z fluctuation.
    pub trial_z: i32,
}

/// Integer enclosures. Write q for the supplied step denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    /// Squared counting norm of the guide residual on one line, in units of 1/q².
    pub residual_sq: u128,
    /// Upper bound on the line correction norm, in units of 1/q.
    pub radius: u64,
    /// Bound on the absolute forward jump of `k[i] (y[i+1] − y[i−1])` at the root, scaled by q.
    pub jump_y: u128,
    /// Corresponding bound for the z component, scaled by q.
    pub jump_z: u128,
    /// Positive lower bound on the margin over periodic curls, in units of 1/(2q²).
    pub margin: u128,
}

#[derive(Clone, Copy)]
struct Sample {
    residual_y: u128,
    residual_z: u128,
    jump_y: u64,
    jump_z: u64,
    material: u16,
}

// A flux has magnitude below 2^47, a bend below 2^48 and a residual
// numerator below 2^95. No caller passes i128::MIN.
fn magnitude(x: i128) -> u128 {
    if x < 0 { (-x) as u128 } else { x as u128 }
}

fn flux(left: i32, material: i16, right: i32) -> i128 {
    i128::from(material) * (i128::from(right) - i128::from(left))
}

fn row(p: Parameters, ll: Layer, l: Layer, c: Layer, r: Layer, rr: Layer) -> Sample {
    let yl = flux(ll.trial_y, l.material, c.trial_y);
    let yc = flux(l.trial_y, c.material, r.trial_y);
    let yr = flux(c.trial_y, r.material, rr.trial_y);
    let zl = flux(ll.trial_z, l.material, c.trial_z);
    let zc = flux(l.trial_z, c.material, r.trial_z);
    let zr = flux(c.trial_z, r.material, rr.trial_z);
    let q = p.denominator as i128;
    let g = i128::from(p.numerator) * i128::from(p.guide);
    Sample {
        residual_y: magnitude(
            q * (i128::from(c.trial_y) - i128::from(c.initial_y)) - g * (zr - zl),
        ),
        residual_z: magnitude(
            q * (i128::from(c.trial_z) - i128::from(c.initial_z)) + g * (yr - yl),
        ),
        jump_y: magnitude(yr - yc) as u64,
        jump_z: magnitude(zr - zc) as u64,
        material: magnitude(i128::from(c.material)) as u16,
    }
}

#[derive(Clone, Copy)]
struct Peaks {
    sum: u128,
    y: u64,
    z: u64,
    k: u16,
}

fn charge(sum: u128, value: u128) -> Option<u128> {
    match value.checked_mul(value) {
        Some(square) => sum.checked_add(square),
        None => None,
    }
}

#[allow(clippy::question_mark)] // Keep Option branches explicit in the extracted loop.
fn accumulate(a: Peaks, s: Sample) -> Option<Peaks> {
    let Some(y) = charge(a.sum, s.residual_y) else {
        return None;
    };
    let Some(sum) = charge(y, s.residual_z) else {
        return None;
    };
    Some(Peaks {
        sum,
        y: if a.y < s.jump_y { s.jump_y } else { a.y },
        z: if a.z < s.jump_z { s.jump_z } else { a.z },
        k: if a.k < s.material { s.material } else { a.k },
    })
}

fn before(i: usize, n: usize) -> usize {
    if i == 0 { n - 1 } else { i - 1 }
}

fn after(i: usize, n: usize) -> usize {
    if i + 1 == n { 0 } else { i + 1 }
}

fn sample(p: Parameters, line: &[Layer], i: usize) -> Sample {
    let n = line.len();
    let l = before(i, n);
    let r = after(i, n);
    row(
        p,
        line[before(l, n)],
        line[l],
        line[i],
        line[r],
        line[after(r, n)],
    )
}

#[allow(clippy::question_mark)] // Keep Option branches explicit for Charon.
fn measure(p: Parameters, line: &[Layer]) -> Option<Peaks> {
    let mut a = Peaks {
        sum: 0,
        y: 0,
        z: 0,
        k: 0,
    };
    let mut i = 0;
    while i < line.len() {
        let Some(next) = accumulate(a, sample(p, line, i)) else {
            return None;
        };
        a = next;
        i += 1;
    }
    // The centered difference vanishes identically on these cycles.
    if line.len() <= 2 {
        a.k = 0;
    }
    Some(a)
}

// The jump inflation is below 2^82. Even with the aspect and step
// factors the loss fits in 122 bits. Recheck the integer square root.
fn finish(p: Parameters, a: Peaks, radius: u64, n: usize) -> Option<Bounds> {
    let r = u128::from(radius);
    if a.sum > r * r {
        return None;
    }
    let q = u128::from(p.denominator);
    // A jump sees four coefficients of magnitude at most |k|. On the
    // three-cycle two positions coincide, increasing the norm to √6 |k|.
    let factor = if n == 3 { 3_u128 } else { 2_u128 };
    let inflation = factor * u128::from(a.k) * r;
    let jump_y = q * u128::from(a.y) + inflation;
    let jump_z = q * u128::from(a.z) + inflation;
    let scale = 2 * q * q;
    let loss = magnitude(i128::from(p.numerator)) * (2 + u128::from(p.aspect)) * (jump_y + jump_z);
    if loss >= scale {
        return None;
    }
    Some(Bounds {
        residual_sq: a.sum,
        radius,
        jump_y,
        jump_z,
        margin: scale - loss,
    })
}

// Search on the radius, so even a full-width residual never needs rounding
// through floating point. The inclusive interval halves at every step.
fn ceiling(sum: u128) -> Option<u64> {
    let mut lo = 0_u64;
    let mut hi = u64::MAX;
    if sum > u128::from(hi) * u128::from(hi) {
        return None;
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let m = u128::from(mid);
        if m * m < sum {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Failure to enclose a unique midpoint. Rejection is inconclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// Empty period, zero denominator or zero aspect bound.
    Domain,
    /// The residual square or its upward-rounded root exceeds the word budget.
    Range,
    /// The directional margin may vanish on the correction ball.
    Margin,
}

/// Certify a pure Hall midpoint in O(n) time and O(1) scratch for n periodic
/// layers. This requires zero resistivity and zero external EMF curl.
/// The margin applies to every three-dimensional periodic curl. All competing
/// roots differ by a curl, so acceptance gives global uniqueness.
///
/// Both the material and initial fluctuation must be constant within each
/// layer. For positive density and material units F and K, encode the exact
/// ratio `numerator / denominator = h K F / (8 dx²)` for full step h.
/// Only the normal guide affects this solve. The transverse guide is arbitrary.
/// The aspect bound must cover both dx/dy and dx/dz. Rounding these inputs
/// to a nearby problem certifies only that problem.
///
/// A zero radius certifies the proposed midpoint exactly. Otherwise the
/// endpoint error in counting norm is at most
/// `2 F sqrt(ny nz) radius / denominator`. The proposal is twice the trial
/// midpoint minus the initial fluctuation, plus the constant guide.
pub fn produce(p: Parameters, line: &[Layer]) -> Result<Bounds, Rejection> {
    if line.is_empty() || p.denominator == 0 || p.aspect == 0 {
        return Err(Rejection::Domain);
    }
    let Some(peaks) = measure(p, line) else {
        return Err(Rejection::Range);
    };
    let Some(radius) = ceiling(peaks.sum) else {
        return Err(Rejection::Range);
    };
    match finish(p, peaks, radius, line.len()) {
        Some(bounds) => Ok(bounds),
        None => Err(Rejection::Margin),
    }
}

impl core::fmt::Display for Rejection {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Domain => "layer count, step denominator and aspect bound must be positive",
            Self::Range => "layer residual exceeds the certificate range",
            Self::Margin => "layer correction exhausts the directional margin bound",
        })
    }
}

impl std::error::Error for Rejection {}

#[cfg(test)]
mod tests;
