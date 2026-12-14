//! Strong Fourier tail of the cyclic field outside cube two.
//!
//! [`check_cyclic_tail_floor`] uses ten-thousandths at amplitude six.
//! [`check_perturbed_floor`] and [`check_direct_floor`] use a common positive grid.
//! [`check_cube20_return`] prices a split residual observed in cube three.

use super::HomStatus;

// Along a shift, x and w are the absolute output and input coordinates.
// The other two coordinates are y (advection) and z, in cyclic order.
// For x,y,z ≤ 6, w ≤ 7 and cap ≤ 10000, a*b < 2^14 and
// (2*a*b*cap)^2 < 2^56. Even the quartic comparison fits u128.
fn fits(x: u128, w: u128, y: u128, z: u128, cap: u128) -> bool {
    let d = y * y + z * z;
    let a = x * x + d;
    let b = w * w + d;
    let ab = a * b;
    let r = (x + w) * y;
    let trace = (ab + 1) * r * r + (a * a * a + b * b * b) * z * z;
    let minor = r * r + ab * z * z;
    let scaled = 2 * ab * cap;
    let lambda = scaled * scaled;
    let grid = 900_000_000; // (3 * 10000)^2
    // The trace selects the upper root of the characteristic polynomial.
    trace * grid <= 2 * ab * lambda
        && trace * grid * lambda <= ab * lambda * lambda + minor * minor * grid * grid
}

fn edge(x: u128, w: u128, y: u128, z: u128) -> u128 {
    if (x < 3 || w < 3) && y < 3 && z < 3 {
        return 0;
    }
    search(x, w, y, z)
}

fn search(x: u128, w: u128, y: u128, z: u128) -> u128 {
    // 10001 is a rejecting sentinel, never evaluated by the predicate.
    let mut lo = 0;
    let mut hi = 10_001;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if fits(x, w, y, z, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

fn pair(x: u128, y: u128, z: u128) -> u128 {
    let inward = if x == 0 { 1 } else { x - 1 };
    edge(x, inward, y, z) + edge(x, x + 1, y, z)
}

/// Verify a positive real-part floor in units of 1/10000.
///
/// For viscosity one and velocity 6(sin z, sin x, sin y), the exterior
/// row cap is 1/2. Values outside `1..=10_000` return [`HomStatus::InvalidScale`].
/// Valid floors exceeding the near or exterior budget return [`HomStatus::BracketFailed`].
#[must_use]
pub fn check_cyclic_tail_floor(floor: u16) -> HomStatus {
    if floor == 0 || floor > 10_000 {
        return HomStatus::InvalidScale;
    }
    if floor > 5000 {
        return HomStatus::BracketFailed;
    }
    let budget = 10_000 - (floor as u128);
    let mut index = 0u128;
    while index < 343 {
        let x = index / 49;
        let y = (index / 7) % 7;
        let z = index % 7;
        let row = pair(x, y, z) + pair(y, z, x) + pair(z, x, y);
        if row > budget {
            return HomStatus::BracketFailed;
        }
        index += 1;
    }
    HomStatus::Ok
}

/// The equation whose solution is being bounded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlabEquation {
    /// The strong cyclic tail.
    Primal,
    /// Its Hilbert adjoint in the same coordinates.
    Adjoint,
}

/// Propagate an upper bound on squared norm from `|k_i| > radius` to
/// `|k_i| > radius + 1` along a fixed axis, rounding up on the same grid.
///
/// Forcing must be orthogonal to the new exterior solution. At
/// radius zero only nesting is used. A positive bound never rounds to zero.
#[must_use]
#[expect(
    clippy::manual_div_ceil,
    reason = "Aeneas treats u128::div_ceil as an axiom"
)]
pub fn slab_energy_step(equation: SlabEquation, radius: u16, energy: u64) -> u64 {
    if radius == 0 {
        return energy;
    }
    // The denominator uses the input face of the original stencil.
    let face = match equation {
        SlabEquation::Primal => radius as u128,
        SlabEquation::Adjoint => radius as u128 + 1,
    };
    // 3/(2 * 0.4902) = 2500/817. Charge only the energy lost at the face.
    let width = 817 * face;
    let square = width * width;
    let gain = 6_250_000; // 2500²
    let denominator = gain + square;
    // The numerator is below 2^88 and the quotient is at most energy.
    ((gain * energy as u128 + (denominator - 1)) / denominator) as u64
}

/// Bounds for `ν I + (a/6) K + E`, where `K` is the amplitude-six drift.
/// On one positive grid round viscosity down, caps and a required target up.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CyclicTailBudget {
    /// Lower bound on viscosity.
    pub viscosity_floor: u64,
    /// Upper bound on the absolute velocity amplitude.
    pub amplitude_cap: u64,
    /// Upper bound on the strong operator norm of the remaining perturbation.
    pub remainder_cap: u64,
}

/// Certify a positive real-part floor using the grouped two-step theorem.
///
/// The caller establishes the three bounds in the same strong coordinates.
/// Zero viscosity or target returns [`HomStatus::InvalidScale`]. A missed
/// budget returns [`HomStatus::BracketFailed`]. Equality is admissible.
#[must_use]
pub fn check_perturbed_floor(bounds: CyclicTailBudget, target: u64) -> HomStatus {
    check_budget(bounds, target, 3, 50)
}

/// Certify a positive real-part floor using the cube-five Schur theorem.
///
/// The symmetric drift costs at most `0.311547 / 6` per unit amplitude.
/// Use the same enclosures and statuses as [`check_perturbed_floor`].
/// At unit viscosity, amplitude six and no remainder, this accepts 0.688453.
#[must_use]
pub fn check_direct_floor(bounds: CyclicTailBudget, target: u64) -> HomStatus {
    check_budget(bounds, target, 103_849, 2_000_000)
}

fn check_budget(bounds: CyclicTailBudget, target: u64, cost: u32, denominator: u32) -> HomStatus {
    if target == 0 || bounds.viscosity_floor == 0 {
        return HomStatus::InvalidScale;
    }
    // Two u64 grid counts times a u32, plus one more product, fit in 98 bits.
    let scale = denominator as u128;
    let required = scale * (target as u128 + bounds.remainder_cap as u128)
        + cost as u128 * bounds.amplitude_cap as u128;
    if required <= scale * bounds.viscosity_floor as u128 {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Strong residual norm caps for a candidate at unit viscosity and amplitude six.
/// Round all three up on the same positive grid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cube20Residual {
    /// Retained solve defect on the assembled system, including roundoff.
    pub retained: u64,
    /// Error in the retained action on this candidate. Zero for an exact assembly.
    pub assembly: u64,
    /// Full residual outside cube twenty, including every long-range crossing.
    pub outgoing: u64,
}

/// Bound the error observed in cube three for the cyclic operator plus `E`.
///
/// `remainder_cap` bounds the strong operator norm of `E` in units of 10⁻¹⁶.
/// Round `tolerance` down on the residual grid. A lost floor or excess error
/// returns [`HomStatus::BracketFailed`]. Equality at the tolerance is admissible.
#[must_use]
pub fn check_cube20_return(
    residual: Cube20Residual,
    remainder_cap: u64,
    tolerance: u64,
) -> HomStatus {
    // Clear the denominator 16 in the adjoint perturbation cost 25η/16.
    // The normalized reference dual costs ceil(10^16 sqrt(3 / D₂₀)).
    let floor = 6_400_000_000_000_000u64;
    if remainder_cap >= floor {
        return HomStatus::BracketFailed;
    }
    let retained = residual.retained as u128 + residual.assembly as u128;
    let crossing = 16 * 2_921_448 + 25 * remainder_cap as u128;
    // The entire left side is below 2^123 even at maximum residuals.
    let required = 160_000_000_000_000_000 * retained + crossing * residual.outgoing as u128;
    let available = 16 * (floor - remainder_cap) as u128 * tolerance as u128;
    if required <= available {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Weighted velocity uncertainty at amplitude six, rounded up in units of 10⁻⁸.
/// Charge both partners using (1/3 + |p|₂/9) times the coefficient norm.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VelocityBudget {
    /// All nonzero frequencies, including the measured cube.
    pub total_cap: u32,
    /// Frequencies through cube ten, included in `total_cap`.
    pub low_cap: u32,
}

/// Check loss from the reference floor. Round the allowance down in units of 10⁻¹⁸.
///
/// Requires the reference, remote sensitivity and block estimates,
/// and a low-frequency form cost at most 0.707107 per budget unit.
/// A total above 0.01 returns [`HomStatus::InvalidScale`]. Excess loss
/// returns [`HomStatus::BracketFailed`]. A redundant low cap is harmless.
#[must_use]
pub fn check_velocity_loss(bounds: VelocityBudget, tolerance: u64) -> HomStatus {
    if bounds.total_cap > 1_000_000 {
        return HomStatus::InvalidScale;
    }
    // Moving budget into the low cube costs more than any remote marginal.
    let low = if bounds.low_cap < bounds.total_cap {
        bounds.low_cap
    } else {
        bounds.total_cap
    };
    let remote = (bounds.total_cap - low) as u128;
    // 0.707107 L + 0.00000022 H + 1.63 H², with no intermediate rounding.
    let loss = 7_071_070_000 * low as u128 + remote * (2200 + 163 * remote);
    if loss <= tolerance as u128 {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Check a minimum modulus at an exact amplitude in thousandths.
///
/// Round the required positive target up in ten-thousandths. Requires the
/// cube-five test norm, defect and directed cross estimates at twenty.
/// Amplitude above twenty or a zero target returns [`HomStatus::InvalidScale`].
/// [`HomStatus::BracketFailed`] means this test is inconclusive.
#[must_use]
pub fn check_strong_probe(amplitude: u16, target: u16) -> HomStatus {
    if amplitude > 20_000 || target == 0 {
        return HomStatus::InvalidScale;
    }
    let k = amplitude as u128;
    let s = target as u128;
    // Subtract (7/4) times the target from both tested diagonals.
    // Clear the retained denominator 2·10⁸ and exterior denominator 3·10⁶.
    let retained = 27_499 * k;
    let charge = 350_000_000 + 35_000 * s;
    let exterior = 64 * k + 525 * s;
    if retained < charge || exterior > 3_000_000 {
        return HomStatus::BracketFailed;
    }
    // The cross coefficient is (21/50) k/20000 before clearing denominators.
    if 264_600 * k * k <= (retained - charge) * (3_000_000 - exterior) {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Check a positive minimum modulus throughout a signed amplitude enclosure.
///
/// Use the common grid and rounding of [`check_direct_floor`]. Requires the
/// same finite test estimates at twenty as [`check_strong_probe`]. The bound
/// is min(0.245199 ν, ν − 0.754801 |a| / 20) minus the full remainder cap.
/// This is an inverse guarantee only. Zero target or viscosity is invalid.
#[must_use]
pub fn check_strong_budget(bounds: CyclicTailBudget, target: u64) -> HomStatus {
    match check_budget(bounds, target, 754_801, 20_000_000) {
        HomStatus::Ok => {
            // Inside |a| ≤ 20ν the uniform estimate limits the margin.
            let required = target as u128 + bounds.remainder_cap as u128;
            if 1_000_000 * required <= 245_199 * bounds.viscosity_floor as u128 {
                HomStatus::Ok
            } else {
                HomStatus::BracketFailed
            }
        }
        status => status,
    }
}

/// Outward bounds for one common-metric test on a shared positive grid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MetricObstruction {
    /// Lower bound on minus the pairing of the input with its full shifted image.
    pub deficit_floor: u64,
    /// Cap the retained sum of color norm products plus the absolute exterior
    /// pairing. Omit the latter only for an exterior scalar at the scale midpoint.
    pub response_cap: u64,
}

/// Exclude a relative metric radius at most `delta_num / delta_den`.
///
/// For conversion `q >= 1`, round `(q² - 1) / (q² + 1)` up. The caller must bind
/// both bounds to the same input, rate, cut and exterior class. Equality is
/// inconclusive. A radius outside `[0, 1)` returns [`HomStatus::InvalidScale`].
#[must_use]
pub fn check_metric_exclusion(
    bounds: MetricObstruction,
    delta_num: u64,
    delta_den: u64,
) -> HomStatus {
    if delta_num >= delta_den {
        return HomStatus::InvalidScale;
    }
    let response = (delta_num as u128) * (bounds.response_cap as u128);
    let deficit = (delta_den as u128) * (bounds.deficit_floor as u128);
    if response < deficit {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Test a strict squared ceiling on a time cell of width at most `1 / steps_per_unit`.
///
/// Bound both endpoint values of ‖G(t)‖² for G(t) = exp(t/20) exp(−t H₂₀)
/// by `endpoint_squared` in the same positive unit as `ceiling_squared`.
/// The curvature correction consumes 103849 / (7500 n²) of the ceiling.
/// Fewer than four steps per unit give no positive denominator.
#[must_use]
pub fn check_peak_cell(
    steps_per_unit: u16,
    endpoint_squared: u64,
    ceiling_squared: u64,
) -> HomStatus {
    if steps_per_unit < 4 {
        return HomStatus::InvalidScale;
    }
    let n = steps_per_unit as u128;
    let scale = 7_500 * n * n;
    // The scale fits in 45 bits, so both products fit in 109.
    let required = scale * (endpoint_squared as u128);
    let available = (scale - 103_849) * (ceiling_squared as u128);
    if required < available {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Outward bounds for a normalized eigenpair (λ, v) of the Gram operator M.
///
/// All words use the same positive unit at the same time. Put A = λI − M
/// and let q be the projection of M′v onto the orthogonal complement of v.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PeakCurvature {
    /// Coercivity floor for A on the complement of v.
    pub gap_floor: u64,
    /// Lower bound on −⟨v, M″v⟩.
    pub fixed_drop: u64,
    /// Upper bound on 2⟨q, z⟩ − ⟨z, Az⟩ for a trial solve z.
    pub energy_cap: u64,
    /// Upper bound on ‖q − Az‖ for the same z.
    pub residual_cap: u64,
    /// Upper bound on 2cλ for the requested log curvature ceiling −c.
    pub target_charge: u64,
}

/// Certify that the second derivative of log(λ)/2 is strictly below −c.
/// Lean requires λ > 0, a differentiable normalized eigenbranch, a twice
/// differentiable Gram operator and the stated bounds on that branch.
/// A zero gap is invalid. Equality and exhausted slack are inconclusive.
#[must_use]
pub fn check_peak_curvature(bounds: PeakCurvature) -> HomStatus {
    if bounds.gap_floor == 0 {
        return HomStatus::InvalidScale;
    }
    let drop = bounds.fixed_drop as u128;
    let charge = bounds.target_charge as u128 + 2 * bounds.energy_cap as u128;
    if charge >= drop {
        return HomStatus::BracketFailed;
    }
    // Both factors fit in 64 bits. Doubling the residual square could need 129.
    let budget = (drop - charge) * bounds.gap_floor as u128;
    let residual = bounds.residual_cap as u128;
    let square = residual * residual;
    if square >= budget {
        return HomStatus::BracketFailed;
    }
    if square < budget - square {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

#[cfg(test)]
mod tests;
