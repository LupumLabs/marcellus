//! Word-only decision of `DeltaV = 2m + t` at one tolerance.
//!
//! Written for Aeneas capture: integer words, fixed arrays, slices of cell
//! words, plain structs and enums, counted `while` loops without early exits.
//! From the root `decide`, Charon and Aeneas translate it without refusals
//! and the emitted Lean elaborates; only the derived `bool` inequality is
//! external.
//!
//! Ranges. Admission gives `q <= 62` and `|w| < 2^62` for every evidence and
//! tolerance word. A product of two words, or of a word and `2^q`, is below
//! `2^124`; a stage-1 difference is below `2^125`. After re-rounding,
//! `0 <= t_lo <= t_hi <= E[s^2]_hi < 2^62` and `|m| <= 2^125`. With a variance
//! bound, `m` is clamped to the Cauchy-Schwarz radius `c <= 2^62` before any
//! square, so degree-two terms stay below `2^126`. Squaring the unclamped `m`
//! would instead need `q + 2k <= 62` for moments below `2^k`. Each operator
//! site below names the bound that keeps it inside `i128`.
//!
//! Emptiness means that no square-integrable slope pair on any probability
//! space has these moments; the named acquisition is not consulted, which is
//! the producer premise. Refused exactly, at stage-1 precision: reversed
//! intervals, a negative tolerance, a negative `v_hi` or `B^2`; `t_hi < 0`;
//! `t_hi = 0`, which pins `E s` to its endpoint nearest zero and `m` to zero,
//! unless `E r` times that endpoint meets `E[rs]`; and `v_hi = 0`, which pins
//! `m` to zero, unless some admitted `E s` has `E r E s` meeting `E[rs]` and
//! `(E s)^2 <= E[s^2]_hi`, compared as ratios below `2^124` over `2^62`.
//! Without `v_hi` every other box admits a source, so refusal is complete
//! there, as it is for balls and for `v_hi = 0`. With `v_hi > 0` the
//! Cauchy-Schwarz test runs on the outward box: sound, not complete; exact
//! detection needs about 251 bits and is not done here.

use super::*;

const LIMIT: i64 = EXPOSURE_COVARIANCE_WORD_LIMIT;

/// Outward `(m, t)` box over `2^q`, with `0 <= t[0] <= t[1] < 2^62`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Stage {
    pub(super) m: [i128; 2],
    pub(super) t: [i128; 2],
}

fn larger(a: i128, b: i128) -> i128 {
    if a < b { b } else { a }
}

fn smaller(a: i128, b: i128) -> i128 {
    if a < b { a } else { b }
}

fn admitted(word: i64) -> bool {
    -LIMIT < word && word < LIMIT
}

fn admit_bits(fractional_bits: u32) -> Result<(), ExposureRefusal> {
    if fractional_bits > EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS {
        return Err(ExposureRefusal::Range(ExposureWord::FractionalBits));
    }
    Ok(())
}

fn admit_interval(interval: [i64; 2], word: ExposureWord) -> Result<(), ExposureRefusal> {
    if !admitted(interval[0]) || !admitted(interval[1]) {
        return Err(ExposureRefusal::Range(word));
    }
    if interval[0] > interval[1] {
        return Err(ExposureRefusal::Malformed(word));
    }
    Ok(())
}

fn admit_upper(
    upper: i64,
    word: ExposureWord,
    sign: ExposureInconsistency,
) -> Result<(), ExposureRefusal> {
    if !admitted(upper) {
        return Err(ExposureRefusal::Range(word));
    }
    if upper < 0 {
        return Err(ExposureRefusal::Inconsistent(sign));
    }
    Ok(())
}

pub(super) fn admit_tolerance(tolerance: &ExposureTolerance) -> Result<(), ExposureRefusal> {
    admit_bits(tolerance.fractional_bits)?;
    if tolerance.numerator < 0 {
        return Err(ExposureRefusal::NegativeTolerance);
    }
    if tolerance.numerator >= LIMIT {
        return Err(ExposureRefusal::Range(ExposureWord::Tolerance));
    }
    Ok(())
}

pub(super) fn admit_moments(witness: &MomentEvidence) -> Result<(), ExposureRefusal> {
    admit_bits(witness.fractional_bits)?;
    admit_interval(witness.retained_mean, ExposureWord::RetainedMean)?;
    admit_interval(witness.omitted_mean, ExposureWord::OmittedMean)?;
    admit_interval(witness.cross, ExposureWord::Cross)?;
    admit_interval(witness.omitted_square, ExposureWord::OmittedSquare)?;
    match witness.retained_variance_upper {
        Some(upper) => admit_upper(
            upper,
            ExposureWord::RetainedVariance,
            ExposureInconsistency::RetainedVariance,
        ),
        None => Ok(()),
    }
}

pub(super) fn admit_ball(witness: &BallEvidence) -> Result<(), ExposureRefusal> {
    admit_bits(witness.fractional_bits)?;
    admit_upper(
        witness.retained_variance_upper,
        ExposureWord::RetainedVariance,
        ExposureInconsistency::RetainedVariance,
    )?;
    admit_upper(
        witness.omitted_variance_upper,
        ExposureWord::OmittedVariance,
        ExposureInconsistency::OmittedVariance,
    )
}

fn admit_evidence(evidence: &ExposureEvidence) -> Result<u32, ExposureRefusal> {
    match evidence {
        ExposureEvidence::Moments(witness) => {
            admit_moments(witness)?;
            Ok(witness.fractional_bits)
        }
        ExposureEvidence::Ball(witness) => {
            admit_ball(witness)?;
            Ok(witness.fractional_bits)
        }
    }
}

/// Literal equality of two cell sequences, every word of every cell.
fn same_cells(claim: &[ExposureCellWords], witness: &[ExposureCellWords]) -> bool {
    let mut same = claim.len() == witness.len();
    let mut index = 0;
    while same && index < claim.len() {
        same = claim[index] == witness[index];
        index += 1;
    }
    same
}

fn match_identity(
    claim: &ExposureIdentity,
    witness: &ExposureIdentity,
) -> Result<(), ExposureRefusal> {
    if claim.lineage.parameters != witness.lineage.parameters {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Parameters));
    }
    if !same_cells(&claim.lineage.cells, &witness.lineage.cells) {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Lineage));
    }
    if claim.mask != witness.mask {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Mask));
    }
    if claim.rectangle != witness.rectangle {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Rectangle));
    }
    if claim.shutter != witness.shutter {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Shutter));
    }
    if claim.direction != witness.direction {
        return Err(ExposureRefusal::Mismatch(ExposurePart::Direction));
    }
    Ok(())
}

/// Largest `r` with `r^2 <= x`, for `0 <= x < 2^126`.
pub(super) fn floor_sqrt(x: i128) -> i128 {
    // Invariant: low^2 <= x < high^2 and high - low = 2^(63 - index).
    let mut low: i128 = 0;
    let mut high: i128 = 1 << 63;
    let mut index = 0;
    while index < 63 {
        // middle < 2^63, so middle^2 < 2^126.
        let middle = low + ((high - low) >> 1);
        if middle * middle <= x {
            low = middle;
        } else {
            high = middle;
        }
        index += 1;
    }
    low
}

/// Least `r` with `x <= r^2`, for `0 <= x < 2^126`.
pub(super) fn ceil_sqrt(x: i128) -> i128 {
    let root = floor_sqrt(x);
    if root * root == x { root } else { root + 1 }
}

// Arithmetic shifts are floors. The operand is below 2^125 in magnitude.
fn floor_shift(x: i128, q: u32) -> i128 {
    x >> q
}

fn ceil_shift(x: i128, q: u32) -> i128 {
    -((-x) >> q)
}

fn widen(interval: [i64; 2]) -> [i128; 2] {
    [interval[0] as i128, interval[1] as i128]
}

/// Hull of `a b`; each product of two words is below `2^124`.
fn product(a: [i128; 2], b: [i128; 2]) -> [i128; 2] {
    let first = a[0] * b[0];
    let second = a[0] * b[1];
    let third = a[1] * b[0];
    let fourth = a[1] * b[1];
    [
        smaller(smaller(first, second), smaller(third, fourth)),
        larger(larger(first, second), larger(third, fourth)),
    ]
}

/// Hull of `b^2`, with zero inside when the interval straddles zero.
fn square(b: [i128; 2]) -> [i128; 2] {
    let low = b[0] * b[0];
    let high = b[1] * b[1];
    if b[0] >= 0 {
        [low, high]
    } else if b[1] <= 0 {
        [high, low]
    } else {
        [0, larger(low, high)]
    }
}

/// A nonnegative rational `num / den` with `0 <= num < 2^124`, `0 < den < 2^62`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ratio {
    pub(super) num: i128,
    pub(super) den: i128,
}

const fn word(value: i128) -> Ratio {
    Ratio { num: value, den: 1 }
}

/// `x <= y` exactly: floor quotients first, then the remainders crosswise,
/// which stay below `2^124`. Nonnegative operands make `/` and `%` floors.
pub(super) fn at_most(x: Ratio, y: Ratio) -> bool {
    let x_quotient = x.num / x.den;
    let y_quotient = y.num / y.den;
    if x_quotient != y_quotient {
        return x_quotient < y_quotient;
    }
    (x.num % x.den) * y.den <= (y.num % y.den) * x.den
}

/// `x^2 <= k` exactly for `x < 2^62` and `1 <= k < 2^124`.
pub(super) fn square_at_most(x: Ratio, k: i128) -> bool {
    let quotient = x.num / x.den;
    let remainder = x.num % x.den;
    let root = floor_sqrt(k);
    if quotient != root || remainder == 0 {
        return quotient <= root;
    }
    // (root + r/d)^2 <= k iff r^2 <= d (e d - 2 root r), e = k - root^2 <= 2 root.
    // e d and 2 root r are below 2^125; when 0 <= gap < r the product is below 2^124.
    let gap = (k - root * root) * x.den - 2 * root * remainder;
    if gap < 0 {
        return false;
    }
    if gap >= remainder {
        return true;
    }
    remainder * remainder <= gap * x.den
}

// `half_admits` stores its feasibility bit from these calls: a comparison
// stored in a `bool` can be elaborated as a `Prop` in the captured Lean.

/// Whether `low <= high`.
fn ordered(low: i128, high: i128) -> bool {
    low <= high
}

/// Whether `x >= 0`.
fn nonnegative(x: i128) -> bool {
    x >= 0
}

/// Whether `x <= 0`.
fn nonpositive(x: i128) -> bool {
    x <= 0
}

/// Whether some `b` in `[low, high]`, `0 <= low`, has `k1 b <= top`,
/// `k2 b >= bottom` and `b^2 <= limit`. Thresholds are kept as exact ratios.
fn half_admits(interval: [i128; 2], slopes: [i128; 2], target: [i128; 2], limit: i128) -> bool {
    let mut feasible = ordered(interval[0], interval[1]);
    let mut lower = word(interval[0]);
    let mut upper = word(interval[1]);
    // k1 b <= top.
    if slopes[0] > 0 {
        feasible = feasible && nonnegative(target[1]);
        let bound = Ratio {
            num: target[1],
            den: slopes[0],
        };
        if target[1] >= 0 && at_most(bound, upper) {
            upper = bound;
        }
    } else if slopes[0] == 0 {
        feasible = feasible && nonnegative(target[1]);
    } else if target[1] < 0 {
        let bound = Ratio {
            num: -target[1],
            den: -slopes[0],
        };
        if at_most(lower, bound) {
            lower = bound;
        }
    }
    // k2 b >= bottom.
    if slopes[1] > 0 {
        if target[0] > 0 {
            let bound = Ratio {
                num: target[0],
                den: slopes[1],
            };
            if at_most(lower, bound) {
                lower = bound;
            }
        }
    } else if slopes[1] == 0 {
        feasible = feasible && nonpositive(target[0]);
    } else {
        feasible = feasible && nonpositive(target[0]);
        let bound = Ratio {
            num: -target[0],
            den: -slopes[1],
        };
        if target[0] <= 0 && at_most(bound, upper) {
            upper = bound;
        }
    }
    // lower <= upper <= high < 2^62 before the square is tested.
    feasible && at_most(lower, upper) && square_at_most(lower, limit)
}

/// With `v = 0`, `m = 0` forces `E[rs] = E r E s`. Some admitted `E s` must
/// allow that with `(E s)^2 <= E[s^2]_hi`. Exact at stage-1 precision: each
/// half of the `E s` interval is reflected onto `[0, inf)` and cut by the
/// two linear conditions on the product interval.
pub(super) fn constant_retained_admits(witness: &MomentEvidence, scale: i128) -> bool {
    let a = widen(witness.retained_mean);
    let b = widen(witness.omitted_mean);
    let c = widen(witness.cross);
    // Words times 2^q: below 2^124.
    let target = [c[0] * scale, c[1] * scale];
    let limit = widen(witness.omitted_square)[1] * scale;
    let positive = b[1] >= 0 && half_admits([larger(b[0], 0), b[1]], [a[0], a[1]], target, limit);
    let negative =
        b[0] <= 0 && half_admits([larger(-b[1], 0), -b[0]], [-a[1], -a[0]], target, limit);
    positive || negative
}

/// The endpoint of `b` nearest zero, or zero inside it.
fn nearest_zero(b: [i128; 2]) -> i128 {
    if b[0] > 0 {
        b[0]
    } else if b[1] < 0 {
        b[1]
    } else {
        0
    }
}

/// Stage 1 is exact over `2^(2q)`: `m = E[rs] - E r E s` and
/// `t = E[s^2] - (E s)^2`. `t` is intersected with `[0, inf)` there, and
/// both are rounded outward to `2^q` by shifts, never by division. The two
/// zero-variance strata are decided at stage-1 precision before rounding.
pub(super) fn moment_stage(witness: &MomentEvidence) -> Result<Stage, ExposureRefusal> {
    let q = witness.fractional_bits;
    // q <= 62.
    let scale: i128 = 1 << q;
    let b = widen(witness.omitted_mean);
    let means = product(widen(witness.retained_mean), b);
    let spread = square(b);
    let cross = widen(witness.cross);
    let second = widen(witness.omitted_square);
    // Each term is below 2^124, each difference below 2^125.
    let m = [cross[0] * scale - means[1], cross[1] * scale - means[0]];
    let t_high = second[1] * scale - spread[0];
    if t_high < 0 {
        return Err(ExposureRefusal::Inconsistent(
            ExposureInconsistency::OmittedVariance,
        ));
    }
    if t_high == 0 {
        // E s is the endpoint nearest zero, t = 0 and m = 0, so E[rs] must
        // meet E r times that endpoint; the correction is then exactly zero.
        let pinned = product(widen(witness.retained_mean), [nearest_zero(b); 2]);
        if pinned[1] < cross[0] * scale || pinned[0] > cross[1] * scale {
            return Err(ExposureRefusal::Inconsistent(
                ExposureInconsistency::CauchySchwarz,
            ));
        }
        return Ok(Stage {
            m: [0, 0],
            t: [0, 0],
        });
    }
    // v_hi = 0 makes C r = 0.
    let constant = matches!(witness.retained_variance_upper, Some(0));
    if constant && !constant_retained_admits(witness, scale) {
        return Err(ExposureRefusal::Inconsistent(
            ExposureInconsistency::CauchySchwarz,
        ));
    }
    let m = if constant {
        [0, 0]
    } else {
        [floor_shift(m[0], q), ceil_shift(m[1], q)]
    };
    let t_low = larger(second[0] * scale - spread[1], 0);
    // spread[0] >= 0, so ceil(t_high / 2^q) <= second[1] < 2^62.
    Ok(Stage {
        m,
        t: [floor_shift(t_low, q), ceil_shift(t_high, q)],
    })
}

/// `2m + t` bounded termwise; `|2m| <= 2^126` and `t < 2^62`.
pub(super) fn independent(stage: &Stage) -> [i128; 2] {
    [2 * stage.m[0] + stage.t[0], 2 * stage.m[1] + stage.t[1]]
}

/// Exact range of `2m + t` over the box and `m^2 <= v t` (H17), rounded
/// outward. Only the upper bound `v` of the retained variance is used.
pub(super) fn joint(stage: &Stage, v: i128) -> Result<[i128; 2], ExposureRefusal> {
    let t = stage.t;
    // An empty box admits no source. Stage 1 and the ball never build one;
    // the guard keeps this function total on its own.
    if t[0] < 0 || t[0] > t[1] {
        return Err(ExposureRefusal::Inconsistent(
            ExposureInconsistency::OmittedVariance,
        ));
    }
    if stage.m[0] > stage.m[1] {
        return Err(ExposureRefusal::Inconsistent(
            ExposureInconsistency::CauchySchwarz,
        ));
    }
    // v, t[1] < 2^62.
    let radicand = v * t[1];
    let root = floor_sqrt(radicand);
    // For integers, m_lo <= sqrt(v t_hi) iff m_lo <= floor(sqrt(v t_hi)).
    if stage.m[0] > root || stage.m[1] < -root {
        return Err(ExposureRefusal::Inconsistent(
            ExposureInconsistency::CauchySchwarz,
        ));
    }
    // Clamping to [-c, c] with c = ceil(sqrt(v t_hi)) <= 2^62 changes no
    // feasible point, since every feasible t is at most t_hi.
    let reach = if root * root == radicand {
        root
    } else {
        root + 1
    };
    let low = larger(stage.m[0], -reach);
    let high = smaller(stage.m[1], reach);
    // U = t_hi + 2 min(m_hi, sqrt(v t_hi)); 2 high <= 2^63 and 4 v t_hi < 2^126.
    let upper = t[1] + smaller(2 * high, ceil_sqrt(4 * radicand));
    let lower = if v == 0 {
        t[0]
    } else {
        joint_lower(low, high, t, v)
    };
    Ok([lower, upper])
}

/// Least `g(t) = t + 2 max(low, -sqrt(v t))` over the feasible times, rounded
/// down, for `v > 0` and `-c <= low <= high <= c`. `g` is convex. For
/// `low >= 0` it increases, so the first feasible time is the minimum; for
/// `low < 0` its global minimum is at `min(v, low^2 / v)`. Either way the
/// minimum over the feasible interval lies at its first time, at `t_hi`, at
/// the tangent `t = v` or at the kink `t = low^2 / v`. Each candidate used is
/// feasible.
fn joint_lower(low: i128, high: i128, t: [i128; 2], v: i128) -> i128 {
    // Distance from zero to [low, high]; the first feasible time is
    // max(t_lo, gap^2 / v). gap <= c, so gap^2 <= 2^124; v t_lo < 2^124.
    let gap = if low > 0 {
        low
    } else if high < 0 {
        -high
    } else {
        0
    };
    let mut least = if gap * gap > v * t[0] {
        kink_value(gap, low, v)
    } else {
        time_value(t[0], low, v)
    };
    least = smaller(least, time_value(t[1], low, v));
    if t[0] <= v && v <= t[1] && gap <= v {
        least = smaller(least, time_value(v, low, v));
    }
    // low^2 <= c^2 <= 2^124.
    if low < 0 && v * t[0] <= low * low && low * low <= v * t[1] {
        least = smaller(least, kink_value(-low, low, v));
    }
    least
}

/// `floor(g(time))` at an integer time below `2^62`.
fn time_value(time: i128, low: i128, v: i128) -> i128 {
    // low >= -sqrt(v time) iff low >= 0 or low^2 <= v time; 4 v time < 2^126.
    if low >= 0 || low * low <= v * time {
        time + 2 * low
    } else {
        time - ceil_sqrt(4 * v * time)
    }
}

/// `floor(g(root^2 / v))`, where `sqrt(v t) = root` for `0 <= root <= 2^62`.
fn kink_value(root: i128, low: i128, v: i128) -> i128 {
    // root^2 >= 0 and v > 0, so `/` is the floor.
    root * root / v + 2 * larger(low, -root)
}

/// Outward interval of `DeltaV` from admitted evidence.
pub(super) fn interval(evidence: &ExposureEvidence) -> Result<[i128; 2], ExposureRefusal> {
    match evidence {
        ExposureEvidence::Moments(witness) => {
            let stage = moment_stage(witness)?;
            match witness.retained_variance_upper {
                Some(upper) => joint(&stage, upper as i128),
                None => Ok(independent(&stage)),
            }
        }
        ExposureEvidence::Ball(witness) => {
            // The ball is the joint range with m unconstrained and t in [0, B^2].
            let v = witness.retained_variance_upper as i128;
            let t_high = witness.omitted_variance_upper as i128;
            // v, B^2 < 2^62.
            let reach = ceil_sqrt(v * t_high);
            joint(
                &Stage {
                    m: [-reach, reach],
                    t: [0, t_high],
                },
                v,
            )
        }
    }
}

pub(super) fn verdict(lower: i128, upper: i128, tolerance: i128) -> ExposureVerdict {
    if -tolerance <= lower && upper <= tolerance {
        ExposureVerdict::Accept
    } else if upper < -tolerance || lower > tolerance {
        ExposureVerdict::Violation
    } else {
        ExposureVerdict::Unresolved
    }
}

/// The kernel's result: the claim and witness stay with the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Outcome {
    pub(super) interval: ExposureInterval,
    pub(super) verdict: ExposureVerdict,
}

/// Root of the decision: literal identity, admitted words, outward interval.
/// Both sides are read in place; no identity word is copied.
pub(super) fn decide(
    claim: &ExposureClaim,
    witness: &ExposureWitness,
) -> Result<Outcome, ExposureRefusal> {
    admit_tolerance(&claim.tolerance)?;
    match_identity(&claim.identity, &witness.identity)?;
    let fractional_bits = admit_evidence(&witness.evidence)?;
    if fractional_bits != claim.tolerance.fractional_bits {
        return Err(ExposureRefusal::Scale);
    }
    let bounds = interval(&witness.evidence)?;
    Ok(Outcome {
        interval: ExposureInterval {
            fractional_bits,
            lower: bounds[0],
            upper: bounds[1],
        },
        verdict: verdict(bounds[0], bounds[1], claim.tolerance.numerator as i128),
    })
}
