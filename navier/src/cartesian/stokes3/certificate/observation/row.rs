//! The certified sharp terminal row of one traction component, its
//! analytic tail and its first consumer.
//!
//! For a patch `P` with axis `a`, sign `s`, physical spans `H_b`, `H_c` and
//! area `H_b H_c`, the reference `v = v(T)` (the curve's terminal node) and
//! a component `i`, Lean `Observation.row` is
//!
//! ```text
//! row_l = s i nu W_l (kappa_(l,a) e_i + kappa_(l,i) e_a)
//!       + [i = a] 2 s sum_(m in supp v, m+l != 0) W_(m+l) (kappa_(m+l) . v_m) kappa_(m+l)/|kappa_(m+l)|^2
//! W_l   = area e^(2 pi i tau(l)) S(l_b, h_b) S(l_c, h_c),   S(n, h) = sin(pi n h)/(pi n h),  S(0, h) = 1
//! tau(l) = l_a plane + l_b (s_b + h_b/2) + l_c (s_c + h_c/2)                          (turns)
//! ```
//!
//! Lean's `patchIntegral`, with `h` and the starts in turns. Row `m` of the
//! curve is the physical mode `l = K m` with coefficient
//! `-i b_m e^(2 pi i m . phi)` and its conjugate at `-l`.
//! [`RowSupCertificate`] bounds `M >= ||leray_l row_l|| e^(-rho |kappa_l|)`
//! for every lattice mode `l != 0`: `Mbox` by enumeration of the box
//! `|l_a| <= N_a` in the integer kernel (`row/kernel.rs`), and beyond it the
//! tail `T`, so `M = max(Mbox, T)`. These are the hypotheses `box` and the
//! tail of Lean `Tail.bridge_row_of_box` (normal, `i = a`) and
//! `Tail.bridge_row_tangent_of_box` (tangential):
//!
//! ```text
//! normal      T = (4 nu sqrt(H_b^2 + H_c^2) + 2 area H0/(K - Mv)) e^(-rho K),   Mv < K
//! tangential  T = nu area K e^(-rho K),                                          1/rho <= K
//! ```
//!
//! with `Mv >= max |kappa_m|` (the curve's radii) and
//! `H0 >= sum_(signed m) |kappa_m| |v_m|`. The box half-widths are the least
//! `N_a` with `K L_a < 2 (157/50) (N_a + 1)`, Lean `cutoff_lt_of_not_inBox`.
//! Only `Lambda = K Z^3` is enumerated: `u - v` lives there
//! (`Lattice.lean`), so rows off `Lambda` pair to zero; the box hypothesis
//! restricted to `Lambda` is what the lattice lemma consumes.
//!
//! Enclosures. Rationals and the curve's dyadics enter the kernel as outward
//! fixed-point intervals in units of `2^-48`. Phases go through the extracted
//! `free_surface::phase::evaluate` at the dyadic floor of the turn, divided by
//! `sqrt 2` and padded by one unit as the patch weights do. Since
//! `tau(m + l) = tau(m) + tau(l)` and `|e^(2 pi i tau(l))| = 1`, only the
//! support's phases are evaluated: `v~_m = e^(2 pi i tau(m)) v_m`. The sinc
//! tables keep their exact zeros where `n h` is a nonzero integer. The Q48
//! pi endpoints are proved in Lean by `FreeSurfacePhaseTaylor.pi_q48_bounds`.
//!
//! Only the normal row reads `v`; a tangential row is the viscous row alone
//! (Lean `row_tangent`), so its kernel frame carries no support.
//!
//! Consumer. At a certified radius `A_rho(u - v) <= r` (Lean
//! `bridge_row_of_checks`) a component is within `M r + area r^2/2`
//! (normal) or `M r` (tangential). The `1/2` is Lean
//! `Pressure.pressure_diag_le`, which needs a finite, solenoidal, mean-zero
//! error and no [`super::super::FieldClass::Real`]: the cross pressures,
//! where the real multiplier of `pressure_sub_le_real` would enter, sit
//! inside the exact row. [`RowBridge`] combines the normal bound with a bound
//! on the two tangents together. Pressure acts along the normal, so Lean
//! `Trace.viscous_trace_le` gives a joint tangential bound `area nu r/(e_lo rho)`
//! with the pinned Euler lower bound. The bridge chooses the smaller admitted
//! Euclidean radius from the joint or separate tangential bounds. An opted-in
//! mode-defect ledger also allows the heat-damped bound of Lean
//! `HeatReal.exists_through_original_rows`. The bridge binds to one [`ReferencedChain`]
//! through the terminal coefficient enclosures and provenance digest and
//! carries `Conditional` evidence.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::continuation::pinned_euler_lower;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::identity::{ProblemId, SupportId, SurfaceId};
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::problem::{FieldClass, GaugeRule, TerminalProblem3};
use super::super::reference::{ExactTerminalNode, ReferenceCurve, ReferencedChain};
use super::super::support::SupportLattice;
use super::super::surface::SharpSurface3;
use super::super::verdict::{SupplierEvidence, admitted};
use super::round_outward;
use crate::cartesian::{Axis3, ExactRational3, RationalTurn3, TurnSpan3};
use crate::free_surface::phase::{self, Q48Interval, TurnCoordinate};
use std::cmp::Ordering;
use std::sync::Arc;

mod heat;
mod kernel;
mod mixed;
#[cfg(test)]
mod mixed_core;
#[cfg(test)]
mod reference_normal;

use kernel::{FRACTION, Frame, ONE, ROW_BOX, VALUE};

/// Largest admitted row work: box points, times one plus the signed
/// support on the normal component.
pub const ROW_WORK: u64 = 1 << 28;

/// Order of the tail's `e^(-x) <= 1/T_n(x)`, `T_n(x) = sum_(k < n) x^k/k!`.
const TAIL_ORDER: u32 = 32;
/// Fractional bits of the tail's lowered `rho K` and of `e^(-rho K)` above.
const TAIL_BITS: u32 = 128;
/// Fractional bits of the composed radius, rounded up.
const ROOT_BITS: u32 = 160;
/// `ROOT_LO/2^48 < sqrt 2 < (ROOT_LO + 1)/2^48`.
const ROOT_LO: i128 = 398_065_729_532_860;
const _: () =
    assert!(ROOT_LO * ROOT_LO < 2 * ONE * ONE && 2 * ONE * ONE < (ROOT_LO + 1) * (ROOT_LO + 1));

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// The cutoff `K` and the box it derives on one problem's lengths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowPlan {
    problem: ProblemId,
    cutoff: CertificateRational,
    half_widths: [u32; 3],
}

/// `ceil(x)` for `x >= 0`, when it fits `u64`.
fn ceiling(x: &CertificateRational) -> Option<u64> {
    let up = x.dyadic_ceiling(0).ok()?;
    let (_, n, d) = up.narrow_parts()?;
    if d != 1 {
        return None;
    }
    u64::try_from(n).ok()
}

impl RowPlan {
    /// `N_a = floor(25 K L_a/157)`, the least natural with
    /// `K L_a < 2 (157/50) (N_a + 1)`. Refusals: `K` wider than
    /// `OPERAND_BITS` (`OperandWidth`), `K <= 0` (`NonPositiveCutoff`), a
    /// half-width above `2^12` or more than [`ROW_WORK`] box points
    /// (`RowWork`).
    pub fn new(
        problem: &TerminalProblem3,
        cutoff: CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        admitted(&cutoff)?;
        if cutoff.is_negative() || cutoff.is_zero() {
            return Err(CertificateRefusal::NonPositiveCutoff);
        }
        let ratio = CertificateRational::new(25, 157)?;
        let mut half_widths = [0_u32; 3];
        let mut points = 1_u64;
        for (slot, length) in half_widths.iter_mut().zip(problem.lengths()) {
            let y = cutoff
                .multiply(&CertificateRational::exact(length))?
                .multiply(&ratio)?;
            let up = ceiling(&y).ok_or(CertificateRefusal::RowWork)?;
            let exact = CertificateRational::new(i128::from(up), 1)? == y;
            let n = if exact { up } else { up - 1 };
            if n > ROW_BOX as u64 {
                return Err(CertificateRefusal::RowWork);
            }
            *slot = n as u32;
            points *= 2 * n + 1;
        }
        if points > ROW_WORK {
            return Err(CertificateRefusal::RowWork);
        }
        Ok(Self {
            problem: problem.id().clone(),
            cutoff,
            half_widths,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `K`, in 1/m.
    pub fn cutoff(&self) -> &CertificateRational {
        &self.cutoff
    }
    /// `N`.
    pub fn half_widths(&self) -> [u32; 3] {
        self.half_widths
    }
}

/// `M >= sup_(l in Lambda, l != 0) ||leray_l row_l|| e^(-rho |kappa_l|)` for
/// one component of one patch along one reference, with its finite and tail
/// parts. [`RowSupCertificate::certify_with_heat`] can retain a bounded
/// normal-row heat payload. Cloning such a certificate copies its heat
/// bins and at most 3008 defect rows. A mixed certificate additionally
/// clones its bounded input columns and cell bounds and shares the curve's
/// lineage. Independently admitted traces do not compare equal for that path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowSupCertificate {
    problem: ProblemId,
    surface: SurfaceId,
    component: Axis3,
    normal: bool,
    support: SupportId,
    digest: [u8; 32],
    terminal: Arc<[[Enclosure; 3]]>,
    analytic_radius: CertificateRational,
    cutoff: CertificateRational,
    half_widths: [u32; 3],
    reference_radius: CertificateRational,
    reference_moment: CertificateRational,
    finite: CertificateRational,
    peak: [i64; 3],
    tail: CertificateRational,
    bound: CertificateRational,
    modes: u64,
    heat: Option<kernel::HeatRows>,
    mixed: Option<mixed::Rows>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeatPolicy {
    Static,
    Heat,
    Mixed,
}

/// `[floor(x 2^48), ceil(x 2^48)]`; `Capacity` beyond `u128`.
pub(in crate::cartesian::stokes3::certificate) fn fixed(
    x: &CertificateRational,
) -> Result<[i128; 2], CertificateRefusal> {
    let magnitude = x.absolute();
    let up = magnitude.dyadic_ceiling(FRACTION)?;
    let (_, n, d) = up.narrow_parts().ok_or(CertificateRefusal::Capacity)?;
    let units = n
        .checked_mul((1_u128 << FRACTION) / d)
        .and_then(|u| i128::try_from(u).ok())
        .ok_or(CertificateRefusal::Capacity)?;
    let below = if up == magnitude { units } else { units - 1 };
    Ok(if x.is_negative() {
        [-units, -below]
    } else {
        [below, units]
    })
}

/// The enclosure's endpoints, outward in units of `2^-48`.
fn fixed_enclosure(x: &Enclosure) -> Result<[i128; 2], CertificateRefusal> {
    Ok([
        fixed(&x.lower().to_rational()?)?[0],
        fixed(&x.upper().to_rational()?)?[1],
    ])
}

fn narrow(x: [i128; 2]) -> Result<[i64; 2], CertificateRefusal> {
    let lo = i64::try_from(x[0]).map_err(|_| CertificateRefusal::Capacity)?;
    let hi = i64::try_from(x[1]).map_err(|_| CertificateRefusal::Capacity)?;
    Ok([lo, hi])
}

/// `floor(2^64 frac(k n/d))` for `0 < d < 2^40`.
fn word(k: i128, n: u64, d: u64) -> u64 {
    let d = u128::from(d);
    let k = k.rem_euclid(d as i128) as u128;
    let residue = k * u128::from(n) % d;
    // `residue < d < 2^40`, so the shift fits.
    ((residue << 64) / d) as u64
}

/// `x/sqrt 2`, outward, then one unit wider: the word underestimates the
/// exact turn by less than `2^-60`, which moves cosine and sine by less than
/// `2 pi 2^-60 < 2^-48`.
fn normalized(x: Q48Interval) -> [i128; 2] {
    let divide = |n: i128, upper: bool| {
        let d = if (n >= 0) == upper {
            ROOT_LO
        } else {
            ROOT_LO + 1
        };
        if upper {
            kernel::ceil_div(n * ONE, d)
        } else {
            kernel::floor_div(n * ONE, d)
        }
    };
    let lower = divide(i128::from(x.lower_q48()), false) - 1;
    let upper = divide(i128::from(x.upper_q48()), true) + 1;
    [lower.max(-ONE), upper.min(ONE)]
}

/// `[cos, sin]` of `2 pi word/2^64`, enclosing the exact turn the word
/// floors.
pub(in crate::cartesian::stokes3::certificate) fn phase_of(word: u64) -> [[i128; 2]; 2] {
    let pair = phase::evaluate(
        [1, 0],
        [
            TurnCoordinate::from_word(word),
            TurnCoordinate::from_word(0),
        ],
    );
    [normalized(pair.cosine()), normalized(pair.sine())]
}

/// The patch midpoint contribution is five wrapped floors. With the three
/// raw-mode floors the total error is below 8 * 2^-64, within the phase pad.
fn midpoint_word(patch: crate::cartesian::PeriodicPatch3, frequency: [i64; 3]) -> u64 {
    let a = patch.axis().index();
    let plane = patch.plane();
    let starts = patch.starts();
    let spans = patch.spans();
    let mut turn = word(
        i128::from(frequency[a]),
        u64::from(plane.numerator()),
        u64::from(plane.denominator()),
    );
    for t in 0..2 {
        let l = i128::from(frequency[(a + 1 + t) % 3]);
        turn = turn.wrapping_add(word(
            l,
            u64::from(starts[t].numerator()),
            u64::from(starts[t].denominator()),
        ));
        turn = turn.wrapping_add(word(
            l,
            u64::from(spans[t].numerator()),
            2 * u64::from(spans[t].denominator()),
        ));
    }
    turn
}

fn raw_phase_word(raw: [i32; 3], phases: [RationalTurn3; 3]) -> u64 {
    let mut turn = 0_u64;
    for i in 0..3 {
        let m = raw[i];
        let phase = phases[i];
        turn = turn.wrapping_add(word(
            i128::from(m),
            u64::from(phase.numerator()),
            u64::from(phase.denominator()),
        ));
    }
    turn
}

/// The three original sine-phase words in problem order.
fn problem_phases(problem: &TerminalProblem3) -> [RationalTurn3; 3] {
    let [first, second, third] = *problem.modes();
    [
        first.sine().phase(),
        second.sine().phase(),
        third.sine().phase(),
    ]
}

/// `x/d` for a positive interval `d`, outward.
fn over(x: [i128; 2], d: [i128; 2]) -> [i128; 2] {
    let lower = if x[0] >= 0 { d[1] } else { d[0] };
    let upper = if x[1] >= 0 { d[0] } else { d[1] };
    [
        kernel::floor_div(x[0], lower),
        kernel::ceil_div(x[1], upper),
    ]
}

/// `S(n, h) = sin(pi n h)/(pi n h)` for `|n| <= extent`, at index
/// `n + extent`: exactly one at `n = 0` and exactly zero where `n h` is a
/// nonzero integer. The caller bounds `extent` by [`kernel::shape`] first.
fn sinc_table(
    span: TurnSpan3,
    extent: i64,
    pi: [i128; 2],
) -> Result<Vec<[i64; 2]>, CertificateRefusal> {
    let mut out = Vec::new();
    for n in -extent..=extent {
        let value = sinc_fixed(n, span, pi)?;
        out.push(value);
    }
    Ok(out)
}

/// A single sinc enclosure, also used for defect modes outside the row box.
/// For an i64 frequency and u32 span parts, `|n| p` fits in u128.
fn sinc_fixed(n: i64, span: TurnSpan3, pi: [i128; 2]) -> Result<[i64; 2], CertificateRefusal> {
    if n == 0 {
        return narrow([ONE, ONE]);
    }
    let size = n.unsigned_abs();
    let (p, q) = (u64::from(span.numerator()), u64::from(span.denominator()));
    if (u128::from(size) * u128::from(p)).is_multiple_of(u128::from(q)) {
        return Ok([0, 0]);
    }
    // `sin(pi |n| p/q)` at the turn `|n| p/(2q)`.
    let size = i128::from(size);
    let [_, sine] = phase_of(word(size, p, 2 * q));
    let capacity = || CertificateRefusal::Capacity;
    let times = |x: i128, y: i128| x.checked_mul(y).ok_or_else(capacity);
    let scale = [times(pi[0], size)?, times(pi[1], size)?];
    let t = over([times(sine[0], ONE)?, times(sine[1], ONE)?], scale);
    let q = i128::from(q);
    let p = i128::from(p);
    let s = over([times(t[0], q)?, times(t[1], q)?], [p, p]);
    narrow([s[0].max(-ONE), s[1].min(ONE)])
}

fn least_common_multiple(a: i128, b: i128) -> Option<i128> {
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (a / x).checked_mul(b)
}

fn common_period(lengths: [ExactRational3; 3]) -> Result<i128, CertificateRefusal> {
    let mut period = 1_i128;
    for length in lengths {
        period = least_common_multiple(period, length.numerator())
            .ok_or(CertificateRefusal::Capacity)?;
    }
    Ok(period)
}

fn frequency_factor(length: ExactRational3, period: i128) -> Result<i64, CertificateRefusal> {
    let c = (period / length.numerator())
        .checked_mul(length.denominator())
        .ok_or(CertificateRefusal::Capacity)?;
    i64::try_from(c).map_err(|_| CertificateRefusal::Capacity)
}

fn frequency_factors(
    lengths: [ExactRational3; 3],
    period: i128,
) -> Result<[i64; 3], CertificateRefusal> {
    Ok([
        frequency_factor(lengths[0], period)?,
        frequency_factor(lengths[1], period)?,
        frequency_factor(lengths[2], period)?,
    ])
}

/// `c` and `P` with `l_a/L_a = c_a l_a/P`: `P = lcm(n_a)` for
/// `L_a = n_a/d_a`.
fn frequency_scale(lengths: [ExactRational3; 3]) -> Result<([i64; 3], i64), CertificateRefusal> {
    let period = common_period(lengths)?;
    let scale = frequency_factors(lengths, period)?;
    let period = i64::try_from(period).map_err(|_| CertificateRefusal::Capacity)?;
    Ok((scale, period))
}

/// `pi` enclosed in units of `2^-48` (Lean `FreeSurfacePhaseTaylor.pi_q48_bounds`).
const fn pi_fixed() -> Result<[i128; 2], CertificateRefusal> {
    Ok([884_279_719_003_555, 884_279_719_003_556])
}

fn sum(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

fn times(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

/// `(Mv, H0)`: the largest radius and `2 sum_m r_m |b_m(T)|`, rounded up.
fn moments(
    nodes: &[[Enclosure; 3]],
    radii: &[Dyadic],
) -> Result<(CertificateRational, CertificateRational), CertificateRefusal> {
    let mut reach = Dyadic::ZERO;
    let mut moment = Dyadic::ZERO;
    for (b, r) in nodes.iter().zip(radii) {
        reach = reach.max(*r);
        let mut square = Dyadic::ZERO;
        for x in b {
            let m = x.magnitude_upper();
            square = sum(square, times(m, m)?)?;
        }
        moment = sum(moment, times(*r, square.sqrt_upper()?)?)?;
    }
    let twice = Enclosure::point(moment).shifted(1)?.upper();
    Ok((reach.to_rational()?, twice.to_rational()?))
}

/// An upper of `e^(-x)` for `x >= 0`: `1/T_n(x')` at the dyadic floor `x'`
/// of `min(x, 64)`, rounded up to a multiple of `2^-128`.
fn decay_upper(x: &CertificateRational) -> Result<CertificateRational, CertificateRefusal> {
    let cap = CertificateRational::new(64, 1)?;
    let x = if x.compare(&cap)? == Ordering::Greater {
        cap
    } else {
        x.clone()
    };
    let up = x.dyadic_ceiling(TAIL_BITS)?;
    let lowered = if up == x {
        x
    } else {
        up.subtract(&CertificateRational::from_dyadic(
            false,
            1,
            -(TAIL_BITS as i32),
        )?)?
    };
    let taylor = lowered.taylor_lower(TAIL_ORDER)?;
    let inverse = taylor
        .reciprocal()
        .unwrap_or_else(|| unreachable!("T_n(x) >= 1"));
    inverse.dyadic_ceiling(TAIL_BITS)
}

/// The physical spans `H_b = L_b h_b`, `H_c = L_c h_c`.
fn physical_spans(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
) -> Result<[CertificateRational; 2], CertificateRefusal> {
    let lengths = problem.lengths();
    let a = surface.axis().index();
    let spans = surface.patch().spans();
    let mut out = [CertificateRational::zero(), CertificateRational::zero()];
    for (t, slot) in out.iter_mut().enumerate() {
        let length = CertificateRational::exact(lengths[(a + 1 + t) % 3]);
        *slot = length.multiply(&CertificateRational::turn_span(
            spans[t].numerator(),
            spans[t].denominator(),
        ))?;
    }
    Ok(out)
}

/// The original exact-rational viscosity interval, outward in Q48 units.
fn viscosity_fixed(viscosity: ExactRational3, period: i64) -> Result<[i64; 2], CertificateRefusal> {
    let nu = CertificateRational::exact(viscosity);
    let p = CertificateRational::new(i128::from(period), 1)?;
    let inverse = p
        .reciprocal()
        .unwrap_or_else(|| unreachable!("P is positive"));
    let two_over = inverse.multiply(&CertificateRational::new(2, 1)?)?;
    let low = nu.multiply(&pinned_pi_lower())?.multiply(&two_over)?;
    let high = nu.multiply(&pinned_pi_upper())?.multiply(&two_over)?;
    narrow([fixed(&low)?[0], fixed(&high)?[1]])
}

type FrameValue3 = [[i64; 4]; 3];
type FrameCatalogue3 = (Vec<[i64; 3]>, Vec<FrameValue3>);

struct FramePhase3 {
    patch: crate::cartesian::PeriodicPatch3,
    input_phases: [RationalTurn3; 3],
}

impl FramePhase3 {
    fn new(surface: &SharpSurface3, problem: &TerminalProblem3) -> Self {
        let patch = surface.patch();
        let input_phases = problem_phases(problem);
        Self {
            patch,
            input_phases,
        }
    }
}

fn frame_adjugate_row(entries: &[i128; 3]) -> Result<[i64; 3], CertificateRefusal> {
    let to64 = |x: i128| i64::try_from(x).map_err(|_| CertificateRefusal::Capacity);
    Ok([to64(entries[0])?, to64(entries[1])?, to64(entries[2])?])
}

fn frame_adjugate(entries: &[[i128; 3]; 3]) -> Result<[[i64; 3]; 3], CertificateRefusal> {
    Ok([
        frame_adjugate_row(&entries[0])?,
        frame_adjugate_row(&entries[1])?,
        frame_adjugate_row(&entries[2])?,
    ])
}

fn frame_frequency_row(row: &[i64; 3], m: &[i32; 3]) -> Result<i64, CertificateRefusal> {
    let mut slot = 0_i64;
    slot = row[0]
        .checked_mul(i64::from(m[0]))
        .and_then(|term| slot.checked_add(term))
        .ok_or(CertificateRefusal::Capacity)?;
    slot = row[1]
        .checked_mul(i64::from(m[1]))
        .and_then(|term| slot.checked_add(term))
        .ok_or(CertificateRefusal::Capacity)?;
    slot = row[2]
        .checked_mul(i64::from(m[2]))
        .and_then(|term| slot.checked_add(term))
        .ok_or(CertificateRefusal::Capacity)?;
    Ok(slot)
}

fn frame_frequency(matrix: &[[i64; 3]; 3], m: &[i32; 3]) -> Result<[i64; 3], CertificateRefusal> {
    Ok([
        frame_frequency_row(&matrix[0], m)?,
        frame_frequency_row(&matrix[1], m)?,
        frame_frequency_row(&matrix[2], m)?,
    ])
}

fn frame_turn(m: &[i32; 3], l: &[i64; 3], phase: &FramePhase3) -> u64 {
    raw_phase_word(*m, phase.input_phases).wrapping_add(midpoint_word(phase.patch, *l))
}

fn frame_values(
    b: &[Enclosure; 3],
    cosine: [i128; 2],
    sine: [i128; 2],
) -> Result<(FrameValue3, FrameValue3), CertificateRefusal> {
    let mut v = [[0_i64; 4]; 3];
    let mut conjugate = [[0_i64; 4]; 3];
    for (k, x) in b.iter().enumerate() {
        let x = fixed_enclosure(x)?;
        // The kernel's cap, before any product: `|x| |sin| <= 2^104`.
        if x[0] < -VALUE || x[1] > VALUE {
            return Err(CertificateRefusal::Capacity);
        }
        // `v~ = -i b e^(2 pi i theta) = b sin - i b cos`.
        let re = narrow(kernel::rounded(kernel::product(x, sine)))?;
        let cos = narrow(kernel::rounded(kernel::product(x, cosine)))?;
        let negated = [-cos[1], -cos[0]];
        v[k] = [re[0], re[1], negated[0], negated[1]];
        conjugate[k] = [re[0], re[1], cos[0], cos[1]];
    }
    Ok((v, conjugate))
}

fn frame_mode(
    m: &[i32; 3],
    b: &[Enclosure; 3],
    matrix: &[[i64; 3]; 3],
    phase: &FramePhase3,
) -> Result<([i64; 3], FrameValue3, FrameValue3), CertificateRefusal> {
    let l = frame_frequency(matrix, m)?;
    if l[0].checked_neg().is_none() || l[1].checked_neg().is_none() || l[2].checked_neg().is_none()
    {
        return Err(CertificateRefusal::Capacity);
    }
    let turn = frame_turn(m, &l, phase);
    // Eight floors, each below the exact part by less than `2^-64`.
    let [cosine, sine] = phase_of(turn);
    let (v, conjugate) = frame_values(b, cosine, sine)?;
    Ok((l, v, conjugate))
}

fn frame_catalogue_rows(
    modes: &[[i32; 3]],
    terminal: &[[Enclosure; 3]],
    matrix: &[[i64; 3]; 3],
    phase: &FramePhase3,
    normal: bool,
) -> Result<FrameCatalogue3, CertificateRefusal> {
    let mut frequencies = Vec::new();
    let mut values = Vec::new();
    let count = modes.len().min(terminal.len());
    let mut index = 0;
    while index < count {
        if normal {
            let m = modes[index];
            let b = terminal[index];
            if !(b[0].lower().is_zero()
                && b[0].upper().is_zero()
                && b[1].lower().is_zero()
                && b[1].upper().is_zero()
                && b[2].lower().is_zero()
                && b[2].upper().is_zero())
            {
                let (l, v, conjugate) = frame_mode(&m, &b, matrix, phase)?;
                frequencies.push(l);
                values.push(v);
                frequencies.push(l.map(|x| -x));
                values.push(conjugate);
            }
        }
        index += 1;
    }
    Ok((frequencies, values))
}

fn frame_catalogue(
    curve: &ReferenceCurve,
    matrix: &[[i64; 3]; 3],
    phase: &FramePhase3,
    component: Axis3,
) -> Result<FrameCatalogue3, CertificateRefusal> {
    // Only the normal row carries the pressure row, so only it reads `v`.
    let normal = component.index() == phase.patch.axis().index();
    let modes = curve.modes();
    let terminal = curve.terminal_node();
    frame_catalogue_rows(modes, terminal, matrix, phase, normal)
}

/// The kernel's integer data for one component.
fn frame(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    curve: &ReferenceCurve,
    support: &SupportLattice,
    component: Axis3,
    plan: &RowPlan,
    pi: [i128; 2],
) -> Result<Frame, CertificateRefusal> {
    let (scale, period) = frequency_scale(problem.lengths())?;
    let half = plan.half_widths.map(i64::from);
    let to64 = |x: i128| i64::try_from(x).map_err(|_| CertificateRefusal::Capacity);
    let adjugate = frame_adjugate(support.adjugate())?;
    let determinant = to64(support.determinant().abs())?;
    let phase = FramePhase3::new(surface, problem);
    let a = phase.patch.axis().index();
    let spans = phase.patch.spans();
    let matrix = support.matrix();
    let (frequencies, values) = frame_catalogue(curve, matrix, &phase, component)?;
    // Every size the tables depend on, refused before they are allocated.
    let extent = kernel::shape(a, component.index(), half, scale, &frequencies)?;
    let sinc = [
        sinc_table(spans[0], extent[0], pi)?,
        sinc_table(spans[1], extent[1], pi)?,
    ];
    let viscous = viscosity_fixed(problem.viscosity(), period)?;
    let decay = fixed(&curve.analytic_radius().multiply(&pinned_pi_lower())?)?[0];
    Ok(Frame {
        scale,
        period,
        half,
        adjugate,
        determinant,
        axis: a,
        component: component.index(),
        support: frequencies,
        values,
        sinc,
        extent,
        viscous,
        decay: to64(decay)?,
    })
}

/// The positive residual catalogue is available before its per-cell values.
/// Optional modes outside the checked box retain the static normal allowance.
fn normal_heat_modes(
    support: &SupportLattice,
    half_widths: [i64; 3],
) -> Result<Option<kernel::DefectRows>, CertificateRefusal> {
    use super::super::support::SUPPORT_ORDER;
    let order = 2 * support.order();
    if order > SUPPORT_ORDER {
        return Ok(None);
    }
    let matrix = support.matrix();
    let n = i64::from(order);
    // The maximum of |(K m)_a| on |m|_1 <= 2N is attained at a signed axis mode.
    for (row, half) in matrix.iter().zip(half_widths) {
        let reach = row[0].abs().max(row[1].abs()).max(row[2].abs()) * n;
        if reach > half {
            return Ok(None);
        }
    }
    let mut frequencies = Vec::new();
    // The signed 3D integer l¹ ball, with zero removed and paired by sign.
    let size = order as usize;
    let count = size * (2 * size * size + 3 * size + 4) / 3;
    frequencies
        .try_reserve_exact(count)
        .map_err(|_| CertificateRefusal::Capacity)?;
    // First nonzero raw coordinate positive, the ledger's convention.
    for m0 in 0..=n {
        let n1 = n - m0;
        let lo1 = if m0 == 0 { 0 } else { -n1 };
        for m1 in lo1..=n1 {
            let n2 = n1 - m1.abs();
            let lo2 = if m0 == 0 && m1 == 0 { 1 } else { -n2 };
            for m2 in lo2..=n2 {
                let m = [m0, m1, m2];
                // |m|_1 <= 16 and the matrix entries are i32 frequencies.
                let l = std::array::from_fn(|a| (0..3).map(|j| matrix[a][j] * m[j]).sum());
                if frequencies.len() == count {
                    return Err(CertificateRefusal::Capacity);
                }
                frequencies.push((kernel::signed_key(l), kernel::DefectRow::EMPTY));
            }
        }
    }
    if frequencies.len() != count {
        return Err(CertificateRefusal::Capacity);
    }
    frequencies.sort_unstable_by_key(|entry| entry.0);
    Ok(Some(frequencies))
}

impl RowSupCertificate {
    /// Runs the kernel on `component` of `surface` along the terminal node
    /// of `curve`, at the curve's `rho` and the plan's cutoff. Refusals in
    /// order: a surface or plan of another problem (`ProblemMismatch`); a
    /// curve of another problem or support (`ReferenceMismatch`); on the
    /// normal `K <= Mv` (`CutoffBelowReference`), on a tangent `rho K < 1`
    /// (`CutoffBelowDecay`); more than [`ROW_WORK`] box terms (`RowWork`);
    /// words beyond the kernel's caps (`Capacity`).
    pub fn certify(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        curve: &ReferenceCurve,
        component: Axis3,
        plan: &RowPlan,
    ) -> Result<Self, CertificateRefusal> {
        Self::certify_row(problem, surface, curve, component, plan, HeatPolicy::Static)
    }

    /// Certifies the patch's normal component with heat data for [`RowBridge`].
    /// Returns the static normal certificate when the problem is complex,
    /// `rho K < 1`, or the order-`2N` defect catalogue is unsupported or
    /// outside the row box. Heat storage reservation failure gives `Capacity`.
    /// The static normal bounds and their ordinary refusals still apply.
    pub fn certify_with_heat(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        curve: &ReferenceCurve,
        plan: &RowPlan,
    ) -> Result<Self, CertificateRefusal> {
        Self::certify_row(
            problem,
            surface,
            curve,
            surface.axis(),
            plan,
            HeatPolicy::Heat,
        )
    }

    /// Certifies the normal row with a bounded six-mode mixed heat refinement.
    /// The refinement is attached only for real fields with the complete heat
    /// defect catalogue, cutoff above 20 inverse metres, and supported work.
    /// Other eligible ordinary heat data are retained if the extra limits
    /// or allocation prevent mixed preparation.
    /// The extra calculation supports at most 500,000 row-box points,
    /// 2048 positive error inputs, 16,384 reference cell-mode entries,
    /// and two million signed input terms in one bridge call.
    ///
    /// A mixed row and the consuming chain must descend from the same admitted
    /// curve or its clone, including all original Hermite cells.
    pub fn certify_with_mixed_heat(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        curve: &ReferenceCurve,
        plan: &RowPlan,
    ) -> Result<Self, CertificateRefusal> {
        Self::certify_row(
            problem,
            surface,
            curve,
            surface.axis(),
            plan,
            HeatPolicy::Mixed,
        )
    }

    fn certify_row(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        curve: &ReferenceCurve,
        component: Axis3,
        plan: &RowPlan,
        policy: HeatPolicy,
    ) -> Result<Self, CertificateRefusal> {
        if surface.problem() != problem.id() || plan.problem != *problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if curve.problem() != problem.id() {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        let support = SupportLattice::new(problem, curve.support().order())?;
        if support.id() != curve.support() {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        let rho = curve.analytic_radius().clone();
        let cutoff = plan.cutoff.clone();
        let terminal = curve.terminal_node();
        let (reach, moment) = moments(terminal, curve.radii())?;
        let normal = component == surface.axis();
        let exponent = rho.multiply(&cutoff)?;
        if normal {
            if cutoff.compare(&reach)? != Ordering::Greater {
                return Err(CertificateRefusal::CutoffBelowReference);
            }
        } else if exponent.compare(&CertificateRational::new(1, 1)?)? == Ordering::Less {
            return Err(CertificateRefusal::CutoffBelowDecay);
        }
        let pi = pi_fixed()?;
        let frame = frame(problem, surface, curve, &support, component, plan, pi)?;
        let heat_input = if policy != HeatPolicy::Static
            && problem.field_class() == FieldClass::Real
            && exponent.compare(&CertificateRational::integer(1))? != Ordering::Less
        {
            normal_heat_modes(&support, frame.half)?
        } else {
            None
        };
        let (sup, heat, mixed) = if let Some(modes) = heat_input {
            let collector = if policy == HeatPolicy::Mixed {
                mixed::optional(mixed::Collector::new(curve, &frame, plan, pi))?.flatten()
            } else {
                None
            };
            if let Some(mut collector) = collector {
                let (sup, heat) =
                    kernel::evaluate_heat_with_mixed(&frame, pi, modes, &mut collector)?;
                let mixed = if heat.is_some() {
                    mixed::optional(collector.finish())?
                } else {
                    None
                };
                (sup, heat, mixed)
            } else {
                let (sup, heat) = kernel::evaluate_heat(&frame, pi, modes)?;
                (sup, heat, None)
            }
        } else {
            (kernel::evaluate(&frame)?, None, None)
        };
        let area = surface.area();
        let finite = round_outward(
            &area.multiply(&CertificateRational::new(sup.upper, 1_u128 << FRACTION)?)?,
        )?;
        let nu = CertificateRational::exact(problem.viscosity());
        let decay = decay_upper(&exponent)?;
        let tail = if normal {
            let [hb, hc] = physical_spans(problem, surface)?;
            let root = hb
                .square()?
                .add(&hc.square()?)?
                .sqrt_upper_dyadic(TAIL_BITS)?;
            let edge = CertificateRational::new(4, 1)?
                .multiply(&nu)?
                .multiply(&root)?;
            let gap = cutoff
                .subtract(&reach)?
                .reciprocal()
                .unwrap_or_else(|| unreachable!("K > Mv"));
            let pressure = CertificateRational::new(2, 1)?
                .multiply(area)?
                .multiply(&moment)?
                .multiply(&gap)?;
            edge.add(&pressure)?.multiply(&decay)?
        } else {
            nu.multiply(area)?.multiply(&cutoff)?.multiply(&decay)?
        };
        let tail = round_outward(&tail)?;
        let bound = finite.max(&tail)?;
        Ok(Self {
            problem: problem.id().clone(),
            surface: surface.id().clone(),
            component,
            normal,
            support: curve.support().clone(),
            digest: *curve.digest(),
            terminal: Arc::clone(terminal),
            analytic_radius: rho,
            cutoff,
            half_widths: plan.half_widths,
            reference_radius: reach,
            reference_moment: moment,
            finite,
            peak: sup.peak,
            tail,
            bound,
            modes: sup.modes,
            heat,
            mixed,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn surface(&self) -> &SurfaceId {
        &self.surface
    }
    /// The traction component `i`.
    pub fn component(&self) -> Axis3 {
        self.component
    }
    /// Whether `i` is the patch axis: the row carries pressure and the ball
    /// a quadratic term.
    pub fn normal(&self) -> bool {
        self.normal
    }
    /// The reference's support.
    pub fn support(&self) -> &SupportId {
        &self.support
    }
    /// The reference's caller-pinned digest.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// `rho`, in m, the reference's.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `K`, in 1/m.
    pub fn cutoff(&self) -> &CertificateRational {
        &self.cutoff
    }
    /// `N`.
    pub fn half_widths(&self) -> [u32; 3] {
        self.half_widths
    }
    /// `Mv >= max_m |kappa_m|`, in 1/m.
    pub fn reference_radius(&self) -> &CertificateRational {
        &self.reference_radius
    }
    /// `H0 >= sum_(signed m) |kappa_m| |v_m(T)|`, in 1/s.
    pub fn reference_moment(&self) -> &CertificateRational {
        &self.reference_moment
    }
    /// `Mbox`, the box enumeration's upper, in m^3/s: Lean's `box` bound.
    pub fn finite(&self) -> &CertificateRational {
        &self.finite
    }
    /// The first lattice mode in scan order at which `Mbox` is attained.
    pub fn peak(&self) -> [i64; 3] {
        self.peak
    }
    /// `T`, the tail beyond the box, in m^3/s.
    pub fn tail(&self) -> &CertificateRational {
        &self.tail
    }
    /// `M = max(Mbox, T)`: the row hypothesis of `bridge_row_of_checks`.
    pub fn bound(&self) -> &CertificateRational {
        &self.bound
    }
    /// Lattice modes enumerated, `l = 0` excluded.
    pub fn modes(&self) -> u64 {
        self.modes
    }

    /// The component ball at `A_rho(u - v) <= r`: `M r + area r^2/2` on the
    /// normal, `M r` on a tangent, exact. The `1/2` is
    /// `Pressure.pressure_diag_le`, valid for either field class.
    fn ball(
        &self,
        area: &CertificateRational,
        r: &CertificateRational,
    ) -> Result<CertificateRational, CertificateRefusal> {
        let linear = self.bound.multiply(r)?;
        if !self.normal {
            return Ok(linear);
        }
        Ok(linear.add(&area.multiply(&r.square()?)?.half()?)?)
    }
}

fn vector_radius(
    components: &[CertificateRational; 3],
    axis: Axis3,
    joint_tangent: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let a = axis.index();
    let normal = components[a].square()?;
    let tangents = components[(a + 1) % 3]
        .square()?
        .add(&components[(a + 2) % 3].square()?)?;
    let joint = joint_tangent.square()?;
    let root = |square: &CertificateRational| normal.add(square)?.sqrt_upper_dyadic(ROOT_BITS);
    let (smaller, larger) = if joint.compare(&tangents)? == Ordering::Less {
        (&joint, &tangents)
    } else {
        (&tangents, &joint)
    };
    let tighter = root(smaller)?;
    if admitted(&tighter).is_ok() {
        return Ok(tighter);
    }
    // A coarser grid can round the smaller root past a radius already within width.
    let other = || round_outward(&root(larger)?);
    let Ok(tighter) = round_outward(&tighter) else {
        return other();
    };
    match other() {
        Ok(radius) if radius.compare(&tighter)? == Ordering::Less => Ok(radius),
        _ => Ok(tighter),
    }
}

/// The individual component bounds and the joint Euclidean radius of one patch
/// at a chain's terminal radius.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowBridge {
    problem: ProblemId,
    time: ExactRational3,
    representative: GaugeRule,
    surface: SharpSurface3,
    support: SupportId,
    digest: [u8; 32],
    exact_terminal: ExactTerminalNode,
    analytic_radius: CertificateRational,
    terminal_radius: CertificateRational,
    components: [CertificateRational; 3],
    radius: CertificateRational,
    evidence: SupplierEvidence,
}

impl RowBridge {
    /// `rows[k]` must be component `X`, `Y`, `Z` in order. Refusals in order:
    /// a surface or chain of another problem (`ProblemMismatch`); per row,
    /// another problem (`ProblemMismatch`), another surface
    /// (`SurfaceMismatch`), another component (`RowComponent`), another
    /// support, digest, `rho` or terminal coefficients than the chain's reference
    /// (`ReferenceMismatch`); arithmetic capacity. When the chain carries a
    /// mode-defect ledger from [`super::super::ReferenceResidualCertificate::check_with_mode_defects`],
    /// heat-damped tangential and normal calculations for the real field
    /// class can lower the admitted vector radius. The base radius applies
    /// when the ledger is absent, the initial allowance is nonzero, or
    /// the chain exceeds 4096 substeps. The normal calculation uses a row
    /// from [`RowSupCertificate::certify_with_heat`] with `rho K >= 1`
    /// and the defect catalogue within its checked row box.
    /// Unavailable normal data or an optional normal arithmetic refusal
    /// can still leave a tighter tangential heat bound.
    /// A row from `certify_with_mixed_heat` can further tighten the normal
    /// cost. Its historical curve lineage is checked before any bridge work.
    pub fn new(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        chain: &ReferencedChain,
        rows: [&RowSupCertificate; 3],
    ) -> Result<Self, CertificateRefusal> {
        let continuation = chain.chain();
        if surface.problem() != problem.id() || continuation.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        let reference = chain.reference();
        for (row, axis) in rows.iter().zip(AXES) {
            if row.problem != *problem.id() {
                return Err(CertificateRefusal::ProblemMismatch);
            }
            if row.surface != *surface.id() {
                return Err(CertificateRefusal::SurfaceMismatch);
            }
            if row.component != axis {
                return Err(CertificateRefusal::RowComponent);
            }
            if row.support != *reference.support()
                || row.digest != *reference.digest()
                || row.analytic_radius != *continuation.analytic_radius()
                || &row.terminal != reference.terminal_node()
            {
                return Err(CertificateRefusal::ReferenceMismatch);
            }
            if let Some(mixed) = &row.mixed
                && !reference.same_trace(mixed.terminal_lineage())
            {
                return Err(CertificateRefusal::ReferenceMismatch);
            }
        }
        let r = continuation.terminal_radius().clone();
        let area = surface.area();
        let components = [
            rows[0].ball(area, &r)?,
            rows[1].ball(area, &r)?,
            rows[2].ball(area, &r)?,
        ];
        let nu = CertificateRational::exact(problem.viscosity());
        let inverse = pinned_euler_lower()
            .multiply(continuation.analytic_radius())?
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the Euler lower bound and rho are positive"));
        // The joint bound uses at most 992 bits per integer (area 318, nu 127,
        // r and rho 256 each, e_lo 35). The composed square fits 4738 bits.
        let joint_tangent = area.multiply(&nu)?.multiply(&r)?.multiply(&inverse)?;
        let radius = vector_radius(&components, surface.axis(), &joint_tangent)?;
        let radius = heat::tighten_radius(
            problem,
            surface,
            chain,
            &components,
            rows[surface.axis().index()],
            &joint_tangent,
            radius,
        )?;
        Ok(Self {
            problem: problem.id().clone(),
            time: problem.time(),
            representative: problem.gauge(),
            surface: surface.clone(),
            support: reference.support().clone(),
            digest: *reference.digest(),
            exact_terminal: reference.exact_terminal().clone(),
            analytic_radius: continuation.analytic_radius().clone(),
            terminal_radius: r,
            components,
            radius,
            evidence: chain.evidence().meet(SupplierEvidence::Conditional),
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub(in crate::cartesian::stokes3::certificate) fn time(&self) -> ExactRational3 {
        self.time
    }
    pub(in crate::cartesian::stokes3::certificate) fn representative(&self) -> GaugeRule {
        self.representative
    }
    pub fn surface(&self) -> &SharpSurface3 {
        &self.surface
    }
    pub fn support(&self) -> &SupportId {
        &self.support
    }
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    pub(in crate::cartesian::stokes3::certificate) fn exact_terminal(&self) -> &ExactTerminalNode {
        &self.exact_terminal
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `r_m`, the chain's terminal radius.
    pub fn terminal_radius(&self) -> &CertificateRational {
        &self.terminal_radius
    }
    /// `b_X`, `b_Y`, `b_Z`, exact, in m^4/s^2.
    pub fn components(&self) -> &[CertificateRational; 3] {
        &self.components
    }
    /// The smallest admitted Euclidean radius among the available bounds, for
    /// [`super::super::TruthEnclosure::from_rows`].
    pub fn admitted_radius(&self) -> &CertificateRational {
        &self.radius
    }
    /// `Conditional`.
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[test]
fn normal_heat_catalogue_matches_residual_modes_and_order_limits() {
    use super::super::reference::reference_modes;
    use super::super::support::SUPPORT_ORDER;
    let problem = super::super::tests::problem();
    let mut half_widths = [2 * i64::from(SUPPORT_ORDER); 3];
    for order in 1..=SUPPORT_ORDER {
        let support = SupportLattice::new(&problem, order).unwrap();
        let actual = normal_heat_modes(&support, half_widths).unwrap();
        if 2 * order > SUPPORT_ORDER {
            assert!(actual.is_none());
            continue;
        }
        let matrix = support.matrix();
        let mut expected = Vec::new();
        for m in reference_modes(2 * order).unwrap() {
            let [x, y, z] = m.map(i64::from);
            let l = matrix.map(|a| x * a[0] + y * a[1] + z * a[2]);
            expected.push(l.max(l.map(|x| -x)));
        }
        expected.sort_unstable();
        assert_eq!(
            actual
                .unwrap()
                .into_iter()
                .map(|entry| entry.0)
                .collect::<Vec<_>>(),
            expected
        );
    }
    // Order 4 reaches frequency 16 in the first and third coordinates.
    half_widths[0] = 15;
    let support = SupportLattice::new(&problem, 4).unwrap();
    assert!(normal_heat_modes(&support, half_widths).unwrap().is_none());
}
