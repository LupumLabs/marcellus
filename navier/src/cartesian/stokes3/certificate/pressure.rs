//! Finite certificate for the angular pressure multiplier.
//!
//! With `w(l) = (l_a/L_a)_a`, the angular multiplier of a support vector `p`
//! and a lattice vector `q` is
//!
//! ```text
//! gamma(p, q) = |w(p) x w(q)|^2 / (|w(p)| |w(q)| |w(p) + w(q)|^2) <= 1.
//! ```
//!
//! [`check_angular_pressure`] proves `gamma(p, q) e^(-rho |kappa_q|) <= 4/5`,
//! `|kappa_q| = 2 pi |w(q)|`, for every `p` in the support and every nonzero
//! lattice `q != -p` in the box `|q_a| <= box_a`, without square roots: with
//! `A = |w(p) x w(q)|^4`, `Bq = |w(p)|^2 |w(q)|^2 |w(p) + w(q)|^4`,
//! `s = floor(sqrt(N D 4^64))/(D 2^64) <= |w(q)|` for `|w(q)|^2 = N/D`,
//! `x = 2 pi_lo rho s <= rho |kappa_q|` and `T = sum_(m < n) x^m/m! <= e^x`,
//! each pair passes `25 A <= 16 Bq T^2`. Outside the box some `|q_a| >= box_a + 1`,
//! so `|w(q)| >= (box_a + 1)/L_a` and `158 <= 125 T((box_a + 1)/L_a)` gives
//! `e^(-rho |kappa_q|) <= 125/158 < 4/5` with `gamma <= 1`. Twice `4/5` is the
//! pressure multiplier `8/5`.
//!
//! [`check_lattice_gap`] proves the lattice gap alone: `g = min |w(q)|^2` over
//! nonzero `q` in `Lambda` is the box minimum, checked against
//! `((box_a + 1)/L_a)^2` for the complement, and
//! `beta = 1/T(2 pi_lo rho sqrt_lower(g)) >= e^(-rho k0)`, `k0 = 2 pi sqrt(g)`,
//! rounded upward to a multiple of `2^-127`. Rounding only enlarges the ball;
//! it keeps `beta^2` and `2 beta` inside `OPERAND_BITS` for every order.
//! The angular certificate embeds a gap certificate.
//!
//! Evidence. The finite part is evaluated here. Lean proves lattice
//! invariance (`Lattice.supported_of_mild`) and the gap traction bounds
//! (`Lattice.bridge_gap` and `Lattice.bridge_real_gap`). The angular theorem
//! `8/5` and linkage of the Rust checks to the Lean premises remain open.
//! The certificates carry `Conditional` evidence.
//!
//! Arithmetic. `A` and `Bq` are integers after scaling `w` by
//! `M = L_1n L_2n L_3n`, which `gamma` does not see; they are formed in
//! checked `i128`. Overflow is a `Capacity` refusal.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::identity::SupportId;
use super::problem::TerminalProblem3;
use super::support::{SupportLattice, positive};
use super::verdict::{SupplierEvidence, admitted};
use crate::cartesian::{Axis3, ExactRational3};
use std::cmp::Ordering;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
/// `333/106 < pi`, the classical convergent pinned for the checker.
const PI_LOWER: (i128, u128) = (333, 106);
/// `pi < 314159265358979323847/10^20`, Mathlib `Real.pi_lt_d20`.
const PI_UPPER: (i128, u128) = (314_159_265_358_979_323_847, 100_000_000_000_000_000_000);
/// The claimed bound on `gamma e^(-rho |kappa_q|)`.
const GAMMA_BOUND: (i128, u128) = (4, 5);
/// The tail bound on `e^(-rho |kappa_q|)` outside the box.
const TAIL_UPPER: (i128, u128) = (125, 158);
/// Largest admitted Taylor order of the exponential lower bound.
pub(super) const PRESSURE_TAYLOR_ORDER: u32 = 16;
/// Fractional bits of every square-root lower bound.
const SQRT_BITS: u32 = 64;
/// Largest admitted box half-width on any axis.
pub(super) const PRESSURE_BOX: u32 = 64;

pub(super) fn pinned((n, d): (i128, u128)) -> CertificateRational {
    CertificateRational::new(n, d)
        .unwrap_or_else(|_| unreachable!("pinned denominators are positive"))
}

/// The pinned `314159265358979323847/10^20 > pi`.
pub(super) fn pinned_pi_upper() -> CertificateRational {
    pinned(PI_UPPER)
}

/// The pinned `314159265358979323846/10^20 < pi`, Mathlib `Real.pi_gt_d20`.
pub(super) fn pinned_pi_lower() -> CertificateRational {
    pinned((PI_UPPER.0 - 1, PI_UPPER.1))
}

/// Fractional bits of the dyadic `beta_upper`.
const BETA_BITS: u32 = 127;
/// Largest admitted `support size * box points`, about four million pairs.
pub(super) const PRESSURE_WORK: u64 = 1 << 22;

/// A checked lattice gap and its damping factor `beta_upper`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatticeGapCertificate {
    support: SupportId,
    analytic_radius: CertificateRational,
    window: [u32; 3],
    taylor_order: u32,
    pi_lower: CertificateRational,
    gap: CertificateRational,
    gap_vector: [i64; 3],
    gap_factor: CertificateRational,
}

/// A checked angular multiplier for one support lattice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PressureMultiplierCertificate {
    lattice_gap: LatticeGapCertificate,
    lattice_points: usize,
    pairs: usize,
    maximizer: [[i64; 3]; 2],
    maximum: CertificateRational,
}

/// `w` scaled to integers: `W_a = l_a c_a` with `w = W/M`.
pub(super) struct Scale {
    factors: [i128; 3],
    pub(super) squared: u128,
}

pub(super) fn checked(value: Option<i128>) -> Result<i128, CertificateRefusal> {
    value.ok_or(CertificateRefusal::Capacity)
}

impl Scale {
    pub(super) fn new(problem: &TerminalProblem3) -> Result<Self, CertificateRefusal> {
        let [x, y, z] = problem.lengths();
        let (n, d) = (
            [x, y, z].map(|l| l.numerator()),
            [x, y, z].map(|l| l.denominator()),
        );
        let mut factors = [0; 3];
        for (a, factor) in factors.iter_mut().enumerate() {
            let others = n[(a + 1) % 3].checked_mul(n[(a + 2) % 3]);
            *factor = checked(others.and_then(|o| o.checked_mul(d[a])))?;
        }
        let m = checked(n[0].checked_mul(n[1]).and_then(|v| v.checked_mul(n[2])))?;
        let squared = m.unsigned_abs().checked_mul(m.unsigned_abs());
        Ok(Self {
            factors,
            squared: squared.ok_or(CertificateRefusal::Capacity)?,
        })
    }

    pub(super) fn apply(&self, l: [i64; 3]) -> Result<[i128; 3], CertificateRefusal> {
        let mut out = [0; 3];
        for ((slot, c), factor) in out.iter_mut().zip(l).zip(self.factors) {
            *slot = checked(factor.checked_mul(i128::from(c)))?;
        }
        Ok(out)
    }
}

pub(super) fn norm(v: [i128; 3]) -> Result<i128, CertificateRefusal> {
    let mut sum = 0_i128;
    for c in v {
        sum = checked(c.checked_mul(c).and_then(|s| sum.checked_add(s)))?;
    }
    Ok(sum)
}

pub(super) fn cross(a: [i128; 3], b: [i128; 3]) -> Result<[i128; 3], CertificateRefusal> {
    let mut out = [0; 3];
    for (i, slot) in out.iter_mut().enumerate() {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let left = a[j].checked_mul(b[k]);
        let right = a[k].checked_mul(b[j]);
        *slot = checked(left.zip(right).and_then(|(l, r)| l.checked_sub(r)))?;
    }
    Ok(out)
}

/// `A/Bq = gamma^2` for one pair, exactly.
fn gamma_squared(p: [i128; 3], q: [i128; 3]) -> Result<CertificateRational, CertificateRefusal> {
    let sum = std::array::from_fn(|a| p[a] + q[a]);
    let c = norm(cross(p, q)?)?;
    let s = norm(sum)?;
    let numerator = checked(c.checked_mul(c))?;
    let denominator = [norm(p)?, norm(q)?, s, s]
        .into_iter()
        .try_fold(1_u128, |acc, f| acc.checked_mul(f.unsigned_abs()))
        .ok_or(CertificateRefusal::Capacity)?;
    CertificateRational::new(numerator, denominator)
}

/// Shared operand checks, in the documented refusal order.
fn operands(
    problem: &TerminalProblem3,
    lattice: &SupportLattice,
    rho: &CertificateRational,
    window: [u32; 3],
    taylor_order: u32,
    pi_lower: &CertificateRational,
) -> Result<(), CertificateRefusal> {
    if lattice.problem() != problem.id() {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    admitted(rho)?;
    admitted(pi_lower)?;
    if rho.is_negative() || rho.is_zero() {
        return Err(CertificateRefusal::NonPositiveAnalyticRadius);
    }
    if pi_lower.is_negative()
        || pi_lower.is_zero()
        || pi_lower.compare(&pinned(PI_LOWER))? == Ordering::Greater
    {
        return Err(CertificateRefusal::PiBound);
    }
    if window.iter().any(|&w| w == 0 || w > PRESSURE_BOX) {
        return Err(CertificateRefusal::PressureBox);
    }
    if taylor_order == 0 || taylor_order > PRESSURE_TAYLOR_ORDER {
        return Err(CertificateRefusal::PressureTaylorOrder);
    }
    Ok(())
}

/// The nonzero lattice points of the box in lexicographic order.
pub(super) fn box_points(
    lattice: &SupportLattice,
    window: [u32; 3],
) -> Result<Vec<[i64; 3]>, CertificateRefusal> {
    let b = window.map(i64::from);
    let mut points = Vec::new();
    for q0 in -b[0]..=b[0] {
        for q1 in -b[1]..=b[1] {
            for q2 in -b[2]..=b[2] {
                let q = [q0, q1, q2];
                if q != [0; 3] && lattice.contains(q)? {
                    points.push(q);
                }
            }
        }
    }
    Ok(points)
}

/// `(box_a + 1)/L_a`, a lower bound of `|w(q)|` outside the box, per axis.
pub(super) fn edges(
    problem: &TerminalProblem3,
    window: [u32; 3],
) -> Result<[CertificateRational; 3], CertificateRefusal> {
    let mut out = [(); 3].map(|()| CertificateRational::zero());
    for ((slot, length), w) in out.iter_mut().zip(problem.lengths()).zip(window) {
        let inverse = CertificateRational::exact(length).reciprocal();
        *slot = CertificateRational::integer(i64::from(w) + 1)
            .multiply(&inverse.ok_or(CertificateRefusal::Capacity)?)?;
    }
    Ok(out)
}

/// `T(x)` at `x = 2 pi_lo rho s`.
fn taylor(
    rho: &CertificateRational,
    pi_lower: &CertificateRational,
    order: u32,
    s: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    pi_lower
        .add(pi_lower)?
        .multiply(rho)?
        .multiply(s)?
        .taylor_lower(order)
}

/// Refusals in order: a lattice of another problem, operand widths, `rho`
/// not positive, `pi_lo` outside `(0, 333/106]`, a box half-width outside
/// `1..=PRESSURE_BOX`, an order outside `1..=PRESSURE_TAYLOR_ORDER`, a box
/// without a nonzero lattice point (`LatticeEmpty`), and an axis whose
/// complement bound `((box_a + 1)/L_a)^2` is below the box minimum
/// (`LatticeGap`).
pub fn check_lattice_gap(
    problem: &TerminalProblem3,
    lattice: &SupportLattice,
    rho: CertificateRational,
    window: [u32; 3],
    taylor_order: u32,
    pi_lower: CertificateRational,
) -> Result<LatticeGapCertificate, CertificateRefusal> {
    operands(problem, lattice, &rho, window, taylor_order, &pi_lower)?;
    let points = box_points(lattice, window)?;
    let scale = Scale::new(problem)?;
    let mut gap: Option<(CertificateRational, [i64; 3])> = None;
    // The box and the lattice are symmetric, so a positive attainer exists.
    for q in points.iter().filter(|q| positive(q)) {
        let squared = CertificateRational::new(norm(scale.apply(*q)?)?, scale.squared)?;
        let lower = match &gap {
            None => true,
            Some((g, _)) => squared.compare(g)? == Ordering::Less,
        };
        if lower {
            gap = Some((squared, *q));
        }
    }
    let (gap, gap_vector) = gap.ok_or(CertificateRefusal::LatticeEmpty)?;
    for edge in edges(problem, window)? {
        if edge.square()?.compare(&gap)? == Ordering::Less {
            return Err(CertificateRefusal::LatticeGap);
        }
    }
    let exact = taylor(&rho, &pi_lower, taylor_order, &gap.sqrt_lower(SQRT_BITS)?)?
        .reciprocal()
        .ok_or(CertificateRefusal::Capacity)?;
    Ok(LatticeGapCertificate {
        support: lattice.id().clone(),
        gap_factor: exact.dyadic_ceiling(BETA_BITS)?,
        analytic_radius: rho,
        window,
        taylor_order,
        pi_lower,
        gap,
        gap_vector,
    })
}

/// Refusals in order: those of [`check_lattice_gap`] before its enumeration,
/// a work estimate `|S| prod_a (2 box_a + 1)` above `PRESSURE_WORK`
/// (`PressureWork`), then its gap refusals, the first failing pair in
/// lexicographic `(q, p)` order (`PairExceeded`), and the first failing
/// tail axis (`TailExceeded`).
pub fn check_angular_pressure(
    problem: &TerminalProblem3,
    lattice: &SupportLattice,
    rho: CertificateRational,
    window: [u32; 3],
    taylor_order: u32,
    pi_lower: CertificateRational,
) -> Result<PressureMultiplierCertificate, CertificateRefusal> {
    operands(problem, lattice, &rho, window, taylor_order, &pi_lower)?;
    let work = window.iter().fold(lattice.vectors().len() as u64, |w, &b| {
        w.saturating_mul(2 * u64::from(b) + 1)
    });
    if work > PRESSURE_WORK {
        return Err(CertificateRefusal::PressureWork);
    }
    let lattice_gap = check_lattice_gap(
        problem,
        lattice,
        rho.clone(),
        window,
        taylor_order,
        pi_lower.clone(),
    )?;
    let points = box_points(lattice, window)?;
    let scale = Scale::new(problem)?;
    let threshold = pinned(GAMMA_BOUND).square()?;
    let support: Vec<_> = lattice
        .vectors()
        .iter()
        .map(|&p| Ok((p, scale.apply(p)?)))
        .collect::<Result<_, CertificateRefusal>>()?;
    let mut pairs = 0;
    let mut best: Option<(CertificateRational, [[i64; 3]; 2])> = None;
    for &q in &points {
        let wq = scale.apply(q)?;
        let squared = CertificateRational::new(norm(wq)?, scale.squared)?;
        let t2 = taylor(
            &rho,
            &pi_lower,
            taylor_order,
            &squared.sqrt_lower(SQRT_BITS)?,
        )?
        .square()?;
        let limit = threshold.multiply(&t2)?;
        let mut local: Option<(CertificateRational, [i64; 3])> = None;
        for (p, wp) in &support {
            if p.iter().zip(q).all(|(a, b)| *a == -b) {
                continue;
            }
            pairs += 1;
            let ratio = gamma_squared(*wp, wq)?;
            // `25 A <= 16 Bq T^2`.
            if ratio.compare(&limit)? == Ordering::Greater {
                return Err(CertificateRefusal::PairExceeded { p: *p, q });
            }
            let larger = match &local {
                None => true,
                Some((r, _)) => ratio.compare(r)? == Ordering::Greater,
            };
            if larger {
                local = Some((ratio, *p));
            }
        }
        let Some((ratio, p)) = local else { continue };
        let value = ratio.multiply(&t2.reciprocal().ok_or(CertificateRefusal::Capacity)?)?;
        let replace = match &best {
            None => true,
            Some((current, pair)) => match value.compare(current)? {
                Ordering::Greater => true,
                Ordering::Equal => [p, q] < *pair,
                Ordering::Less => false,
            },
        };
        if replace {
            best = Some((value, [p, q]));
        }
    }
    let (maximum, maximizer) = best.ok_or(CertificateRefusal::LatticeEmpty)?;
    let tail = pinned(TAIL_UPPER);
    for (axis, edge) in AXES.into_iter().zip(edges(problem, window)?) {
        let t = taylor(&rho, &pi_lower, taylor_order, &edge)?;
        if t.multiply(&tail)?
            .compare(&CertificateRational::integer(1))?
            == Ordering::Less
        {
            return Err(CertificateRefusal::TailExceeded { axis });
        }
    }
    Ok(PressureMultiplierCertificate {
        lattice_points: points.len(),
        lattice_gap,
        pairs,
        maximizer,
        maximum,
    })
}

/// The nonzero cosine modes of the mean-zero convective pressure `pi(U)` of
/// the initial velocity, in m^2/s^2: `(l, amplitude(l))` with
///
/// ```text
/// amplitude(l) = |(w(l) . v_i) (w(l) . v_j)| / |w(l)|^2,    w(l) = (l_a / L_a)_a,
/// ```
///
/// for `l = k_i + s k_j`, in the order `i < j`, then `s = +1, -1`. `l = 0`
/// and zero amplitudes are skipped. The amplitude at `-l` is the same.
///
/// With `U = sum_j v_j sin(theta_j)`, the coefficient at `+k_j` is
/// `v_j e^(2 pi i phi_j)/(2i)` and at `-k_j` its conjugate. The convective
/// pressure is `p_hat(l) = -(kappa_l . sum_(m+n=l) u_hat_m (u_hat_n . kappa_l)) / |kappa_l|^2`;
/// the ordered pairs `(k_i, k_j)` and `(k_j, k_i)` give
/// `|p_hat(l)| = |(kappa_l . v_i)(kappa_l . v_j)| / (2 |kappa_l|^2)`, and the real
/// cosine amplitude is `2 |p_hat(l)|`. The `2 pi` of `kappa = 2 pi w` cancels,
/// so the amplitudes are exact. A solenoidal sine does not interact with
/// itself: `kappa_(2k) . v = 2 kappa_k . v = 0`. Coinciding frequencies
/// (repeated modes or a resonance `k_i + s k_j = ±(k_m + t k_n)`) are listed
/// separately; [`stationary_pressure_wiener_norm`] refuses them.
///
/// Refuses an amplitude wider than [`OPERAND_BITS`](super::OPERAND_BITS)
/// (`OperandWidth`) and arithmetic overflow (`Capacity`).
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "re-exported from `certificate.rs` in a later slice"
    )
)]
pub fn stationary_pressure_modes(
    problem: &TerminalProblem3,
) -> Result<Vec<([i64; 3], CertificateRational)>, CertificateRefusal> {
    let mut inverse = [(); 3].map(|()| CertificateRational::zero());
    for (slot, length) in inverse.iter_mut().zip(problem.lengths()) {
        *slot = CertificateRational::exact(length)
            .reciprocal()
            .ok_or(CertificateRefusal::Capacity)?;
    }
    let modes = problem.modes().map(|m| m.sine());
    let mut out = Vec::new();
    for i in 0..modes.len() {
        for j in i + 1..modes.len() {
            let (ki, kj) = (modes[i].frequency(), modes[j].frequency());
            for sign in [1, -1] {
                let l: [i64; 3] =
                    std::array::from_fn(|a| i64::from(ki[a]) + sign * i64::from(kj[a]));
                if l == [0; 3] {
                    continue;
                }
                let mut w = [(); 3].map(|()| CertificateRational::zero());
                for ((slot, c), inv) in w.iter_mut().zip(l).zip(&inverse) {
                    *slot = CertificateRational::integer(c).multiply(inv)?;
                }
                let dot = |v: [ExactRational3; 3]| {
                    w.iter()
                        .zip(v)
                        .try_fold(CertificateRational::zero(), |acc, (wa, va)| {
                            acc.add(&wa.multiply(&CertificateRational::exact(va))?)
                        })
                };
                let squared = w.iter().try_fold(CertificateRational::zero(), |acc, wa| {
                    acc.add(&wa.square()?)
                })?;
                let product = dot(modes[i].velocity())?.multiply(&dot(modes[j].velocity())?)?;
                if product.is_zero() {
                    continue;
                }
                let amplitude = product
                    .absolute()
                    .multiply(&squared.reciprocal().ok_or(CertificateRefusal::Capacity)?)?;
                admitted(&amplitude)?;
                out.push((l, amplitude));
            }
        }
    }
    Ok(out)
}

/// `A_0(pi(U)) = sum_l |p_hat(l)|`, the unweighted Wiener norm of the
/// convective pressure of the initial velocity, in m^2/s^2: the sum of the
/// [`stationary_pressure_modes`] amplitudes. Each cosine amplitude is the
/// coefficient mass at `±l`, so the sum is exact when the output frequencies
/// are distinct up to sign; with a coincidence it would only be an upper bound
/// (the triangle inequality), and it is refused instead.
///
/// Refuses those of [`stationary_pressure_modes`], then the first frequency
/// equal up to sign to an earlier one (`DuplicateMode`, with `l` as listed),
/// then a sum wider than [`OPERAND_BITS`](super::OPERAND_BITS).
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "re-exported from `certificate.rs` in a later slice"
    )
)]
pub fn stationary_pressure_wiener_norm(
    problem: &TerminalProblem3,
) -> Result<CertificateRational, CertificateRefusal> {
    let modes = stationary_pressure_modes(problem)?;
    let mut sum = CertificateRational::zero();
    for (index, (l, amplitude)) in modes.iter().enumerate() {
        let negated = l.map(|c| -c);
        if modes[..index].iter().any(|(m, _)| m == l || *m == negated) {
            let mut mode = [0; 3];
            for (slot, c) in mode.iter_mut().zip(l) {
                *slot = i32::try_from(*c).map_err(|_| CertificateRefusal::Capacity)?;
            }
            return Err(CertificateRefusal::DuplicateMode { mode });
        }
        sum = sum.add(amplitude)?;
    }
    admitted(&sum)?;
    Ok(sum)
}

impl LatticeGapCertificate {
    pub fn support(&self) -> &SupportId {
        &self.support
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// The box half-widths `(box_X, box_Y, box_Z)`.
    pub fn window(&self) -> [u32; 3] {
        self.window
    }
    pub fn taylor_order(&self) -> u32 {
        self.taylor_order
    }
    /// `pi_lo`.
    pub fn pi_lower(&self) -> &CertificateRational {
        &self.pi_lower
    }
    /// `g = min |w(q)|^2` over nonzero lattice `q`, in 1/m^2 without `4 pi^2`.
    pub fn gap(&self) -> &CertificateRational {
        &self.gap
    }
    /// The lexicographically least positive vector attaining the gap.
    pub fn gap_vector(&self) -> [i64; 3] {
        self.gap_vector
    }
    /// `beta_upper >= e^(-rho k0)`, a multiple of `2^-127`.
    pub fn gap_factor(&self) -> &CertificateRational {
        &self.gap_factor
    }
    /// `Conditional`: lattice invariance of the exact solution is a premise.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

impl PressureMultiplierCertificate {
    /// The embedded gap certificate, checked on the same box.
    pub fn lattice_gap(&self) -> &LatticeGapCertificate {
        &self.lattice_gap
    }
    pub fn support(&self) -> &SupportId {
        self.lattice_gap.support()
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        self.lattice_gap.analytic_radius()
    }
    /// Nonzero lattice points in the box.
    pub fn lattice_points(&self) -> usize {
        self.lattice_points
    }
    /// Checked `(p, q)` pairs.
    pub fn pairs(&self) -> usize {
        self.pairs
    }
    /// `[p, q]` attaining [`Self::maximum`]; ties go to the least `[p, q]`.
    pub fn maximizer(&self) -> [[i64; 3]; 2] {
        self.maximizer
    }
    /// The largest `A/(Bq T^2)`: an upper bound of `(gamma e^(-rho |kappa_q|))^2`
    /// over the box, at most `(4/5)^2`.
    pub fn maximum(&self) -> &CertificateRational {
        &self.maximum
    }
    /// `8/5`, twice the checked bound `4/5`.
    pub fn multiplier(&self) -> CertificateRational {
        pinned((2 * GAMMA_BOUND.0, GAMMA_BOUND.1))
    }
    /// `Conditional`: P4 and lattice invariance are premises.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

#[cfg(test)]
mod tests;
