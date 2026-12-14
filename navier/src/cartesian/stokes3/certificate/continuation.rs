//! Exact scalar checks of a fixed-radius a posteriori continuation.
//!
//! One substep of width `h` carries uppers `V`, `D`, `eps` on the reference
//! norm, its weighted derivative norm and its residual, an incoming radius
//! `r0`, a barrier `b`, an outgoing radius `r_next`, a rate `alpha`, an
//! exponential upper `E` and a [`ConvectionFactor`] `C`.
//! [`check_continuation_substep`] decides, with exact cross-multiplied
//! comparisons and no division,
//!
//! ```text
//! (C (V + b))^2 <= 4 nu (alpha - C D)                rate
//! 0 <= h alpha <= 1                                  exponent
//! T_n(h alpha) <= E                                  exponential
//! alpha E r0 + eps (E - 1) <= alpha b, alpha r_next  alpha > 0
//! r0 + eps h <= b, r_next                            alpha = 0
//! ```
//!
//! with `T_n(x) = sum_(m < n) x^m/m! + x^n (n + 1)/(n! n) >= e^x` on
//! `[0, 1]`. For `alpha > 0` the barrier and handoff are `Z <= b` and
//! `Z <= r_next` for `Z = E r0 + eps J_i` with the growth integral
//! `J_i = (E - 1)/alpha`, a sound upper for `(e^(alpha h) - 1)/alpha` because
//! `E >= e^(alpha h)`. For `alpha = 0`, `Z = r0 + eps h` and `J_i = h`. Both forms imply `r0 <= b` because `E >= 1`.
//! The rate check admits `alpha = 0` only with `V = b = D = 0`, so that case
//! then forces `r0 = eps = 0`. `C` scales the bilinear estimate of the
//! convection kernel; at `C = 1` the rate is exactly `(V + b)^2 <= 4 nu
//! (alpha - D)`, the unweighted estimate. `C < 1` comes only from a
//! [`ConvectionKernelCertificate`] through [`ConvectionFactor::from_certificate`],
//! and the chain refuses one bound to another support, `rho` or field class.
//!
//! [`ContinuationChain`] binds records to a [`TerminalProblem3`] and one
//! analytic radius `rho > 0`, the radius of the norm on `X_rho` in which every
//! `V`, `D`, `eps`, `r`, `b` and `G` is read: an exact partition of `[0, T]`,
//! equal handoffs, the ceiling `V_i + b_i <= K0`, and the local restart checks
//! on the heat integral bound `J`
//!
//! ```text
//! K0 + delta G + J M^2 <= M,   2 M J < 1,   J^2 nu e_lo >= 2 delta.
//! ```
//!
//! The last, for a rational `0 < e_lo <= 27182818283/10^10 < e`, gives
//! `J^2 > 2 delta/(e nu)`, so `J > sqrt(2 delta/(e nu))`. With `e_lo = 2`,
//! the check reduces to `J^2 nu >= delta`.
//!
//! Lean's `Supplier.exists_through_original_rows` gives a terminal error
//! bound for unit-factor chains from exact finite comparisons and restart and
//! chain premises. It derives an exact mesh by shortening the positive
//! restart step as needed. Rust-to-Lean linkage remains open, including
//! connecting each checked factor below one to its field class's kernel bound.
//!
//! Width. Every operand is admitted below `2^OPERAND_BITS = 2^256` and the
//! viscosity is an `i128` ratio. The widest scalar forms are `(C (V + b))^2`
//! against `4 nu (alpha - C D)`, crossing at about 2500 bits for a general
//! admitted `C` (about 1700 at `C = 1`), and `alpha E r0 + eps (E - 1)` against
//! `alpha b`, about 1800 bits. `C` joins the width check with the other
//! operands, so a certified `C` stays inside this budget. `h alpha = p/q` has
//! `p, q < 2^512`. The Taylor check is admitted only when
//! `1 <= n <= CONTINUATION_TAYLOR_ORDER = 64` (else `TaylorOrder`) and
//! `n max(bits p, bits q) <= CONTINUATION_TAYLOR_BITS = 9216` (else
//! `TaylorWidth`); then `log2(3 n! n) < 304` and the final
//! cross-multiplication needs at most `9216 + 304 + 256 = 9776` bits. The registers hold 10240, so
//! `Capacity` is unreachable for admitted operands and remains a checked
//! refusal. For 512-bit exponents the budget allows `n <= 18`. The N4
//! exponents have at most 225 bits, so `n <= 40`.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::convection::ConvectionKernelCertificate;
use super::identity::{ProblemId, SupportId};
use super::problem::{FieldClass, TerminalProblem3};
use super::support;
use super::verdict::{SupplierEvidence, admitted};
use std::cmp::Ordering;

/// Largest admitted Taylor order.
pub const CONTINUATION_TAYLOR_ORDER: u32 = 64;
/// Bound on the Taylor order times the bit size of `h alpha`.
pub const CONTINUATION_TAYLOR_BITS: u32 = 9216;
/// `27182818283/10^10 < e`, Mathlib's `Real.exp_one_gt_d9`: the largest
/// admitted Euler lower bound, shared by the restart and the bridge.
const EULER_LOWER: (i128, u128) = (27_182_818_283, 10_000_000_000);

/// The pinned `27182818283/10^10`.
pub(super) fn pinned_euler_lower() -> CertificateRational {
    CertificateRational::new(EULER_LOWER.0, EULER_LOWER.1)
        .unwrap_or_else(|_| unreachable!("the pinned denominator is positive"))
}

/// Refuses an admitted `e_lo` outside `(0, 27182818283/10^10]` (`EulerBound`).
pub(super) fn euler_bound(euler_lower: &CertificateRational) -> Result<(), CertificateRefusal> {
    if !positive(euler_lower) || !at_most(euler_lower, &pinned_euler_lower())? {
        return Err(CertificateRefusal::EulerBound);
    }
    Ok(())
}

/// The convection kernel factor `C` in `(0, 1]` of the substep rate: the
/// bilinear estimate `||B(a, b)|| <= C ||a|| H(b)`.
///
/// [`ConvectionFactor::unit`] is `C = 1` without a premise;
/// [`ConvectionFactor::from_certificate`] binds `C` to the support, `rho`
/// and the field class of a [`ConvectionKernelCertificate`], which
/// [`ContinuationChain::new`] checks against its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConvectionFactor {
    value: CertificateRational,
    binding: Option<KernelBinding>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct KernelBinding {
    support: SupportId,
    analytic_radius: CertificateRational,
    field_class: FieldClass,
    evidence: SupplierEvidence,
}

impl ConvectionFactor {
    /// `C = 1`, the unweighted estimate; no premise.
    pub fn unit() -> Self {
        Self {
            value: CertificateRational::integer(1),
            binding: None,
        }
    }
    /// `C` is the certificate's target, bound to its support, `rho` and
    /// field class.
    pub fn from_certificate(certificate: &ConvectionKernelCertificate) -> Self {
        Self {
            value: certificate.target().clone(),
            binding: Some(KernelBinding {
                support: certificate.support().clone(),
                analytic_radius: certificate.analytic_radius().clone(),
                field_class: certificate.field_class(),
                evidence: certificate.evidence(),
            }),
        }
    }
    /// `C`.
    pub fn value(&self) -> &CertificateRational {
        &self.value
    }
    /// The certificate's support; `None` for the unit factor.
    pub fn support(&self) -> Option<&SupportId> {
        self.binding.as_ref().map(|b| &b.support)
    }
    /// The certificate's `rho`, which the chain must share.
    pub fn analytic_radius(&self) -> Option<&CertificateRational> {
        self.binding.as_ref().map(|b| &b.analytic_radius)
    }
    /// The certificate's field class, which the problem must declare.
    pub fn field_class(&self) -> Option<FieldClass> {
        self.binding.as_ref().map(|b| b.field_class)
    }
    /// `Admitted` for the unit factor; the certificate's (`Conditional`)
    /// otherwise.
    pub fn evidence(&self) -> SupplierEvidence {
        self.binding
            .as_ref()
            .map_or(SupplierEvidence::Admitted, |b| b.evidence)
    }
}

/// Supplier operands of one substep, all in SI units; unchecked until
/// [`check_continuation_substep`] admits them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContinuationSubstep {
    /// `h > 0`, in s.
    pub width: CertificateRational,
    /// `V >= ||v(t)||_rho` on the substep.
    pub velocity: CertificateRational,
    /// `D >= H_rho(v(t))` on the substep.
    pub derivative: CertificateRational,
    /// `eps >= ||d_v(t)||_rho` on the substep.
    pub residual: CertificateRational,
    /// `r0`, the incoming radius.
    pub incoming: CertificateRational,
    /// `b`, the barrier used in the rate.
    pub barrier: CertificateRational,
    /// `r_next`, the radius handed to the next substep.
    pub outgoing: CertificateRational,
    /// `alpha >= C D + (C (V + b))^2/(4 nu)`.
    pub rate: CertificateRational,
    /// `E >= e^(alpha h)`.
    pub exponential: CertificateRational,
    /// `n` in `T_n`, from 1 to [`CONTINUATION_TAYLOR_ORDER`].
    pub taylor_order: u32,
    /// `C`, the convection kernel factor of the rate.
    pub convection: ConvectionFactor,
}

/// Admitted operands with the viscosity they were checked under, the
/// excursion `Z = scaled_excursion / excursion_scale` and the growth integral
/// `J = growth_integral / excursion_scale`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContinuationRecord {
    operands: ContinuationSubstep,
    viscosity: CertificateRational,
    scaled_excursion: CertificateRational,
    excursion_scale: CertificateRational,
    growth_integral: CertificateRational,
}

impl ContinuationRecord {
    pub fn operands(&self) -> &ContinuationSubstep {
        &self.operands
    }
    pub fn viscosity(&self) -> &CertificateRational {
        &self.viscosity
    }
    /// `alpha E r0 + eps (E - 1)` for `alpha > 0`; `r0 + eps h` for `alpha = 0`.
    pub fn scaled_excursion(&self) -> &CertificateRational {
        &self.scaled_excursion
    }
    /// `alpha` for `alpha > 0`; one for `alpha = 0`.
    pub fn excursion_scale(&self) -> &CertificateRational {
        &self.excursion_scale
    }
    /// `E - 1` for `alpha > 0`; `h` for `alpha = 0`. `J = (E - 1)/alpha` is
    /// derived from the retained `E` and `alpha`, never divided out:
    /// `CertificateRational` has no division.
    pub fn growth_integral(&self) -> &CertificateRational {
        &self.growth_integral
    }
    pub fn taylor_order(&self) -> u32 {
        self.operands.taylor_order
    }
}

fn at_most(
    left: &CertificateRational,
    right: &CertificateRational,
) -> Result<bool, CertificateRefusal> {
    Ok(left.compare(right)? != Ordering::Greater)
}

fn positive(value: &CertificateRational) -> bool {
    !value.is_negative() && !value.is_zero()
}

/// Checks one substep. Refusals in order: viscosity, widths, `h`, signs,
/// Taylor order, rate, exponent, Taylor width, exponential, barrier, handoff.
pub fn check_continuation_substep(
    nu: &CertificateRational,
    operands: &ContinuationSubstep,
) -> Result<ContinuationRecord, CertificateRefusal> {
    if !positive(nu) {
        return Err(CertificateRefusal::NonPositiveViscosity);
    }
    admitted(nu)?;
    let ContinuationSubstep {
        width: h,
        velocity: v,
        derivative: d,
        residual: eps,
        incoming: r0,
        barrier: b,
        outgoing: next,
        rate: alpha,
        exponential: e,
        taylor_order: n,
        convection,
    } = operands;
    let scalars = [h, v, d, eps, r0, b, next, alpha, e];
    for value in scalars {
        admitted(value)?;
    }
    admitted(convection.value())?;
    if !positive(h) {
        return Err(CertificateRefusal::NonPositiveWidth);
    }
    if scalars.iter().any(|value| value.is_negative()) {
        return Err(CertificateRefusal::NegativeOperand);
    }
    if *n == 0 || *n > CONTINUATION_TAYLOR_ORDER {
        return Err(CertificateRefusal::TaylorOrder);
    }
    let c = convection.value();
    let four_nu = nu.multiply(&CertificateRational::integer(4))?;
    let headroom = four_nu.multiply(&alpha.subtract(&c.multiply(d)?)?)?;
    if !at_most(&c.multiply(&v.add(b)?)?.square()?, &headroom)? {
        return Err(CertificateRefusal::RateBelowPolynomial);
    }
    let exponent = h.multiply(alpha)?;
    if !at_most(&exponent, &CertificateRational::integer(1))? {
        return Err(CertificateRefusal::ExponentOutOfRange);
    }
    if !exponent.fits(CONTINUATION_TAYLOR_BITS / n) {
        return Err(CertificateRefusal::TaylorWidth);
    }
    if !exponent.taylor_within(*n, e)? {
        return Err(CertificateRefusal::ExponentialBelowTaylor);
    }
    let (growth, scale) = if alpha.is_zero() {
        (h.clone(), CertificateRational::integer(1))
    } else {
        (e.subtract(&CertificateRational::integer(1))?, alpha.clone())
    };
    // `scale Z = scale E' r0 + eps growth` with `E' = E`, or `E' = 1` when
    // `alpha = 0`.
    let grown = if alpha.is_zero() {
        r0.clone()
    } else {
        alpha.multiply(e)?.multiply(r0)?
    };
    let scaled = grown.add(&eps.multiply(&growth)?)?;
    if !at_most(&scaled, &scale.multiply(b)?)? {
        return Err(CertificateRefusal::BarrierExceeded);
    }
    if !at_most(&scaled, &scale.multiply(next)?)? {
        return Err(CertificateRefusal::HandoffExceeded);
    }
    Ok(ContinuationRecord {
        operands: operands.clone(),
        viscosity: nu.clone(),
        scaled_excursion: scaled,
        excursion_scale: scale,
        growth_integral: growth,
    })
}

/// Supplier constants of the local restart lemma.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContinuationRestart {
    /// `K0 >= V_i + b_i` for every substep, in m/s.
    pub ceiling: CertificateRational,
    /// `G >= sup_t ||g(t)||_rho`.
    pub forcing: CertificateRational,
    /// `M > 0`, the path-ball radius, in m/s.
    pub ball: CertificateRational,
    /// `delta > 0`, the restart interval, in s.
    pub step: CertificateRational,
    /// `J > 0`, the heat integral bound of the heat-bilinear lemma, in s/m.
    pub heat_integral: CertificateRational,
    /// `e_lo` in `(0, 27182818283/10^10]`, a rational lower bound of `e`.
    pub euler_lower: CertificateRational,
}

/// Checked substep records covering `[0, T]` for one problem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContinuationChain {
    problem: ProblemId,
    analytic_radius: CertificateRational,
    reference_order: u32,
    times: Vec<CertificateRational>,
    records: Vec<ContinuationRecord>,
    restart: ContinuationRestart,
    evidence: SupplierEvidence,
}

/// Refuses a factor checked on the real kernel for a `Complex` problem, then
/// one bound to another support or `rho`. The class comes first: a support
/// id encodes its problem, and so its class. A complex-kernel factor holds for
/// both classes; on a `Real` problem its support names another problem.
fn convection_binding(
    problem: &TerminalProblem3,
    analytic_radius: &CertificateRational,
    reference_order: u32,
    factor: &ConvectionFactor,
) -> Result<(), CertificateRefusal> {
    let Some(binding) = &factor.binding else {
        return Ok(());
    };
    if binding.field_class == FieldClass::Real && problem.field_class() == FieldClass::Complex {
        return Err(CertificateRefusal::FieldClassMismatch);
    }
    // No descriptor at this order means no certificate can match it.
    let expected = support::descriptor(problem, reference_order)
        .map_err(|_| CertificateRefusal::SupportMismatch)?
        .2;
    if binding.support != expected {
        return Err(CertificateRefusal::SupportMismatch);
    }
    if binding.analytic_radius != *analytic_radius {
        return Err(CertificateRefusal::AnalyticRadiusMismatch);
    }
    Ok(())
}

fn restart_checks(
    nu: &CertificateRational,
    restart: &ContinuationRestart,
) -> Result<(), CertificateRefusal> {
    let ContinuationRestart {
        ceiling,
        forcing,
        ball,
        step,
        heat_integral: heat,
        euler_lower,
    } = restart;
    for value in [ceiling, forcing, ball, step, heat, euler_lower] {
        admitted(value)?;
    }
    if ceiling.is_negative() || forcing.is_negative() {
        return Err(CertificateRefusal::NegativeOperand);
    }
    if !positive(ball) || !positive(step) || !positive(heat) {
        return Err(CertificateRefusal::NonPositiveRestart);
    }
    euler_bound(euler_lower)?;
    let image = ceiling
        .add(&step.multiply(forcing)?)?
        .add(&heat.multiply(&ball.square()?)?)?;
    if !at_most(&image, ball)? {
        return Err(CertificateRefusal::SelfMapExceeded);
    }
    let lipschitz = ball
        .multiply(heat)?
        .multiply(&CertificateRational::integer(2))?;
    if lipschitz.compare(&CertificateRational::integer(1))? != Ordering::Less {
        return Err(CertificateRefusal::ContractionFailed);
    }
    // `2 delta <= J^2 nu e_lo`.
    let reach = heat.square()?.multiply(nu)?.multiply(euler_lower)?;
    if !at_most(&step.add(step)?, &reach)? {
        return Err(CertificateRefusal::HeatIntegral);
    }
    Ok(())
}

impl ContinuationChain {
    /// `analytic_radius` is `rho`, in m; `reference_order` is the support
    /// order `n` of the admitted reference (4 for N4); `times` is
    /// `t_0 < ... < t_m` for `m` records. Refusals in order: `rho` width and
    /// sign, a zero `reference_order` (`ReferenceOrder`), lengths, time widths,
    /// start, each step (`Gap` if `t_i + h_i < t_(i+1)`, `Overlap` if
    /// greater), end, viscosity, convection bindings (a real-kernel factor on
    /// a `Complex` problem, `FieldClassMismatch`; a factor bound to another
    /// support at `reference_order`, `SupportMismatch`, or another `rho`,
    /// `AnalyticRadiusMismatch`),
    /// handoffs, ceiling, restart constants (widths,
    /// signs, `e_lo` outside `(0, 27182818283/10^10]` as `EulerBound`,
    /// self-map, contraction, heat integral).
    pub fn new(
        problem: &TerminalProblem3,
        analytic_radius: CertificateRational,
        reference_order: u32,
        times: Vec<CertificateRational>,
        records: Vec<ContinuationRecord>,
        restart: ContinuationRestart,
    ) -> Result<Self, CertificateRefusal> {
        admitted(&analytic_radius)?;
        if !positive(&analytic_radius) {
            return Err(CertificateRefusal::NonPositiveAnalyticRadius);
        }
        if reference_order == 0 {
            return Err(CertificateRefusal::ReferenceOrder);
        }
        if records.is_empty() || times.len() != records.len() + 1 {
            return Err(CertificateRefusal::PartitionLength);
        }
        for time in &times {
            admitted(time)?;
        }
        if !times[0].is_zero() {
            return Err(CertificateRefusal::PartitionStart);
        }
        for (substep, (record, pair)) in records.iter().zip(times.windows(2)).enumerate() {
            match pair[0].add(&record.operands.width)?.compare(&pair[1])? {
                Ordering::Less => return Err(CertificateRefusal::PartitionGap { substep }),
                Ordering::Greater => return Err(CertificateRefusal::PartitionOverlap { substep }),
                Ordering::Equal => {}
            }
        }
        if times[records.len()] != CertificateRational::exact(problem.time()) {
            return Err(CertificateRefusal::PartitionEnd);
        }
        let nu = CertificateRational::exact(problem.viscosity());
        if records.iter().any(|record| record.viscosity != nu) {
            return Err(CertificateRefusal::ViscosityMismatch);
        }
        let mut evidence = SupplierEvidence::Conditional;
        for record in &records {
            let factor = &record.operands.convection;
            convection_binding(problem, &analytic_radius, reference_order, factor)?;
            evidence = evidence.meet(factor.evidence());
        }
        for (substep, pair) in records.windows(2).enumerate() {
            if pair[0].operands.outgoing != pair[1].operands.incoming {
                return Err(CertificateRefusal::HandoffMismatch { substep });
            }
        }
        for (substep, record) in records.iter().enumerate() {
            let reach = record.operands.velocity.add(&record.operands.barrier)?;
            if !at_most(&reach, &restart.ceiling)? {
                return Err(CertificateRefusal::CeilingExceeded { substep });
            }
        }
        restart_checks(&nu, &restart)?;
        Ok(Self {
            problem: problem.id().clone(),
            analytic_radius,
            reference_order,
            times,
            records,
            restart,
            evidence,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// The support order `n` of the reference the records bound.
    pub fn reference_order(&self) -> u32 {
        self.reference_order
    }
    /// `Conditional`, met with every convection factor's evidence. The
    /// scalar records still need to be linked to the Lean premises.
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    pub fn times(&self) -> &[CertificateRational] {
        &self.times
    }
    pub fn records(&self) -> &[ContinuationRecord] {
        &self.records
    }
    pub fn restart(&self) -> &ContinuationRestart {
        &self.restart
    }

    /// `r_m`, the last outgoing radius.
    pub fn terminal_radius(&self) -> &CertificateRational {
        match self.records.last() {
            Some(record) => &record.operands.outgoing,
            None => unreachable!("a chain has at least one record"),
        }
    }

    /// Whether `r_m <= claimed`. Refuses a claim wider than `OPERAND_BITS`.
    pub fn terminal_meets(
        &self,
        claimed: &CertificateRational,
    ) -> Result<bool, CertificateRefusal> {
        admitted(claimed)?;
        at_most(self.terminal_radius(), claimed)
    }
}

mod lean;
mod synthesis;

pub use synthesis::{
    SYNTHESIS_GRID_BITS, SynthesisPlan, SynthesisPlanRefusal, SynthesisRefusal, synthesise_chain,
};

#[cfg(test)]
mod tests;
