//! The steady centre of Theorem G: residual, analytic mass, distance to the
//! datum, and the endpoint of the reference against it.
//!
//! A [`SteadyCentre`] is an [`EnergyCentre`] (module supported, mean free,
//! solenoidal, sine only in the translated frame, with `H_0(z)`) and an
//! analytic radius `sigma`. In the frame of
//! [`ReferenceCurve`](super::ReferenceCurve) every row is `v sin(kappa x)`;
//! with `b_l = s v/2` on the representative `l` of the row's pair (`s` the
//! sign of the row's frequency), `z = sum_(l > 0) 2 b_l sin(kappa_l x)`, the
//! convention of [`BernsteinReference`](super::BernsteinReference) and of
//! the defect. [`SteadyCentre::new`] computes outward uppers of
//!
//! ```text
//! ||r_z||_2,       r_z = nu A z + Pi B(z, z) - g,   g = -nu Delta U,
//! A_sigma(z) = sum_(signed l) e^(sigma q_l) |hat z_l| = sum_rows e^(sigma q) |v|,
//! ||U - z||_2,
//! ```
//!
//! with `||w||_2^2 = |T| sum_(signed l) |hat w_l|^2 = 2 |T| sum_(l > 0) |w_l|^2`.
//! At a positive output `m` the residual is
//!
//! ```text
//! r_m = nu |kappa_m|^2 (b_m - U_m) + Pi_m sum_(p + q = m) (kappa_q . b_p) b_q,
//! ```
//!
//! the sum over ordered signed pairs, the conjugate `-l` carrying `-b_l`,
//! `p` parallel to `q` skipped (`kappa_q . b_p = 0` exactly). The centre
//! lives at `q <= N_z`, the least integer with every row of `z` and of `U`
//! inside for every pinned `pi`, so `r_z` lives at `q <= 2 N_z`; every output
//! is enumerated, and the residual's analytic tail
//!
//! ```text
//! E_res(N) = sum_(q > N) e^(sigma q) |hat r_l| / (nu q^2)
//! ```
//!
//! is exactly zero for `N >= 2 N_z` ([`SteadyCentre::residual_tail`]). The
//! scales `kappa = (pi/D) n` enter as outward [`Enclosure`]s with the pinned
//! `pi`; the Leray projector has exact rational entries in the integer wave
//! `n`.
//!
//! [`SteadyCentre::certify`] checks the uppers against supplied
//! [`CentreBounds`] and binds the centre's [`CoercivityCertificate`]. Theorem
//! G is not authored here, so a [`CentreCertificate`] is
//! [`SupplierEvidence::Conditional`]. [`EndpointMismatch`] bounds
//! `||v(b) - z||_2` from the reference's last control.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::dyadic::{Dyadic, Enclosure};
use super::energy::{CoercivityCertificate, EnergyCentre, WaveScale, canonical, checked, dot, pi};
use super::identity::{CentreId, ProblemId};
use super::pressure::pinned_pi_upper;
use super::problem::TerminalProblem3;
use super::verdict::{SupplierEvidence, admitted};
use crate::cartesian::ExactRational3;
use std::cmp::Ordering;

mod endpoint;
mod residual;

pub use endpoint::EndpointMismatch;
pub use residual::CENTRE_PAIR_WORK;

/// Largest admitted support radius `N_z` of a centre, in 1/m.
pub const CENTRE_SUPPORT_CAP: u32 = 1024;

/// One positive representative `l` of a finite sine field
/// `sum_(l > 0) 2 b_l sin(kappa_l x)`, with its integer wave `n` and `b_l`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Coefficient {
    frequency: [i64; 3],
    wave: [i64; 3],
    value: [Enclosure; 3],
}

/// A finite sine field, sorted by representative.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SineField(Vec<Coefficient>);

impl SineField {
    /// Rows `v sin(kappa_l x)`, each read as `b = s v/2` on its
    /// representative; repeated pairs add.
    fn new(
        scale: &WaveScale,
        rows: impl Iterator<Item = ([i64; 3], [ExactRational3; 3])>,
    ) -> Result<Self, CertificateRefusal> {
        let mut out: Vec<Coefficient> = Vec::new();
        for (l, v) in rows {
            let (frequency, sign) = canonical(l)?;
            let mut value = [Enclosure::ZERO; 3];
            for (slot, v) in value.iter_mut().zip(v) {
                let half = CertificateRational::exact(v).half()?;
                let half = Enclosure::from_rational(&half)?;
                *slot = if sign < 0 { half.negate() } else { half };
            }
            out.push(Coefficient {
                frequency,
                wave: scale.wave(frequency)?,
                value,
            });
        }
        out.sort_unstable_by_key(|c| c.frequency);
        let mut merged: Vec<Coefficient> = Vec::with_capacity(out.len());
        for c in out {
            match merged.last_mut() {
                Some(last) if last.frequency == c.frequency => {
                    for (slot, x) in last.value.iter_mut().zip(c.value) {
                        *slot = slot.sum(x)?;
                    }
                }
                _ => merged.push(c),
            }
        }
        Ok(Self(merged))
    }

    pub(super) fn coefficients(&self) -> &[Coefficient] {
        &self.0
    }

    /// `b_l` on the representative `l`; zero off the field.
    pub(super) fn at(&self, l: [i64; 3]) -> [Enclosure; 3] {
        self.0
            .binary_search_by_key(&l, |c| c.frequency)
            .map_or([Enclosure::ZERO; 3], |i| self.0[i].value)
    }

    /// The largest `|n|^2`, `0` for the empty field.
    fn reach(&self) -> Result<i64, CertificateRefusal> {
        let mut largest = 0;
        for c in &self.0 {
            largest = largest.max(dot(c.wave, c.wave)?);
        }
        Ok(largest)
    }
}

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

/// An upper of `sum_a |x_a|^2`.
fn square_upper(x: &[Enclosure; 3]) -> Result<Dyadic, CertificateRefusal> {
    let mut sum = Dyadic::ZERO;
    for x in x {
        let m = x.magnitude_upper();
        sum = plus(sum, up(m, m)?)?;
    }
    Ok(sum)
}

/// `sqrt(2 |T| sum)`, rounded up: the physical `L^2` norm of a sine field
/// whose positive coefficients have `sum |w_l|^2 <= sum`.
pub(super) fn physical_upper(
    volume: &CertificateRational,
    sum: Dyadic,
) -> Result<CertificateRational, CertificateRefusal> {
    let mass = Enclosure::from_rational(volume)?.shifted(1)?.upper();
    up(mass, sum)?.sqrt_upper()?.to_rational()
}

/// `|T| = L_1 L_2 L_3`.
fn volume(problem: &TerminalProblem3) -> Result<CertificateRational, CertificateRefusal> {
    let mut volume = CertificateRational::integer(1);
    for length in problem.lengths() {
        volume = volume.multiply(&CertificateRational::exact(length))?;
    }
    Ok(volume)
}

/// The least integer `M` in `1..=CENTRE_SUPPORT_CAP` with
/// `reach pi_hi^2 <= (D M)^2`, so `q <= M` for every pinned `pi`.
fn support_radius(scale: &WaveScale, reach: i64) -> Result<u32, CertificateRefusal> {
    let d = CertificateRational::integer(scale.denominator());
    let pi = pinned_pi_upper().square()?;
    let reach = CertificateRational::integer(reach).multiply(&pi)?;
    for radius in 1..=CENTRE_SUPPORT_CAP {
        let ball = d
            .multiply(&CertificateRational::integer(i64::from(radius)))?
            .square()?;
        if reach.compare(&ball)? != Ordering::Greater {
            return Ok(radius);
        }
    }
    Err(CertificateRefusal::Capacity)
}

/// A centre with its exact uppers, before any supplied bound. Built only by
/// [`SteadyCentre::new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SteadyCentre {
    energy: EnergyCentre,
    analytic_radius: CertificateRational,
    /// `|T|`, for the physical norms.
    volume: CertificateRational,
    field: SineField,
    support: u32,
    signed_outputs: usize,
    pairs: usize,
    residual: CertificateRational,
    mass: CertificateRational,
    distance: CertificateRational,
}

impl SteadyCentre {
    /// Refusals in order: a centre of another problem (`ProblemMismatch`); a
    /// wide or nonpositive `sigma` (`OperandWidth`,
    /// `NonPositiveAnalyticRadius`); a centre or datum beyond
    /// `q <= CENTRE_SUPPORT_CAP`, more than [`CENTRE_PAIR_WORK`] ordered
    /// pairs, or exhausted arithmetic (`Capacity`).
    pub fn new(
        problem: &TerminalProblem3,
        centre: EnergyCentre,
        analytic_radius: &CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        if centre.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        admitted(analytic_radius)?;
        if analytic_radius.is_negative() || analytic_radius.is_zero() {
            return Err(CertificateRefusal::NonPositiveAnalyticRadius);
        }
        let scale = WaveScale::new(problem)?;
        let field = SineField::new(
            &scale,
            centre
                .rows()
                .iter()
                .map(|row| (row.frequency, row.velocity)),
        )?;
        let datum = datum(problem, &scale)?;
        let support = support_radius(&scale, field.reach()?.max(datum.reach()?))?;
        let volume = volume(problem)?;
        let viscosity = CertificateRational::exact(problem.viscosity());
        let residual = residual::residual(&scale, &field, &datum, &viscosity, &volume)?;
        let mut distance = Dyadic::ZERO;
        for l in union(&field, &datum) {
            let (z, u) = (field.at(l), datum.at(l));
            let mut gap = [Enclosure::ZERO; 3];
            for ((slot, z), u) in gap.iter_mut().zip(z).zip(u) {
                *slot = z.subtract(u)?;
            }
            distance = plus(distance, square_upper(&gap)?)?;
        }
        Ok(Self {
            mass: mass(&scale, &field, analytic_radius)?,
            distance: physical_upper(&volume, distance)?,
            residual: residual.upper,
            signed_outputs: 2 * residual.outputs,
            pairs: residual.pairs,
            energy: centre,
            analytic_radius: analytic_radius.clone(),
            volume,
            field,
            support,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        self.energy.problem()
    }
    pub fn id(&self) -> &CentreId {
        self.energy.id()
    }
    /// The checked rows and `H_0(z)`.
    pub fn energy(&self) -> &EnergyCentre {
        &self.energy
    }
    /// `sigma`, in m: the radius of `A_sigma` and of the residual tail.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `N_z`, in 1/m: every row of `z` and of `U` has `q <= N_z`.
    pub fn support_radius(&self) -> u32 {
        self.support
    }
    /// `2 N_z`: the residual lives at `q <= 2 N_z`.
    pub fn residual_support(&self) -> u32 {
        2 * self.support
    }
    /// Signed output frequencies the residual covers.
    pub fn signed_outputs(&self) -> usize {
        self.signed_outputs
    }
    /// Ordered signed pairs `(p, q)` with `p + q` a positive output.
    pub fn pairs(&self) -> usize {
        self.pairs
    }
    /// An upper of `||r_z||_2`.
    pub fn residual_upper(&self) -> &CertificateRational {
        &self.residual
    }
    /// An upper of `A_sigma(z)`.
    pub fn mass_upper(&self) -> &CertificateRational {
        &self.mass
    }
    /// An upper of `||U - z||_2`.
    pub fn distance_upper(&self) -> &CertificateRational {
        &self.distance
    }
    /// An upper of `H_0(z)`, from [`EnergyCentre`].
    pub fn h0_upper(&self) -> &CertificateRational {
        self.energy.h0_upper()
    }
    /// `E_res(N)`: zero when `2 N_z <= N`, since `r_z` lives at
    /// `q <= 2 N_z`; `None` otherwise, as no tail is bounded here.
    pub fn residual_tail(&self, cutoff: u32) -> Option<CertificateRational> {
        (self.residual_support() <= cutoff).then(CertificateRational::zero)
    }

    pub(super) fn field(&self) -> &SineField {
        &self.field
    }

    /// Binds `coercivity` and checks every upper against `bounds`. Refusals
    /// in order: a coercivity certificate of another problem or centre
    /// (`CentreCoercivityMismatch`); a wide or negative bound
    /// (`OperandWidth`, `NegativeOperand`); `||r_z||_2` above `eps_z`
    /// (`CentreResidual`), `A_sigma(z)` above `S_z` (`CentreMass`),
    /// `||U - z||_2` above its bound (`CentreDistance`), `H_0(z)` above the
    /// certificate's `H*` (`EnergyCentreNorm`).
    pub fn certify(
        &self,
        bounds: &CentreBounds,
        coercivity: &CoercivityCertificate,
    ) -> Result<CentreCertificate, CertificateRefusal> {
        if coercivity.problem() != self.problem() || coercivity.centre() != self.id() {
            return Err(CertificateRefusal::CentreCoercivityMismatch);
        }
        let supplied = [&bounds.residual, &bounds.mass, &bounds.distance];
        for value in supplied {
            admitted(value)?;
            if value.is_negative() {
                return Err(CertificateRefusal::NegativeOperand);
            }
        }
        let checks = [
            (
                &self.residual,
                &bounds.residual,
                CertificateRefusal::CentreResidual,
            ),
            (&self.mass, &bounds.mass, CertificateRefusal::CentreMass),
            (
                &self.distance,
                &bounds.distance,
                CertificateRefusal::CentreDistance,
            ),
            (
                self.h0_upper(),
                coercivity.h_star(),
                CertificateRefusal::EnergyCentreNorm,
            ),
        ];
        for (upper, bound, refusal) in checks {
            if upper.compare(bound)? == Ordering::Greater {
                return Err(refusal);
            }
        }
        Ok(CentreCertificate {
            centre: self.clone(),
            coercivity: coercivity.clone(),
            bounds: bounds.clone(),
        })
    }
}

/// The datum `U` as a sine field.
fn datum(problem: &TerminalProblem3, scale: &WaveScale) -> Result<SineField, CertificateRefusal> {
    SineField::new(
        scale,
        problem.modes().iter().map(|mode| {
            let sine = mode.sine();
            (sine.frequency().map(i64::from), sine.velocity())
        }),
    )
}

/// The representatives of either field, sorted, once.
fn union(a: &SineField, b: &SineField) -> Vec<[i64; 3]> {
    let mut all: Vec<_> = a
        .coefficients()
        .iter()
        .chain(b.coefficients())
        .map(|c| c.frequency)
        .collect();
    all.sort_unstable();
    all.dedup();
    all
}

/// `sum_(l > 0) 2 |b_l| e^(sigma q_up)`, `q_up = (pi_hi/D) sqrt_up(|n|^2)`,
/// every step rounded up.
fn mass(
    scale: &WaveScale,
    field: &SineField,
    analytic_radius: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let inverse = Enclosure::from_rational(&scale.inverse_denominator()?)?;
    let pi_over_d = pi()?.multiply(inverse)?.upper();
    let sigma = Enclosure::from_rational(analytic_radius)?.upper();
    let mut sum = Dyadic::ZERO;
    for c in field.coefficients() {
        let norm = Enclosure::integer(i128::from(dot(c.wave, c.wave)?))?;
        let q = up(pi_over_d, norm.upper().sqrt_upper()?)?;
        let weight = up(sigma, q)?.exp_upper()?;
        let speed = Enclosure::point(square_upper(&c.value)?.sqrt_upper()?)
            .shifted(1)?
            .upper();
        sum = plus(sum, up(weight, speed)?)?;
    }
    sum.to_rational()
}

/// Supplier bounds of a centre, each checked to dominate its upper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CentreBounds {
    /// `eps_z >= ||r_z||_2`.
    pub residual: CertificateRational,
    /// `S_z >= A_sigma(z)`.
    pub mass: CertificateRational,
    /// `>= ||U - z||_2`.
    pub distance: CertificateRational,
}

/// A centre whose uppers meet the supplied [`CentreBounds`], bound to its
/// [`CoercivityCertificate`]. Sealed: built only by
/// [`SteadyCentre::certify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CentreCertificate {
    centre: SteadyCentre,
    coercivity: CoercivityCertificate,
    bounds: CentreBounds,
}

impl CentreCertificate {
    pub fn problem(&self) -> &ProblemId {
        self.centre.problem()
    }
    pub fn id(&self) -> &CentreId {
        self.centre.id()
    }
    /// The centre with its computed uppers.
    pub fn centre(&self) -> &SteadyCentre {
        &self.centre
    }
    /// The coercivity certificate of the same problem and centre.
    pub fn coercivity(&self) -> &CoercivityCertificate {
        &self.coercivity
    }
    /// The accepted bounds.
    pub fn bounds(&self) -> &CentreBounds {
        &self.bounds
    }
    /// `alpha`: `Q_z(w) >= alpha ||w||_2^2`.
    pub fn level(&self) -> &CertificateRational {
        self.coercivity.level()
    }
    /// The accepted `eps_z >= ||r_z||_2`.
    pub fn residual(&self) -> &CertificateRational {
        &self.bounds.residual
    }
    /// The accepted `S_z >= A_sigma(z)`.
    pub fn mass(&self) -> &CertificateRational {
        &self.bounds.mass
    }
    /// The accepted bound of `||U - z||_2`.
    pub fn distance(&self) -> &CertificateRational {
        &self.bounds.distance
    }
    /// The accepted `H* >= H_0(z)`.
    pub fn h_star(&self) -> &CertificateRational {
        self.coercivity.h_star()
    }
    /// `E_res(N)`, as [`SteadyCentre::residual_tail`].
    pub fn residual_tail(&self, cutoff: u32) -> Option<CertificateRational> {
        self.centre.residual_tail(cutoff)
    }
    /// `bound - upper` of the residual, mass, distance and `H_0`, in that
    /// order, each nonnegative.
    pub fn margins(&self) -> Result<[CertificateRational; 4], CertificateRefusal> {
        let c = &self.centre;
        Ok([
            self.bounds.residual.subtract(&c.residual)?,
            self.bounds.mass.subtract(&c.mass)?,
            self.bounds.distance.subtract(&c.distance)?,
            self.h_star().subtract(c.h0_upper())?,
        ])
    }
    /// `Conditional`: Theorem G, which consumes the bounds, is not authored.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// `a + b`; `Capacity` on overflow.
fn sum(a: [i64; 3], b: [i64; 3]) -> Result<[i64; 3], CertificateRefusal> {
    let mut out = [0; 3];
    for ((slot, x), y) in out.iter_mut().zip(a).zip(b) {
        *slot = checked(x.checked_add(y))?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
