//! Rational uppers of the `L^2`-to-analytic conversion constants.
//!
//! For a module field `w` with `hat w` on the band `B` of frequencies,
//! Cauchy-Schwarz and Parseval `||w||_2^2 = |T| sum |hat w_l|^2` give
//! `A_sigma(w) = sum_B e^(sigma q) |hat w_l| <= C(B, sigma) ||w||_2` with
//!
//! ```text
//! C(B, sigma) = [(1/|T|) sum_(l in B, l != 0) e^(2 sigma q_l)]^(1/2),   q = |kappa|,
//! ```
//!
//! over signed frequencies. [`ConversionConstants::new`] enumerates the
//! module points of the box that holds `q <= N` and bounds `C(L_0)`,
//! `C(N/2)`, `C((N/2, L_0])` and `C(N)`. Membership is decided as
//! [`EnergyCutoff`](super::super::EnergyCutoff) decides it: `q <= L` is
//! `|n|^2 pi^2 <= (D L)^2`, and a point is counted in a band whenever some
//! pinned `pi` puts it there (`|n|^2 <= F_lo(L_2)` and `|n|^2 > F_hi(L_1)`),
//! which can only raise the sum. The weight is
//! `e^(2 sigma q_up)`, `q_up = (pi_hi/D) sqrt_up(|n|^2)`, enclosed once per
//! distinct `|n|^2` by the Taylor upper of `Dyadic::exp_upper`.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::energy::{ENERGY_BOX_WORK, WaveScale, checked, dot, isqrt, pi, threshold};
use super::super::identity::ProblemId;
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::problem::TerminalProblem3;
use super::super::support::SupportLattice;
use super::super::verdict::admitted;
use super::exponential::Exponential;

/// Largest enumerated box `prod_a (2 b_a + 1)`. For `N = 100`, the terminal fixture torus
/// needs 951,615 points.
pub const TUBE_CONVERSION_WORK: u64 = ENERGY_BOX_WORK;

/// One of the four conversion constants of the tube.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConversionConstant {
    /// `C(L_0)`, the base conversion of the guard and of Lemma A.
    Base,
    /// `C(N/2)`, the half split of Lemma B.
    Half,
    /// `C((N/2, L_0])`, the band between the half split and the parent.
    Band,
    /// `C(N)`, the handoff conversion `x_z >= C(N) delta_z`.
    Child,
}

impl ConversionConstant {
    /// All four, in check order.
    pub const ALL: [Self; 4] = [Self::Base, Self::Half, Self::Band, Self::Child];
}

/// The supplier's constants, each checked against its computed upper; the
/// envelopes use these values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuppliedConversion {
    /// `>= C(L_0)`.
    pub base: CertificateRational,
    /// `>= C(N/2)`.
    pub half: CertificateRational,
    /// `>= C((N/2, L_0])`; any `>= 0` when `N/2 >= L_0` (empty band).
    pub band: CertificateRational,
    /// `>= C(N)`.
    pub child: CertificateRational,
}

impl SuppliedConversion {
    pub fn value(&self, which: ConversionConstant) -> &CertificateRational {
        match which {
            ConversionConstant::Base => &self.base,
            ConversionConstant::Half => &self.half,
            ConversionConstant::Band => &self.band,
            ConversionConstant::Child => &self.child,
        }
    }
}

/// Outward uppers of the four constants with their signed mode counts, for
/// one problem, `sigma`, `L_0` and `N`. Sealed: built only by
/// [`ConversionConstants::new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConversionConstants {
    problem: ProblemId,
    analytic_radius: CertificateRational,
    base_cutoff: u32,
    child_cutoff: u32,
    uppers: [CertificateRational; 4],
    counts: [usize; 4],
    shells: usize,
}

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

/// `[F_hi, F_lo]` of `q <= L` for `L = numerator/denominator`.
fn thresholds(
    scale: &WaveScale,
    numerator: u32,
    denominator: u128,
) -> Result<[i64; 2], CertificateRefusal> {
    let reach = CertificateRational::new(
        i128::from(scale.denominator()) * i128::from(numerator),
        denominator,
    )?
    .square()?;
    Ok([
        threshold(&pinned_pi_upper(), &reach)?,
        threshold(&pinned_pi_lower(), &reach)?,
    ])
}

impl ConversionConstants {
    /// Refusals: `sigma` wide (`OperandWidth`) or `<= 0`
    /// (`NonPositiveAnalyticRadius`); a zero cutoff (`TubeCascade`); a box
    /// above [`TUBE_CONVERSION_WORK`] points (`Capacity`), before the scan;
    /// overflow (`Capacity`).
    pub fn new(
        problem: &TerminalProblem3,
        analytic_radius: &CertificateRational,
        base_cutoff: u32,
        child_cutoff: u32,
    ) -> Result<Self, CertificateRefusal> {
        admitted(analytic_radius)?;
        if analytic_radius.is_negative() || analytic_radius.is_zero() {
            return Err(CertificateRefusal::NonPositiveAnalyticRadius);
        }
        if base_cutoff == 0 || child_cutoff == 0 {
            return Err(CertificateRefusal::TubeCascade);
        }
        let scale = WaveScale::new(problem)?;
        let lattice = SupportLattice::new(problem, 1)?;
        let base = thresholds(&scale, base_cutoff, 1)?;
        let half = thresholds(&scale, child_cutoff, 2)?;
        let child = thresholds(&scale, child_cutoff, 1)?;
        let outer = base[1].max(child[1]);
        let root = isqrt(outer);
        let bounds = scale.factors().map(|c| root / c);
        let mut work = 1_u64;
        for bound in bounds {
            let side = checked(u64::try_from(bound).ok().and_then(|b| b.checked_mul(2)))? + 1;
            work = checked(work.checked_mul(side))?;
        }
        if work > TUBE_CONVERSION_WORK {
            return Err(CertificateRefusal::Capacity);
        }
        let mut norms = Vec::new();
        for l0 in -bounds[0]..=bounds[0] {
            for l1 in -bounds[1]..=bounds[1] {
                for l2 in -bounds[2]..=bounds[2] {
                    let l = [l0, l1, l2];
                    if l == [0; 3] {
                        continue;
                    }
                    let n = scale.wave(l)?;
                    let norm = dot(n, n)?;
                    if norm <= outer && lattice.contains(l)? {
                        norms.push(norm);
                    }
                }
            }
        }
        norms.sort_unstable();
        let exponential = Exponential::new()?;
        let pi_over_d = pi()?
            .multiply(Enclosure::from_rational(&scale.inverse_denominator()?)?)?
            .upper();
        let twice = Enclosure::from_rational(analytic_radius)?
            .shifted(1)?
            .upper();
        // Bands in `ConversionConstant::ALL` order: `(F_hi(L_1), F_lo(L_2)]`.
        let bands = [
            (None, base[1]),
            (None, half[1]),
            (Some(half[0]), base[1]),
            (None, child[1]),
        ];
        let mut sums = [Dyadic::ZERO; 4];
        let mut counts = [0_usize; 4];
        let mut shells = 0;
        let mut start = 0;
        while start < norms.len() {
            let norm = norms[start];
            let mut end = start;
            while end < norms.len() && norms[end] == norm {
                end += 1;
            }
            let multiplicity = end - start;
            start = end;
            shells += 1;
            let q = up(
                pi_over_d,
                Enclosure::integer(i128::from(norm))?.upper().sqrt_upper()?,
            )?;
            let weight = exponential.grow(Enclosure::point(up(twice, q)?))?.upper();
            let weighted = up(weight, Enclosure::integer(multiplicity as i128)?.upper())?;
            for (band, (sum, count)) in bands.iter().zip(sums.iter_mut().zip(&mut counts)) {
                let above = band.0.is_none_or(|floor| norm > floor);
                if above && norm <= band.1 {
                    *sum = plus(*sum, weighted)?;
                    *count += multiplicity;
                }
            }
        }
        let mut volume = CertificateRational::new(1, 1)?;
        for length in problem.lengths() {
            volume = volume.multiply(&CertificateRational::exact(length))?;
        }
        let inverse = volume
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the lengths are positive"));
        let inverse = Enclosure::from_rational(&inverse)?.upper();
        let mut uppers = std::array::from_fn(|_| CertificateRational::zero());
        for (slot, sum) in uppers.iter_mut().zip(sums) {
            *slot = up(sum, inverse)?.sqrt_upper()?.to_rational()?;
        }
        Ok(Self {
            problem: problem.id().clone(),
            analytic_radius: analytic_radius.clone(),
            base_cutoff,
            child_cutoff,
            uppers,
            counts,
            shells,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `sigma`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `L_0`, in 1/m.
    pub fn base_cutoff(&self) -> u32 {
        self.base_cutoff
    }
    /// `N`, in 1/m.
    pub fn child_cutoff(&self) -> u32 {
        self.child_cutoff
    }
    /// The outward upper of `which`.
    pub fn upper(&self, which: ConversionConstant) -> &CertificateRational {
        &self.uppers[which as usize]
    }
    /// Signed module frequencies counted in the band of `which`.
    pub fn count(&self, which: ConversionConstant) -> usize {
        self.counts[which as usize]
    }
    /// Distinct `|n|^2` with `q <= max(L_0, N)`, one exponential each.
    pub fn shells(&self) -> usize {
        self.shells
    }
}
