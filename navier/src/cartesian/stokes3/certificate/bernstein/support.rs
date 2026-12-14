//! The physical support `q <= N_v` of a Bernstein reference.
//!
//! The ball is decided as the energy cutoff decides its low set: with
//! `kappa = (pi/D) n`, `q <= N_v` is `|n|^2 pi^2 <= (D N_v)^2`, a module point
//! is inside for every pinned `pi` when `|n|^2 <= F_hi`, outside when
//! `|n|^2 > F_lo`, and undecided between, which refuses the radius.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::energy::{ENERGY_BOX_WORK, WaveScale, canonical, checked, dot, isqrt, threshold};
use super::super::identity::{PhysicalSupportId, ProblemId};
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::problem::TerminalProblem3;
use super::super::support::{SupportLattice, positive};

/// The default radius `N_v` of Theorem M′.
pub const PHYSICAL_SUPPORT_RADIUS: u32 = 32;
/// The largest admitted radius, that of the T-start variant.
pub const PHYSICAL_SUPPORT_CAP: u32 = 40;
/// The largest admitted number of representatives; `N_v = 40` has 2303 on
/// the terminal fixture torus. The scanned box is bounded by [`ENERGY_BOX_WORK`], since
/// long periods make it large for any radius.
pub const PHYSICAL_SUPPORT_ROWS: usize = 4096;

/// Why a supplied frequency list is not the physical support.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhysicalSupportDefect {
    /// The zero frequency: the reference is mean free.
    Mean,
    /// The first nonzero component is negative: not the pair's representative.
    Representative,
    /// Not in `Lambda`.
    Module,
    /// `q > N_v` for every pinned `pi`.
    Outside,
    /// The side of `q = N_v` depends on `pi` in the pinned interval.
    Undecided,
    /// The frequency is listed twice.
    Duplicate,
    /// A frequency of the ball is not listed.
    Missing,
    /// Every frequency is listed once, but not in the canonical order.
    Order,
}

/// All nonzero module frequencies with `q <= N_v`, one positive
/// representative per pair `{l, -l}`, ordered by `(|n|^2, l)`, with their
/// integer waves `n`, `kappa = (pi/D) n`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalSupport {
    problem: ProblemId,
    lattice: SupportLattice,
    scale: WaveScale,
    radius: u32,
    low_bound: i64,
    high_bound: i64,
    frequencies: Vec<[i64; 3]>,
    waves: Vec<[i64; 3]>,
    id: PhysicalSupportId,
}

impl PhysicalSupport {
    /// Refusals: a radius outside `1..=PHYSICAL_SUPPORT_CAP`
    /// (`BernsteinSupportRadius`); a box above [`ENERGY_BOX_WORK`] points
    /// (`Capacity`), before the scan; in scan order, a representative beyond
    /// [`PHYSICAL_SUPPORT_ROWS`] (`Capacity`) or a module point the pinned
    /// `pi` does not decide (`BernsteinSupport` with `Undecided`). Overflow
    /// is `Capacity`.
    pub fn new(problem: &TerminalProblem3, radius: u32) -> Result<Self, CertificateRefusal> {
        if radius == 0 || radius > PHYSICAL_SUPPORT_CAP {
            return Err(CertificateRefusal::BernsteinSupportRadius);
        }
        let lattice = SupportLattice::new(problem, 1)?;
        let scale = WaveScale::new(problem)?;
        let reach = CertificateRational::integer(scale.denominator())
            .multiply(&CertificateRational::integer(i64::from(radius)))?
            .square()?;
        let low_bound = threshold(&pinned_pi_upper(), &reach)?;
        let high_bound = threshold(&pinned_pi_lower(), &reach)?;
        // `|n_a| <= sqrt(F_lo)` on the ball, and `n_a = c_a l_a`.
        let root = isqrt(high_bound);
        let bounds = scale.factors().map(|c| root / c);
        let mut work = 1_u64;
        for bound in bounds {
            let side = checked(u64::try_from(bound).ok().and_then(|b| b.checked_mul(2)))? + 1;
            work = checked(work.checked_mul(side))?;
        }
        if work > ENERGY_BOX_WORK {
            return Err(CertificateRefusal::Capacity);
        }
        let mut rows = Vec::new();
        for l0 in 0..=bounds[0] {
            for l1 in -bounds[1]..=bounds[1] {
                for l2 in -bounds[2]..=bounds[2] {
                    let l = [l0, l1, l2];
                    if !positive(&l) || !lattice.contains(l)? {
                        continue;
                    }
                    let n = scale.wave(l)?;
                    let norm = dot(n, n)?;
                    if norm <= low_bound {
                        if rows.len() == PHYSICAL_SUPPORT_ROWS {
                            return Err(CertificateRefusal::Capacity);
                        }
                        rows.push((norm, l, n));
                    } else if norm <= high_bound {
                        return Err(CertificateRefusal::BernsteinSupport {
                            frequency: l,
                            defect: PhysicalSupportDefect::Undecided,
                        });
                    }
                }
            }
        }
        rows.sort_unstable_by_key(|(norm, l, _)| (*norm, *l));
        Ok(Self {
            problem: problem.id().clone(),
            lattice,
            scale,
            radius,
            low_bound,
            high_bound,
            frequencies: rows.iter().map(|(_, l, _)| *l).collect(),
            waves: rows.iter().map(|(_, _, n)| *n).collect(),
            id: PhysicalSupportId::new(problem.id(), radius)?,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `N_v`, in 1/m.
    pub fn radius(&self) -> u32 {
        self.radius
    }
    /// The positive representatives, in canonical order.
    pub fn frequencies(&self) -> &[[i64; 3]] {
        &self.frequencies
    }
    /// The integer waves `n(l)`, `kappa = (pi/D) n`, in the same order.
    pub fn waves(&self) -> &[[i64; 3]] {
        &self.waves
    }
    /// `D` of `kappa = (pi/D) n`.
    pub fn wave_denominator(&self) -> i64 {
        self.scale.denominator()
    }
    /// Signed frequencies, `2` per representative.
    pub fn signed_count(&self) -> usize {
        2 * self.frequencies.len()
    }
    pub fn id(&self) -> &PhysicalSupportId {
        &self.id
    }
    pub(super) fn scale(&self) -> &WaveScale {
        &self.scale
    }

    /// The row representing the pair of `l` and the sign `s` with
    /// `l = s rep`; `None` off the support.
    pub(super) fn locate(&self, l: [i64; 3]) -> Result<Option<(usize, i64)>, CertificateRefusal> {
        let (representative, sign) = canonical(l)?;
        let row = self.frequencies.iter().position(|f| *f == representative);
        Ok(row.map(|row| (row, sign)))
    }

    /// Whether `modes` is exactly [`Self::frequencies`]. Refusals
    /// (`BernsteinSupport`), per row in order, first failing row first: zero,
    /// not a representative, off `Lambda`, outside the ball; then a repeated
    /// frequency, the first absent frequency of the ball, and the first row
    /// out of canonical order.
    pub(super) fn admit(&self, modes: &[[i64; 3]]) -> Result<(), CertificateRefusal> {
        let refuse =
            |frequency, defect| Err(CertificateRefusal::BernsteinSupport { frequency, defect });
        for &l in modes {
            if l == [0; 3] {
                return refuse(l, PhysicalSupportDefect::Mean);
            }
            if !positive(&l) {
                return refuse(l, PhysicalSupportDefect::Representative);
            }
            if !self.lattice.contains(l)? {
                return refuse(l, PhysicalSupportDefect::Module);
            }
            let n = self.scale.wave(l)?;
            let norm = dot(n, n)?;
            if norm > self.high_bound {
                return refuse(l, PhysicalSupportDefect::Outside);
            }
            if norm > self.low_bound {
                return refuse(l, PhysicalSupportDefect::Undecided);
            }
        }
        if modes == self.frequencies.as_slice() {
            return Ok(());
        }
        let mut sorted = modes.to_vec();
        sorted.sort_unstable();
        if let Some(pair) = sorted.windows(2).find(|pair| pair[0] == pair[1]) {
            return refuse(pair[0], PhysicalSupportDefect::Duplicate);
        }
        // Every row is in the ball and distinct, so a shortfall is a gap.
        if let Some(l) = self
            .frequencies
            .iter()
            .find(|l| sorted.binary_search(l).is_err())
        {
            return refuse(*l, PhysicalSupportDefect::Missing);
        }
        let (l, _) = modes
            .iter()
            .zip(&self.frequencies)
            .find(|(given, wanted)| given != wanted)
            .unwrap_or_else(|| unreachable!("equal sets in unequal lists differ in order"));
        refuse(*l, PhysicalSupportDefect::Order)
    }
}
