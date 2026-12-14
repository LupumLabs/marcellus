//! Exact energy coercivity of the Navier-Stokes form at a frozen centre.
//!
//! For a finite real solenoidal centre `z` on the lattice `Lambda` of a
//! [`TerminalProblem3`], the energy form of a perturbation `w` is
//!
//! ```text
//! Q_z(w) = nu ||grad w||_2^2 + integral w^T S w,   S = Sym grad z.
//! ```
//!
//! The Leray projector drops because `w` is solenoidal; self-advection and
//! advection by `z` integrate to zero. [`check_energy_coercivity`] certifies
//! `Q_z(w) >= alpha ||w||_2^2` for every real solenoidal mean-zero
//! (`w_0 = 0`) module-supported `w` in `H^1`, the whole infinite space, from
//! finite exact checks. The mean is excluded: a constant `w` has
//! `Q_z(w) = 0`, since the strain of a periodic `z` integrates to zero.
//!
//! 1. Split at the cutoff `L_e` ([`EnergyCutoff`]): low `P` are the nonzero
//!    module frequencies with `q <= L_e`, high `Q` the rest, all with
//!    `q > L_e`.
//! 2. High block: `nu ||grad w_Q||^2 >= nu L_e^2 ||w_Q||^2`, and
//!    `|integral w_Q^T S w_Q| <= (H_0(z)/2) ||w_Q||^2` by the pointwise lemma
//!    `|a^T Sym(kappa (x) zhat) a| <= q |zhat|/2` for unit `a` and transverse
//!    `zhat`, summed over the signed modes, `H_0(z) = sum_l q_l |z_l|`. With
//!    a checked `H_0(z) <= H*`, the high block is at least `d ||w_Q||^2`,
//!    `d = nu L_e^2 - H*/2`.
//! 3. Cross term: `2 integral w_P^T S w_Q` couples low `l` only to
//!    `l' = l +- m`, `m` in the support of `z`: a finite matrix `F`.
//! 4. Low block: `H`, the viscous Gram plus the strain among low frequencies.
//! 5. Schur: with the Gram matrices `G_P`, `G_Q` of the coordinates,
//!    minimising over `w_Q` gives `Q_z(w) - alpha ||w||^2 >= w_P^T M w_P` with
//!    `M = H - alpha G_P - (d - alpha)^-1 F G_Q^-1 F^T`, valid when
//!    `d > alpha`.
//! 6. Witness: for any real lower triangular `C`, `C C^T` is positive
//!    semidefinite; if `R = M - C C^T` is symmetric with
//!    `R_ii >= sum_(j != i) |R_ij|`, it is positive semidefinite by
//!    Gershgorin, hence so is `M`. The witness is untrusted; the checker only
//!    computes.
//!
//! Coordinates. Each pair `{l, -l}` has its representative `l` (first
//! nonzero component positive), the integer wave `n` with
//! `kappa = (pi/D) n`, and the integer transverse basis `b1`, `b2` of
//! [`TransverseBasis`]. A field `w_l = (x1 + i y1) b1 + (x2 + i y2) b2`
//! contributes `2 (x1 b1 + x2 b2) cos(kappa x) - 2 (y1 b1 + y2 b2) sin(kappa x)`.
//! `b1 . b2 = 0`, so the Gram of every pair is `diag(|b1|^2, |b2|^2)` and
//! `G_P`, `G_Q` are diagonal integers. Every term of `Q_z` and of `||w||^2`
//! carries the volume and the conjugate pair, the common factor `2 |T^3|`,
//! which is omitted throughout.
//!
//! Frame and parity. The centre is given by sine rows
//! `v sin(2 pi (l . xi + phase))`, `xi = x/L`; [`EnergyCentre::new`] requires
//! `phase = m . phi mod 1`, `m = K^-1 l`, with the problem's phases `phi`. In
//! the translated frame of [`ReferenceCurve`](super::ReferenceCurve) every
//! row is then `v sin(kappa x)`: `z` is odd and `S` even. Translation is an
//! isometry of the module space commuting with the form, so the certificate
//! is frame free. Products `cos cos sin` integrate to zero, so the form
//! splits exactly into a cosine sector (the `x`) and a sine sector (the `y`),
//! each with its own high part and its own Schur matrix. Both are certified.
//!
//! Evidence. The checks are exact finite arithmetic. A certificate carries no
//! Lean theorem, so a [`CoercivityCertificate`] is
//! [`SupplierEvidence::Conditional`]; [`lean_coercivity_region`] writes the
//! record that `proofs/Navier/Stokes3Analytic/SchurReplay.lean` replays in the
//! kernel (the datum `U` in `DatumEnergy.lean`). Parseval is not authored.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::dyadic::{Dyadic, Enclosure};
use super::identity::{CentreId, ProblemId};
use super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::problem::TerminalProblem3;
use super::support::SupportLattice;
use super::verdict::{SupplierEvidence, admitted};
use crate::cartesian::{ExactRational3, RationalTurn3};

mod basis;
mod decay;
mod lean;
mod schur;

pub use basis::{ENERGY_BOX_WORK, ENERGY_LEVEL_CAP, ENERGY_PAIRS, EnergyCutoff, TransverseBasis};
pub(super) use basis::{WaveScale, canonical, dot, isqrt, threshold};

pub use decay::{
    AnchorControl, AnchorNorm, CertifiedAnchor, DECAY_ANCHORS, DecayAnchor, ReferenceDecay,
    ReferenceDecayCertificate,
};
pub use lean::{LEAN_ROOT_BITS, lean_coercivity_region};
pub use schur::{ENERGY_HIGH_PAIRS, EnergyMatrices, SchurWitness};

/// Largest admitted number of centre rows.
pub const ENERGY_CENTRE_ROWS: usize = 4096;

/// One of the two exactly decoupled parity sectors of the form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParitySector {
    /// The real parts `x`: fields `2 x b cos(kappa x)`.
    Cosine,
    /// The imaginary parts `y`: fields `-2 y b sin(kappa x)`.
    Sine,
}

impl ParitySector {
    /// Both sectors, in check order.
    pub const ALL: [Self; 2] = [Self::Cosine, Self::Sine];
}

/// Why a centre row is refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnergyCentreDefect {
    /// The frequency is zero: the centre must be mean free.
    Mean,
    /// The frequency is not in `Lambda`.
    Module,
    /// The row repeats a frequency or its negative.
    Duplicate,
    /// `n(l) . v != 0`: the row is not solenoidal.
    Divergence,
    /// `phase != m . phi mod 1`: the row is not a sine in the translated frame.
    Phase,
}

/// One supplier sine row `v sin(2 pi (l . xi + phase))`, `xi = x/L`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CentreRow {
    /// The integer frequency `l`.
    pub frequency: [i64; 3],
    /// The amplitude `v`, in m/s.
    pub velocity: [ExactRational3; 3],
    /// The phase, in turns.
    pub phase: RationalTurn3,
}

/// A checked centre: module supported, mean free, solenoidal and sine only
/// in the translated frame, with its canonical [`CentreId`] and an outward
/// upper of `H_0(z)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnergyCentre {
    problem: ProblemId,
    rows: Vec<CentreRow>,
    h0_upper: CertificateRational,
    id: CentreId,
}

/// `Ok` unless overflow.
pub(super) fn checked<T>(value: Option<T>) -> Result<T, CertificateRefusal> {
    value.ok_or(CertificateRefusal::Capacity)
}

/// The pinned `[pi_lo, pi_hi]` as one enclosure.
pub(super) fn pi() -> Result<Enclosure, CertificateRefusal> {
    Ok(Enclosure::from_rational(&pinned_pi_lower())?
        .hull(Enclosure::from_rational(&pinned_pi_upper())?))
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

impl EnergyCentre {
    /// The datum `U` of the problem: its three sine modes as rows.
    pub fn datum(problem: &TerminalProblem3) -> Result<Self, CertificateRefusal> {
        let rows = problem
            .modes()
            .iter()
            .map(|mode| {
                let sine = mode.sine();
                CentreRow {
                    frequency: sine.frequency().map(i64::from),
                    velocity: sine.velocity(),
                    phase: sine.phase(),
                }
            })
            .collect();
        Self::new(problem, rows)
    }

    /// Rows `v sin(kappa_l x)` of the translated frame, as a reference
    /// stores them: each phase is `m . phi mod 1`, then [`Self::new`] admits
    /// the rows and its refusals apply. A frequency whose phase does not fit
    /// a [`RationalTurn3`] is `Capacity`.
    pub fn translated(
        problem: &TerminalProblem3,
        rows: impl IntoIterator<Item = ([i64; 3], [ExactRational3; 3])>,
    ) -> Result<Self, CertificateRefusal> {
        let lattice = SupportLattice::new(problem, 1)?;
        let phases = problem.modes().map(|mode| mode.sine().phase());
        let mut translated = Vec::new();
        for (frequency, velocity) in rows {
            if translated.len() == ENERGY_CENTRE_ROWS {
                return Err(CertificateRefusal::Capacity);
            }
            let (numerator, q) = frame_turn(&lattice, frequency, &phases)?;
            // The common denominator can exceed u32 even when this phase fits.
            let numerator = numerator.rem_euclid(q);
            let common = gcd(numerator, q);
            let phase = u32::try_from(numerator / common)
                .ok()
                .zip(u32::try_from(q / common).ok())
                .and_then(|(n, d)| RationalTurn3::new(n, d).ok())
                .ok_or(CertificateRefusal::Capacity)?;
            translated.push(CentreRow {
                frequency,
                velocity,
                phase,
            });
        }
        Self::new(problem, translated)
    }

    /// Refusals in order: more than [`ENERGY_CENTRE_ROWS`] rows
    /// (`Capacity`); per row, first failing row first, a zero frequency, a
    /// frequency off `Lambda`, `n(l) . v != 0` and `phase != m . phi mod 1`;
    /// then a repeated pair, the later row (`EnergyCentre`). Overflow is
    /// `Capacity`.
    pub fn new(
        problem: &TerminalProblem3,
        rows: Vec<CentreRow>,
    ) -> Result<Self, CertificateRefusal> {
        if rows.len() > ENERGY_CENTRE_ROWS {
            return Err(CertificateRefusal::Capacity);
        }
        let lattice = SupportLattice::new(problem, 1)?;
        let scale = basis::WaveScale::new(problem)?;
        let phases = problem.modes().map(|mode| mode.sine().phase());
        let mut seen: Vec<([i64; 3], usize)> = Vec::with_capacity(rows.len());
        for (row, entry) in rows.iter().enumerate() {
            let refuse = |defect| Err(CertificateRefusal::EnergyCentre { row, defect });
            let l = entry.frequency;
            if l == [0; 3] {
                return refuse(EnergyCentreDefect::Mean);
            }
            if !lattice.contains(l)? {
                return refuse(EnergyCentreDefect::Module);
            }
            seen.push((basis::canonical(l)?.0, row));
            let n = scale.wave(l)?;
            let mut divergence = CertificateRational::zero();
            for (component, v) in n.iter().zip(entry.velocity) {
                let term = CertificateRational::integer(*component)
                    .multiply(&CertificateRational::exact(v))?;
                divergence = divergence.add(&term)?;
            }
            if !divergence.is_zero() {
                return refuse(EnergyCentreDefect::Divergence);
            }
            if !sine_frame(&lattice, l, &phases, entry.phase)? {
                return refuse(EnergyCentreDefect::Phase);
            }
        }
        seen.sort_unstable();
        if let Some(pair) = seen.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            let row = pair[0].1.max(pair[1].1);
            return Err(CertificateRefusal::EnergyCentre {
                row,
                defect: EnergyCentreDefect::Duplicate,
            });
        }
        let h0_upper = h0_upper(&scale, &rows)?.to_rational()?;
        let exact: Vec<_> = rows
            .iter()
            .map(|row| {
                (
                    row.frequency,
                    row.velocity.map(CertificateRational::exact),
                    CertificateRational::turn(row.phase),
                )
            })
            .collect();
        let id = CentreId::new(
            problem.id(),
            exact
                .iter()
                .map(|(l, v, phase)| (*l, [&v[0], &v[1], &v[2]], phase)),
        )?;
        Ok(Self {
            problem: problem.id().clone(),
            rows,
            h0_upper,
            id,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn rows(&self) -> &[CentreRow] {
        &self.rows
    }
    /// An exact dyadic upper of `H_0(z) = sum_rows q_l |v|`, outward in `pi`
    /// and in both square roots.
    pub fn h0_upper(&self) -> &CertificateRational {
        &self.h0_upper
    }
    pub fn id(&self) -> &CentreId {
        &self.id
    }
}

/// `m . phi = M/Q` for `m = adj(K) l / det K`, with `Q` the lcm of the
/// phase denominators. `l` is in `Lambda`, so the division is exact.
fn frame_turn(
    lattice: &SupportLattice,
    l: [i64; 3],
    phases: &[RationalTurn3; 3],
) -> Result<(i128, i128), CertificateRefusal> {
    let det = lattice.determinant();
    let mut m = [0_i128; 3];
    for (slot, row) in m.iter_mut().zip(lattice.adjugate()) {
        let mut sum = 0_i128;
        for (entry, component) in row.iter().zip(l) {
            sum = checked(
                entry
                    .checked_mul(i128::from(component))
                    .and_then(|t| sum.checked_add(t)),
            )?;
        }
        *slot = sum / det;
    }
    let mut q = 1_i128;
    for turn in phases {
        let d = i128::from(turn.denominator());
        q = checked((q / gcd(q, d)).checked_mul(d))?;
    }
    let mut numerator = 0_i128;
    for (mj, turn) in m.iter().zip(phases) {
        let weight = q / i128::from(turn.denominator());
        let term = mj
            .checked_mul(i128::from(turn.numerator()))
            .and_then(|t| t.checked_mul(weight));
        numerator = checked(term.and_then(|t| numerator.checked_add(t)))?;
    }
    Ok((numerator, q))
}

/// Whether `phase = m . phi mod 1`.
fn sine_frame(
    lattice: &SupportLattice,
    l: [i64; 3],
    phases: &[RationalTurn3; 3],
    phase: RationalTurn3,
) -> Result<bool, CertificateRefusal> {
    let (numerator, q) = frame_turn(lattice, l, phases)?;
    // `a/b - M/Q` is an integer iff `b Q | a Q - M b`.
    let (a, b) = (
        i128::from(phase.numerator()),
        i128::from(phase.denominator()),
    );
    let difference = checked(
        a.checked_mul(q)
            .zip(numerator.checked_mul(b))
            .and_then(|(x, y)| x.checked_sub(y)),
    )?;
    Ok(difference % checked(b.checked_mul(q))? == 0)
}

/// `sum_rows (pi_hi/D) sqrt(|n|^2) sqrt(|v|^2)`, every step rounded up.
fn h0_upper(scale: &basis::WaveScale, rows: &[CentreRow]) -> Result<Dyadic, CertificateRefusal> {
    let pi_over_d = pi()?.multiply(Enclosure::from_rational(&scale.inverse_denominator()?)?)?;
    let mut sum = Enclosure::ZERO;
    for row in rows {
        let n = scale.wave(row.frequency)?;
        let mut wave = 0_i128;
        for c in n {
            wave = checked(
                i128::from(c)
                    .checked_mul(i128::from(c))
                    .and_then(|s| wave.checked_add(s)),
            )?;
        }
        let mut speed = Enclosure::ZERO;
        for v in row.velocity {
            let v = Enclosure::from_rational(&CertificateRational::exact(v))?;
            speed = speed.sum(v.multiply(v)?)?;
        }
        let root = |x: Enclosure| -> Result<Enclosure, CertificateRefusal> {
            Ok(Enclosure::point(x.upper().sqrt_upper()?))
        };
        let term = pi_over_d
            .multiply(root(Enclosure::integer(wave)?)?)?
            .multiply(root(speed)?)?;
        sum = sum.sum(term)?;
    }
    Ok(sum.upper())
}

/// A checked `Q_z(w) >= alpha ||w||_2^2` on the mean-zero module space, bound
/// to its problem, centre, cutoff, `H*` and tail. Sealed: built only by [`check_energy_coercivity`] or
/// [`EnergyMatrices::certify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoercivityCertificate {
    problem: ProblemId,
    centre: CentreId,
    cutoff: CertificateRational,
    level: CertificateRational,
    h_star: CertificateRational,
    tail: CertificateRational,
    sector_dimension: usize,
    high_columns: usize,
}

impl CoercivityCertificate {
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn centre(&self) -> &CentreId {
        &self.centre
    }
    /// The cutoff `L_e`.
    pub fn cutoff(&self) -> &CertificateRational {
        &self.cutoff
    }
    /// The certified level `alpha`: `Q_z(w) >= alpha ||w||_2^2`.
    pub fn level(&self) -> &CertificateRational {
        &self.level
    }
    /// The supplied `H* >= H_0(z)`.
    pub fn h_star(&self) -> &CertificateRational {
        &self.h_star
    }
    /// The tail bound `d = nu L_e^2 - H*/2 > alpha`.
    pub fn tail(&self) -> &CertificateRational {
        &self.tail
    }
    /// Real coordinates of one parity sector: twice the low pairs.
    pub fn sector_dimension(&self) -> usize {
        self.sector_dimension
    }
    /// Real high coordinates coupled to the low block, both sectors.
    pub fn high_columns(&self) -> usize {
        self.high_columns
    }
    /// Always `Conditional`: the certificate carries no Lean theorem.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// [`EnergyMatrices::assemble`], then [`EnergyMatrices::certify`]. Refusals
/// in that order.
pub fn check_energy_coercivity(
    problem: &TerminalProblem3,
    centre: &EnergyCentre,
    cutoff: &EnergyCutoff,
    level: &CertificateRational,
    h_star: &CertificateRational,
    cosine: &SchurWitness,
    sine: &SchurWitness,
) -> Result<CoercivityCertificate, CertificateRefusal> {
    EnergyMatrices::assemble(problem, centre, cutoff, level, h_star)?.certify(cosine, sine)
}

/// Scalar gates shared by assembly: admitted widths, `alpha > 0`,
/// `H_0 <= H*` and `d > alpha`. Returns `d`.
fn gates(
    centre: &EnergyCentre,
    cutoff: &EnergyCutoff,
    viscosity: &CertificateRational,
    level: &CertificateRational,
    h_star: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    admitted(level)?;
    admitted(h_star)?;
    if level.is_negative() || level.is_zero() {
        return Err(CertificateRefusal::EnergyLevel);
    }
    if centre.h0_upper().compare(h_star)? == std::cmp::Ordering::Greater {
        return Err(CertificateRefusal::EnergyCentreNorm);
    }
    let tail = viscosity
        .multiply(&cutoff.level().square()?)?
        .subtract(&h_star.half()?)?;
    if tail.compare(level)? != std::cmp::Ordering::Greater {
        return Err(CertificateRefusal::EnergyTail);
    }
    Ok(tail)
}

#[cfg(test)]
mod tests;
