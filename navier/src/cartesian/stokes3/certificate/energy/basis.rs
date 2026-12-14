//! The low frequencies of an energy cutoff and their integer transverse bases.
//!
//! With `L_a = p_a/s_a`, `kappa_a = 2 pi l_a/L_a = (pi/D) n_a` for the integer
//! wave `n_a = c_a l_a`, `c_a = 2 D s_a/p_a`, and `D` the least common
//! denominator of the `2 s_a/p_a`: `(15 l1, 10 l2, 6 l3)` on the `(2, 3, 5)`
//! torus. `q <= L_e` is `|n|^2 pi^2 <= (D L_e)^2`; with
//! `F_hi = max { N : N pi_hi^2 <= (D L_e)^2 }` and `F_lo` the same for
//! `pi_lo`, a frequency is low for every pinned `pi` when `|n|^2 <= F_hi` and
//! high (`q > L_e`) for every pinned `pi` when `|n|^2 > F_lo`. A module point
//! between the two is refused.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::identity::ProblemId;
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::problem::TerminalProblem3;
use super::super::support::{SupportLattice, positive};
use super::super::verdict::admitted;
use super::checked;
use std::cmp::Ordering;

/// Largest admitted cutoff `L_e`, in 1/m.
pub const ENERGY_LEVEL_CAP: i128 = 24;
/// Largest enumerated box `prod_a (2 b_a + 1)`; long periods make it large
/// for any cutoff.
pub const ENERGY_BOX_WORK: u64 = 1 << 22;
/// Largest admitted number of low pairs: sectors of at most 1024 coordinates.
pub const ENERGY_PAIRS: usize = 512;

/// `kappa = (pi/D) n` with `n_a = c_a l_a`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in super::super) struct WaveScale {
    denominator: i64,
    factors: [i64; 3],
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

impl WaveScale {
    pub(in super::super) fn new(problem: &TerminalProblem3) -> Result<Self, CertificateRefusal> {
        // `2/L_a = 2 s_a/p_a`, reduced to `r_a/t_a`.
        let mut ratios = [(0_i128, 1_i128); 3];
        for (slot, length) in ratios.iter_mut().zip(problem.lengths()) {
            let numerator = checked(length.denominator().checked_mul(2))?;
            let common = gcd(numerator, length.numerator());
            *slot = (numerator / common, length.numerator() / common);
        }
        let mut denominator = 1_i128;
        for (_, t) in ratios {
            denominator = checked((denominator / gcd(denominator, t)).checked_mul(t))?;
        }
        let mut factors = [0_i64; 3];
        for (slot, (r, t)) in factors.iter_mut().zip(ratios) {
            let factor = checked(r.checked_mul(denominator / t))?;
            *slot = i64::try_from(factor).map_err(|_| CertificateRefusal::Capacity)?;
        }
        Ok(Self {
            denominator: i64::try_from(denominator).map_err(|_| CertificateRefusal::Capacity)?,
            factors,
        })
    }

    /// `1/D`.
    pub(in super::super) fn inverse_denominator(
        &self,
    ) -> Result<CertificateRational, CertificateRefusal> {
        CertificateRational::new(1, u128::from(self.denominator.unsigned_abs()))
    }

    /// `D`.
    pub(in super::super) fn denominator(&self) -> i64 {
        self.denominator
    }

    /// `c` of `n_a = c_a l_a`.
    pub(in super::super) fn factors(&self) -> [i64; 3] {
        self.factors
    }

    /// The integer wave `n(l)`.
    pub(in super::super) fn wave(&self, l: [i64; 3]) -> Result<[i64; 3], CertificateRefusal> {
        let mut n = [0; 3];
        for ((slot, c), component) in n.iter_mut().zip(self.factors).zip(l) {
            *slot = checked(c.checked_mul(component))?;
        }
        Ok(n)
    }
}

pub(in super::super) fn dot(a: [i64; 3], b: [i64; 3]) -> Result<i64, CertificateRefusal> {
    let mut sum = 0_i64;
    for (x, y) in a.into_iter().zip(b) {
        sum = checked(x.checked_mul(y).and_then(|t| sum.checked_add(t)))?;
    }
    Ok(sum)
}

fn cross(a: [i64; 3], b: [i64; 3]) -> Result<[i64; 3], CertificateRefusal> {
    let mut out = [0; 3];
    for (i, slot) in out.iter_mut().enumerate() {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let left = a[j].checked_mul(b[k]);
        let right = a[k].checked_mul(b[j]);
        *slot = checked(left.zip(right).and_then(|(l, r)| l.checked_sub(r)))?;
    }
    Ok(out)
}

/// The representative of `{t, -t}` with its first nonzero component
/// positive, and the sign `s` with `t = s rep`.
pub(in super::super) fn canonical(t: [i64; 3]) -> Result<([i64; 3], i64), CertificateRefusal> {
    if positive(&t) {
        return Ok((t, 1));
    }
    let mut negated = [0; 3];
    for (slot, component) in negated.iter_mut().zip(t) {
        *slot = checked(component.checked_neg())?;
    }
    Ok((negated, -1))
}

/// One frequency pair `{l, -l}`: the representative `l`, its wave `n` and
/// the integer transverse basis
///
/// ```text
/// b1 = n_j e_a - n_a e_j,   b2 = n x b1,
/// ```
///
/// `j` the first index of largest `|n_j|`, `a = j + 1 mod 3`. Both are
/// orthogonal to `n` and to each other and nonzero, since `b1_a = n_j != 0`
/// and `|b2|^2 = |n|^2 |b1|^2`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TransverseBasis {
    frequency: [i64; 3],
    wave: [i64; 3],
    vectors: [[i64; 3]; 2],
    gram: [i64; 2],
}

impl TransverseBasis {
    /// Requires `wave != 0`.
    pub(super) fn new(frequency: [i64; 3], wave: [i64; 3]) -> Result<Self, CertificateRefusal> {
        let mut j = 0;
        for i in 1..3 {
            if wave[i].unsigned_abs() > wave[j].unsigned_abs() {
                j = i;
            }
        }
        let a = (j + 1) % 3;
        let mut first = [0; 3];
        first[a] = wave[j];
        first[j] = checked(wave[a].checked_neg())?;
        let second = cross(wave, first)?;
        Ok(Self {
            frequency,
            wave,
            vectors: [first, second],
            gram: [dot(first, first)?, dot(second, second)?],
        })
    }

    /// The representative `l`.
    pub fn frequency(&self) -> [i64; 3] {
        self.frequency
    }
    /// The integer wave `n(l)`, `kappa = (pi/D) n`.
    pub fn wave(&self) -> [i64; 3] {
        self.wave
    }
    /// `[b1, b2]`.
    pub fn vectors(&self) -> [[i64; 3]; 2] {
        self.vectors
    }
    /// `[|b1|^2, |b2|^2]`, the diagonal Gram of the pair.
    pub fn gram(&self) -> [i64; 2] {
        self.gram
    }
    /// `|n|^2`.
    pub fn wave_norm(&self) -> Result<i64, CertificateRefusal> {
        dot(self.wave, self.wave)
    }
}

/// The low pairs of one problem at the cutoff `L_e`, decided for every
/// pinned `pi`. Ordered by `(|n|^2, l)`; pair `p` holds the sector
/// coordinates `2 p` (along `b1`) and `2 p + 1` (along `b2`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnergyCutoff {
    problem: ProblemId,
    level: CertificateRational,
    scale: WaveScale,
    low_bound: i64,
    high_bound: i64,
    pairs: Vec<TransverseBasis>,
}

/// `max { N >= 0 : N pi^2 <= x }`.
pub(in super::super) fn threshold(
    pi: &CertificateRational,
    x: &CertificateRational,
) -> Result<i64, CertificateRefusal> {
    let square = pi.square()?;
    let fits = |n: i64| -> Result<bool, CertificateRefusal> {
        Ok(CertificateRational::integer(n)
            .multiply(&square)?
            .compare(x)?
            != Ordering::Greater)
    };
    let mut high = 1_i64;
    while fits(high)? {
        high = checked(high.checked_mul(2))?;
    }
    let mut low = 0_i64;
    // `fits(low)` and `!fits(high)`.
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if fits(middle)? {
            low = middle;
        } else {
            high = middle;
        }
    }
    Ok(low)
}

pub(in super::super) fn isqrt(value: i64) -> i64 {
    let mut root = 0_i64;
    let mut bit = 1_i64 << 31;
    while bit != 0 {
        let candidate = root | bit;
        if candidate.checked_mul(candidate).is_some_and(|s| s <= value) {
            root = candidate;
        }
        bit >>= 1;
    }
    root
}

impl EnergyCutoff {
    /// Refusals in order: a level wider than the admitted operands
    /// (`OperandWidth`); a level outside `(0, ENERGY_LEVEL_CAP]`
    /// (`EnergyCutoff`); a box above [`ENERGY_BOX_WORK`] points (`Capacity`),
    /// before the scan; in scan order, a low pair beyond [`ENERGY_PAIRS`]
    /// (`Capacity`) or a module point whose side of the cutoff depends on
    /// `pi` in the pinned interval (`EnergyCutoffAmbiguous`). Only nonzero
    /// frequencies are enumerated.
    pub fn new(
        problem: &TerminalProblem3,
        level: &CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        admitted(level)?;
        let cap = CertificateRational::new(ENERGY_LEVEL_CAP, 1)?;
        if level.is_negative() || level.is_zero() || level.compare(&cap)? == Ordering::Greater {
            return Err(CertificateRefusal::EnergyCutoff);
        }
        let lattice = SupportLattice::new(problem, 1)?;
        let scale = WaveScale::new(problem)?;
        let reach = CertificateRational::integer(scale.denominator)
            .multiply(level)?
            .square()?;
        let low_bound = threshold(&pinned_pi_upper(), &reach)?;
        let high_bound = threshold(&pinned_pi_lower(), &reach)?;
        let radius = isqrt(high_bound);
        let bounds = scale.factors.map(|c| radius / c);
        let mut work = 1_u64;
        for bound in bounds {
            let side = checked(u64::try_from(bound).ok().and_then(|b| b.checked_mul(2)))? + 1;
            work = checked(work.checked_mul(side))?;
        }
        if work > ENERGY_BOX_WORK {
            return Err(CertificateRefusal::Capacity);
        }
        let mut pairs = Vec::new();
        for l0 in -bounds[0]..=bounds[0] {
            for l1 in -bounds[1]..=bounds[1] {
                for l2 in -bounds[2]..=bounds[2] {
                    let l = [l0, l1, l2];
                    if !positive(&l) || !lattice.contains(l)? {
                        continue;
                    }
                    let n = scale.wave(l)?;
                    let norm = dot(n, n)?;
                    if norm <= low_bound {
                        if pairs.len() == ENERGY_PAIRS {
                            return Err(CertificateRefusal::Capacity);
                        }
                        pairs.push((norm, TransverseBasis::new(l, n)?));
                    } else if norm <= high_bound {
                        return Err(CertificateRefusal::EnergyCutoffAmbiguous { norm });
                    }
                }
            }
        }
        pairs.sort_unstable_by_key(|(norm, basis)| (*norm, basis.frequency));
        Ok(Self {
            problem: problem.id().clone(),
            level: level.clone(),
            scale,
            low_bound,
            high_bound,
            pairs: pairs.into_iter().map(|(_, basis)| basis).collect(),
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `L_e`.
    pub fn level(&self) -> &CertificateRational {
        &self.level
    }
    /// `D` of `kappa = (pi/D) n`.
    pub fn wave_denominator(&self) -> i64 {
        self.scale.denominator
    }
    /// `F_hi`: a module point is low iff `|n|^2 <= F_hi`.
    pub fn low_bound(&self) -> i64 {
        self.low_bound
    }
    /// `F_lo >= F_hi`: every high module point has `|n|^2 > F_lo`, so
    /// `q > L_e`.
    pub fn high_bound(&self) -> i64 {
        self.high_bound
    }
    /// The low pairs, in coordinate order.
    pub fn pairs(&self) -> &[TransverseBasis] {
        &self.pairs
    }
    /// Signed low frequencies, `2` per pair.
    pub fn signed_count(&self) -> usize {
        2 * self.pairs.len()
    }
    /// Real low coordinates of one parity sector, `2` per pair.
    pub fn sector_dimension(&self) -> usize {
        2 * self.pairs.len()
    }
    /// Real low coordinates of the form, `4` per pair.
    pub fn real_dimension(&self) -> usize {
        4 * self.pairs.len()
    }
    pub(super) fn scale(&self) -> &WaveScale {
        &self.scale
    }
}
