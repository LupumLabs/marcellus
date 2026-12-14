//! The enclosed Schur matrices of both parity sectors and the witness check.
//!
//! On sector coordinates `(p, a)`, unit fields `2 b_a cos(kappa_p x)`
//! (cosine) or `-2 b_a sin(kappa_p x)` (sine), and a centre
//! `z = sum_r v_r sin(kappa_r x)`, the form divided by `2 |T^3|` is
//!
//! ```text
//! G_(pa,pa)  = |b_a|^2
//! V_(pa,pa)  = nu (pi/D)^2 |n_p|^2 |b_a|^2
//! S_(pa,p'a') = (pi/(4D)) sum_r N_r [(b_a . n_r)(v_r . b'_a') + (b'_a' . n_r)(v_r . b_a)]
//! ```
//!
//! with `N_r = sum` over the solutions `(s1, s2)` of `l_p + s1 l_r = s2 l_p'`
//! of `1` (cosine) or `s2` (sine), from
//! `integral cos a cos r cos b = (|T^3|/4) sum delta(a +- r +- b)` and its sine
//! analogue; `cos cos sin` integrates to zero. `N_r` is symmetric in `p`,
//! `p'`. Low `p'` give `H = V + S`; high `p'` give the cross block `F`. Then
//!
//! ```text
//! M = H - alpha G_P - (d - alpha)^-1 sum_k F_(., k) F_(., k)^T / G_kk.
//! ```
//!
//! `pi` enters as the pinned interval, so each entry encloses `M(pi)` for
//! every `pi` in it. Every operation is an outward [`Enclosure`].

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::identity::{CentreId, ProblemId};
use super::super::problem::TerminalProblem3;
use super::basis::{EnergyCutoff, TransverseBasis, canonical, dot};
use super::{CoercivityCertificate, EnergyCentre, ParitySector, checked, gates, pi};
use std::collections::HashMap;

/// Largest admitted number of high pairs coupled to the low block.
pub const ENERGY_HIGH_PAIRS: usize = 1 << 16;

/// Index of `(i, j)`, `j <= i`, in a row-major lower triangle.
pub(super) fn triangle(i: usize, j: usize) -> usize {
    i * (i + 1) / 2 + j
}

fn sector_index(sector: ParitySector) -> usize {
    match sector {
        ParitySector::Cosine => 0,
        ParitySector::Sine => 1,
    }
}

/// A supplier lower triangular `C` for one sector, row-major: `(i, j)`,
/// `j <= i`, at `i (i + 1)/2 + j`. Plain data; nothing about it is believed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchurWitness {
    dimension: usize,
    lower: Vec<Dyadic>,
}

impl SchurWitness {
    /// Unchecked; the shape is validated when it is used.
    pub fn new(dimension: usize, lower: Vec<Dyadic>) -> Self {
        Self { dimension, lower }
    }
    /// The claimed dimension.
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    /// The row-major lower triangle.
    pub fn lower(&self) -> &[Dyadic] {
        &self.lower
    }
}

/// The enclosed `M` of both sectors with the scalars it was assembled under.
/// Sealed: built only by [`EnergyMatrices::assemble`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnergyMatrices {
    problem: ProblemId,
    centre: CentreId,
    cutoff: CertificateRational,
    level: CertificateRational,
    h_star: CertificateRational,
    tail: CertificateRational,
    dimension: usize,
    high_pairs: usize,
    sectors: [Vec<Enclosure>; 2],
}

/// A centre row with its wave and enclosed amplitude.
struct Row {
    frequency: [i64; 3],
    wave: [i64; 3],
    velocity: [Enclosure; 3],
}

/// `v . b` for integer `b`.
fn velocity_dot(v: &[Enclosure; 3], b: [i64; 3]) -> Result<Enclosure, CertificateRefusal> {
    let mut sum = Enclosure::ZERO;
    for (x, c) in v.iter().zip(b) {
        sum = sum.sum(x.multiply(Enclosure::integer(i128::from(c))?)?)?;
    }
    Ok(sum)
}

enum Target {
    Low(usize),
    High(usize),
}

/// Strain sums `sum_r N_r [...]` without the factor `pi/(4D)`: the low
/// triangle and, per high column `2 k + a'`, the `(row, value)` entries in
/// increasing row order.
pub(super) struct Strain {
    pub(super) low: [Vec<Enclosure>; 2],
    pub(super) columns: [Vec<Vec<(usize, Enclosure)>>; 2],
    pub(super) high: Vec<TransverseBasis>,
}

fn add(slot: &mut Enclosure, value: Enclosure) -> Result<(), CertificateRefusal> {
    *slot = slot.sum(value)?;
    Ok(())
}

pub(super) fn strain(
    cutoff: &EnergyCutoff,
    centre: &EnergyCentre,
) -> Result<Strain, CertificateRefusal> {
    let scale = cutoff.scale();
    let pairs = cutoff.pairs();
    let dimension = cutoff.sector_dimension();
    let size = triangle(dimension, 0);
    let low_index: HashMap<[i64; 3], usize> = pairs
        .iter()
        .enumerate()
        .map(|(p, basis)| (basis.frequency(), p))
        .collect();
    let mut rows = Vec::with_capacity(centre.rows().len());
    for row in centre.rows() {
        let mut velocity = [Enclosure::ZERO; 3];
        for (slot, v) in velocity.iter_mut().zip(row.velocity) {
            *slot = Enclosure::from_rational(&CertificateRational::exact(v))?;
        }
        rows.push(Row {
            frequency: row.frequency,
            wave: scale.wave(row.frequency)?,
            velocity,
        });
    }
    let mut out = Strain {
        low: [vec![Enclosure::ZERO; size], vec![Enclosure::ZERO; size]],
        columns: [Vec::new(), Vec::new()],
        high: Vec::new(),
    };
    let mut high_index: HashMap<[i64; 3], usize> = HashMap::new();
    for (p, basis) in pairs.iter().enumerate() {
        let l = basis.frequency();
        for row in &rows {
            let own_n = [
                dot(basis.vectors()[0], row.wave)?,
                dot(basis.vectors()[1], row.wave)?,
            ];
            let own_v = [
                velocity_dot(&row.velocity, basis.vectors()[0])?,
                velocity_dot(&row.velocity, basis.vectors()[1])?,
            ];
            for s1 in [1_i64, -1] {
                let mut t = [0_i64; 3];
                for ((slot, a), b) in t.iter_mut().zip(l).zip(row.frequency) {
                    *slot = checked(b.checked_mul(s1).and_then(|b| a.checked_add(b)))?;
                }
                if t == [0; 3] {
                    continue;
                }
                let (rep, s2) = canonical(t)?;
                let target = match low_index.get(&rep) {
                    Some(&q) if q > p => continue,
                    Some(&q) => Target::Low(q),
                    None => match high_index.get(&rep) {
                        Some(&k) => Target::High(k),
                        None => {
                            let wave = scale.wave(rep)?;
                            let norm = dot(wave, wave)?;
                            // Every module point at most `F_lo` is low; refused, not trusted.
                            if norm <= cutoff.high_bound() {
                                return Err(CertificateRefusal::EnergyCutoffAmbiguous { norm });
                            }
                            let k = out.high.len();
                            if k == ENERGY_HIGH_PAIRS {
                                return Err(CertificateRefusal::Capacity);
                            }
                            out.high.push(TransverseBasis::new(rep, wave)?);
                            high_index.insert(rep, k);
                            for columns in &mut out.columns {
                                columns.push(Vec::new());
                                columns.push(Vec::new());
                            }
                            Target::High(k)
                        }
                    },
                };
                let other = match target {
                    Target::Low(q) => pairs[q],
                    Target::High(k) => out.high[k],
                };
                for b in 0..2 {
                    let other_vector = other.vectors()[b];
                    let other_n = Enclosure::integer(i128::from(dot(other_vector, row.wave)?))?;
                    let other_v = velocity_dot(&row.velocity, other_vector)?;
                    for a in 0..2 {
                        let value = Enclosure::integer(i128::from(own_n[a]))?
                            .multiply(other_v)?
                            .sum(other_n.multiply(own_v[a])?)?;
                        let i = 2 * p + a;
                        for (sector, weighted) in
                            [value, if s2 > 0 { value } else { value.negate() }]
                                .into_iter()
                                .enumerate()
                        {
                            match target {
                                Target::Low(q) => {
                                    let j = 2 * q + b;
                                    if j <= i {
                                        add(&mut out.low[sector][triangle(i, j)], weighted)?;
                                    }
                                }
                                Target::High(k) => {
                                    let column = &mut out.columns[sector][2 * k + b];
                                    match column.iter_mut().rev().take(2).find(|e| e.0 == i) {
                                        Some(entry) => add(&mut entry.1, weighted)?,
                                        None => column.push((i, weighted)),
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(out)
}

impl EnergyMatrices {
    /// Refusals in order: a cutoff or centre of another problem
    /// (`ProblemMismatch`); `alpha` or `H*` wider than the admitted operands
    /// (`OperandWidth`); `alpha <= 0` (`EnergyLevel`); the centre's `H_0`
    /// upper above `H*` (`EnergyCentreNorm`); `d <= alpha` (`EnergyTail`).
    /// A high frequency not beyond `F_lo` is `EnergyCutoffAmbiguous`
    /// (unreachable for module centres); more than [`ENERGY_HIGH_PAIRS`] high
    /// pairs, or overflow, is `Capacity`.
    pub fn assemble(
        problem: &TerminalProblem3,
        centre: &EnergyCentre,
        cutoff: &EnergyCutoff,
        level: &CertificateRational,
        h_star: &CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        if cutoff.problem() != problem.id() || centre.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        let viscosity = CertificateRational::exact(problem.viscosity());
        let tail = gates(centre, cutoff, &viscosity, level, h_star)?;
        let strain = strain(cutoff, centre)?;
        let pi = pi()?;
        let pi_squared = pi.multiply(pi)?;
        let inverse = cutoff.scale().inverse_denominator()?;
        let inverse_squared = inverse.square()?;
        let enclose = |x: &CertificateRational| Enclosure::from_rational(x);
        let viscous = pi_squared.multiply(enclose(&viscosity.multiply(&inverse_squared)?)?)?;
        let quarter = CertificateRational::new(1, 4)?;
        let shear = pi.multiply(enclose(&inverse.multiply(&quarter)?)?)?;
        let gap = tail
            .subtract(level)?
            .reciprocal()
            .ok_or(CertificateRefusal::EnergyTail)?;
        let sixteenth = quarter.square()?;
        let coupling = pi_squared.multiply(enclose(
            &inverse_squared.multiply(&sixteenth)?.multiply(&gap)?,
        )?)?;
        let alpha = enclose(level)?;
        let pairs = cutoff.pairs();
        let dimension = cutoff.sector_dimension();
        let mut sectors = [Vec::new(), Vec::new()];
        for (sector, matrix) in sectors.iter_mut().enumerate() {
            let mut schur = vec![Enclosure::ZERO; triangle(dimension, 0)];
            for (column, entries) in strain.columns[sector].iter().enumerate() {
                let gram = strain.high[column / 2].gram()[column % 2];
                let weight = enclose(&CertificateRational::new(
                    1,
                    u128::from(gram.unsigned_abs()),
                )?)?;
                for (e, &(i, fi)) in entries.iter().enumerate() {
                    let scaled = fi.multiply(weight)?;
                    for &(j, fj) in &entries[..=e] {
                        let (r, c) = if j <= i { (i, j) } else { (j, i) };
                        add(&mut schur[triangle(r, c)], scaled.multiply(fj)?)?;
                    }
                }
            }
            let low = &strain.low[sector];
            matrix.reserve_exact(low.len());
            for i in 0..dimension {
                for j in 0..=i {
                    let index = triangle(i, j);
                    let mut entry = shear
                        .multiply(low[index])?
                        .subtract(coupling.multiply(schur[index])?)?;
                    if i == j {
                        let basis = &pairs[i / 2];
                        let gram = i128::from(basis.gram()[i % 2]);
                        let weight = checked(i128::from(basis.wave_norm()?).checked_mul(gram))?;
                        entry = entry
                            .sum(viscous.multiply(Enclosure::integer(weight)?)?)?
                            .subtract(alpha.multiply(Enclosure::integer(gram)?)?)?;
                    }
                    matrix.push(entry);
                }
            }
        }
        Ok(Self {
            problem: problem.id().clone(),
            centre: centre.id().clone(),
            cutoff: cutoff.level().clone(),
            level: level.clone(),
            h_star: h_star.clone(),
            tail,
            dimension,
            high_pairs: strain.high.len(),
            sectors,
        })
    }

    /// Refusals in order: a witness whose claimed dimension or length is not
    /// the sector's, cosine first (`EnergyWitnessShape`); a residual row
    /// `R_ii < sum_(j != i) |R_ij|` for some pinned `pi`, cosine first, the
    /// first row (`EnergyWitnessResidual`).
    pub fn certify(
        &self,
        cosine: &SchurWitness,
        sine: &SchurWitness,
    ) -> Result<CoercivityCertificate, CertificateRefusal> {
        let witnesses = [(ParitySector::Cosine, cosine), (ParitySector::Sine, sine)];
        for (sector, witness) in witnesses {
            if witness.dimension != self.dimension
                || witness.lower.len() != triangle(self.dimension, 0)
            {
                return Err(CertificateRefusal::EnergyWitnessShape { sector });
            }
        }
        for (sector, witness) in witnesses {
            self.dominated(sector, witness)?;
        }
        Ok(CoercivityCertificate {
            problem: self.problem.clone(),
            centre: self.centre.clone(),
            cutoff: self.cutoff.clone(),
            level: self.level.clone(),
            h_star: self.h_star.clone(),
            tail: self.tail.clone(),
            sector_dimension: self.dimension,
            high_columns: self.high_columns(),
        })
    }

    /// `R = M - C C^T` is diagonally dominant, row by row.
    fn dominated(
        &self,
        sector: ParitySector,
        witness: &SchurWitness,
    ) -> Result<(), CertificateRefusal> {
        let matrix = &self.sectors[sector_index(sector)];
        let c = &witness.lower;
        let n = self.dimension;
        let mut residual = Vec::with_capacity(matrix.len());
        for i in 0..n {
            for j in 0..=i {
                let mut product = Enclosure::ZERO;
                for k in 0..=j {
                    let term = Enclosure::point(c[triangle(i, k)])
                        .multiply(Enclosure::point(c[triangle(j, k)]))?;
                    product = product.sum(term)?;
                }
                residual.push(matrix[triangle(i, j)].subtract(product)?);
            }
        }
        let up = |a: Dyadic, b: Dyadic| -> Result<Dyadic, CertificateRefusal> {
            Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
        };
        let mut off = vec![Dyadic::ZERO; n];
        for i in 0..n {
            for j in 0..i {
                let magnitude = residual[triangle(i, j)].magnitude_upper();
                off[i] = up(off[i], magnitude)?;
                off[j] = up(off[j], magnitude)?;
            }
        }
        for (row, bound) in off.into_iter().enumerate() {
            if residual[triangle(row, row)].lower() < bound {
                return Err(CertificateRefusal::EnergyWitnessResidual { sector, row });
            }
        }
        Ok(())
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn centre(&self) -> &CentreId {
        &self.centre
    }
    /// `L_e`.
    pub fn cutoff(&self) -> &CertificateRational {
        &self.cutoff
    }
    /// `alpha`.
    pub fn level(&self) -> &CertificateRational {
        &self.level
    }
    /// `H*`.
    pub fn h_star(&self) -> &CertificateRational {
        &self.h_star
    }
    /// `d = nu L_e^2 - H*/2`.
    pub fn tail(&self) -> &CertificateRational {
        &self.tail
    }
    /// Real coordinates of one sector.
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    /// High pairs `{l', -l'}` coupled to the low block.
    pub fn high_pairs(&self) -> usize {
        self.high_pairs
    }
    /// Real high coordinates coupled to the low block, both sectors: `4` per
    /// high pair.
    pub fn high_columns(&self) -> usize {
        4 * self.high_pairs
    }
    /// `[lower, upper]` of `M_ij` in `sector`, symmetric; `None` out of range.
    pub fn entry(&self, sector: ParitySector, i: usize, j: usize) -> Option<[Dyadic; 2]> {
        let (r, c) = if j <= i { (i, j) } else { (j, i) };
        if r >= self.dimension {
            return None;
        }
        let entry = self.sectors[sector_index(sector)][triangle(r, c)];
        Some([entry.lower(), entry.upper()])
    }
}
