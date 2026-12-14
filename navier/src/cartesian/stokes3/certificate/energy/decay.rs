//! Energy coercivity along a Bernstein reference, from anchored Schur
//! certificates and an `H_0` transfer.
//!
//! Theorem M′ needs `Q_(v(t))(w) >= a ||w||_2^2` for every real solenoidal
//! mean-zero module `w` and every `t` in `[0, b]`. The form is affine in the
//! centre, and by the pointwise lemma of [`check_energy_coercivity`],
//!
//! ```text
//! |Q_(v(t))(w) - Q_(v(t_k))(w)| = |integral w^T Sym grad (v(t) - v(t_k)) w|
//!                              <= (H_0(v(t) - v(t_k))/2) ||w||_2^2.
//! ```
//!
//! An anchor is a cell boundary `t_k = j h`, where `v(t_k)` is exactly the
//! shared end control `6 j`: a finite sine-only module centre, certified at
//! a level `a_k` by a Schur witness. On a cell, `v_l(t) - v_l(t_k)` is the
//! Bernstein combination of `c_(l, i) - c_(l, 6 j)`, so by convexity
//!
//! ```text
//! sup_t H_0(v(t) - v(t_k)) <= Delta = 2 max_i sum_l q_l |c_(l, i) - c_(l, 6 j)|_2,
//! ```
//!
//! outward over the seven controls of every covered cell. The cells an
//! anchor covers then hold `Q_(v(t)) >= (a_k - Delta/2) ||w||_2^2`, and the
//! check is `a_k - Delta/2 >= a`. The anchors and their witnesses are
//! untrusted; every centre, `H*`, `Delta` and Schur matrix is computed.
//!
//! Frame. Row `l` of a reference stands for `2 b_l sin(kappa_l x)` in the
//! translated frame, so the anchor centre has the rows `(l, 2 c_l)`, built by
//! [`EnergyCentre::translated`] with phases `m . phi`: the frame of
//! [`EnergyCentre`] and of the reference agree.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::bernstein::{BERNSTEIN_DEGREE, BernsteinReference};
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::identity::{PhysicalSupportId, ProblemId};
use super::super::problem::TerminalProblem3;
use super::super::verdict::{SupplierEvidence, admitted};
use super::basis::{WaveScale, dot};
use super::{
    CoercivityCertificate, EnergyCentre, EnergyCutoff, EnergyMatrices, SchurWitness, checked,
    lean_coercivity_region, pi,
};
use crate::cartesian::ExactRational3;
use std::cmp::Ordering;
use std::ops::Range;

/// Largest admitted number of anchors: each is one Schur assembly.
pub const DECAY_ANCHORS: usize = 128;

/// Bits of the dyadic ceiling of [`AnchorNorm::Centre`].
const CENTRE_NORM_BITS: u32 = 32;

/// How each anchor's `H*_k >= H_0(v(t_k))` is chosen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnchorNorm {
    /// The anchor centre's own outward `H_0` upper, rounded up to `2^-32`.
    Centre,
    /// One `H*` for every anchor, checked against each centre's upper at
    /// assembly (`EnergyCentreNorm`).
    Fixed(Box<CertificateRational>),
}

/// The control of the record that is the anchor centre `v(j h)`: control
/// `control` of cell `cell`, the global control `6 cell + control = 6 j`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AnchorControl {
    pub cell: usize,
    /// `0`, or [`BERNSTEIN_DEGREE`] at `j = C`.
    pub control: usize,
}

/// One supplier anchor; nothing about it is believed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecayAnchor {
    /// The boundary `j` of `t_k = j h`, in `0..=C`.
    pub boundary: usize,
    /// The level `a_k` the witnesses certify at `v(t_k)`.
    pub level: CertificateRational,
    /// The cells covered, `first..end`.
    pub cells: Range<usize>,
    pub cosine: SchurWitness,
    pub sine: SchurWitness,
}

/// A reference, a cutoff, a rate `a` and an [`AnchorNorm`]: computes anchor
/// centres, `H*_k` and transfer bounds, and checks supplied anchors.
#[derive(Debug, Clone)]
pub struct ReferenceDecay<'a> {
    problem: &'a TerminalProblem3,
    reference: &'a BernsteinReference,
    cutoff: EnergyCutoff,
    rate: CertificateRational,
    norm: AnchorNorm,
    /// Per row, an upper of `q_l`.
    weights: Vec<Dyadic>,
    /// An upper of `2 (2^e/d)`: the pair factor and the control scale.
    unit: Dyadic,
}

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

/// An upper of `|m - a|_2` for integer vectors, in mantissa units.
fn gap_upper(m: &[i64; 3], a: &[i64; 3]) -> Result<Dyadic, CertificateRefusal> {
    let mut square = Enclosure::ZERO;
    for (x, y) in m.iter().zip(a) {
        let d = Enclosure::integer(i128::from(*x) - i128::from(*y))?;
        square = square.sum(d.multiply(d)?)?;
    }
    square.upper().sqrt_upper()
}

/// `max_i sum_l w_l |m_(l, i) - a_l|_2` over the control chunks of
/// `controls`, every step rounded up, in mantissa units.
pub(super) fn spread(
    weights: &[Dyadic],
    anchor: &[[i64; 3]],
    controls: &[[i64; 3]],
) -> Result<Dyadic, CertificateRefusal> {
    let mut largest = Dyadic::ZERO;
    for chunk in controls.chunks_exact(weights.len().max(1)) {
        let mut sum = Dyadic::ZERO;
        for ((w, m), a) in weights.iter().zip(chunk).zip(anchor) {
            if m != a {
                sum = plus(sum, up(*w, gap_upper(m, a)?)?)?;
            }
        }
        largest = largest.max(sum);
    }
    Ok(largest)
}

impl<'a> ReferenceDecay<'a> {
    /// Refusals in order: a reference or cutoff of another problem
    /// (`ProblemMismatch`); `a` or a fixed `H*` wider than the admitted
    /// operands (`OperandWidth`); `a <= 0` (`DecayRate`). Overflow is
    /// `Capacity`.
    pub fn new(
        problem: &'a TerminalProblem3,
        reference: &'a BernsteinReference,
        cutoff: EnergyCutoff,
        rate: CertificateRational,
        norm: AnchorNorm,
    ) -> Result<Self, CertificateRefusal> {
        if reference.problem() != problem.id() || cutoff.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        admitted(&rate)?;
        if let AnchorNorm::Fixed(h_star) = &norm {
            admitted(h_star)?;
        }
        if rate.is_negative() || rate.is_zero() {
            return Err(CertificateRefusal::DecayRate);
        }
        let scale = WaveScale::new(problem)?;
        let pi_over_d = pi()?
            .multiply(Enclosure::from_rational(&scale.inverse_denominator()?)?)?
            .upper();
        let weights = reference
            .support()
            .waves()
            .iter()
            .map(|n| {
                let norm = Enclosure::integer(i128::from(dot(*n, *n)?))?;
                up(pi_over_d, norm.upper().sqrt_upper()?)
            })
            .collect::<Result<_, CertificateRefusal>>()?;
        let control = reference.scale();
        let unit = Enclosure::point(Dyadic::from_parts(1, control.exponent())?)
            .multiply(Enclosure::from_rational(&CertificateRational::new(
                1,
                u128::from(control.denominator().get()),
            )?)?)?
            .shifted(1)?
            .upper();
        Ok(Self {
            problem,
            reference,
            cutoff,
            rate,
            norm,
            weights,
            unit,
        })
    }

    pub fn reference(&self) -> &BernsteinReference {
        self.reference
    }
    pub fn cutoff(&self) -> &EnergyCutoff {
        &self.cutoff
    }
    /// The rate `a`.
    pub fn rate(&self) -> &CertificateRational {
        &self.rate
    }
    pub fn norm(&self) -> &AnchorNorm {
        &self.norm
    }

    fn rows(&self) -> usize {
        self.reference.support().frequencies().len()
    }

    /// Where the global control `6 j` is read: control `0` of cell `j` for
    /// `j < C`, control `6` of cell `C - 1` for `j = C`. `DecayShape` past `C`.
    pub fn anchor_control(&self, boundary: usize) -> Result<AnchorControl, CertificateRefusal> {
        let cells = self.reference.cells();
        if boundary < cells {
            Ok(AnchorControl {
                cell: boundary,
                control: 0,
            })
        } else if boundary == cells {
            Ok(AnchorControl {
                cell: cells - 1,
                control: BERNSTEIN_DEGREE,
            })
        } else {
            Err(CertificateRefusal::DecayShape)
        }
    }

    /// The packed control `6 j`, `v(j h)` exactly; `DecayShape` past `C`.
    fn boundary_controls(&self, boundary: usize) -> Result<&[[i64; 3]], CertificateRefusal> {
        let AnchorControl { cell, control } = self.anchor_control(boundary)?;
        let controls = self
            .reference
            .cell_controls(cell)
            .ok_or(CertificateRefusal::DecayShape)?;
        let offset = control * self.rows();
        Ok(&controls[offset..offset + self.rows()])
    }

    /// The centre `v(j h)`: rows `(l, 2 c_l)` of the nonzero controls in the
    /// translated frame. Refuses `j > C` (`DecayShape`); overflow is
    /// `Capacity`.
    pub fn centre(&self, boundary: usize) -> Result<EnergyCentre, CertificateRefusal> {
        let controls = self.boundary_controls(boundary)?;
        let scale = self.reference.scale();
        let exponent = scale.exponent();
        let shift = |e: i32| -> Result<i128, CertificateRefusal> {
            checked(1_i128.checked_shl(e.unsigned_abs()).filter(|p| *p > 0))
        };
        let (lift, denominator) = if exponent >= 0 {
            (shift(exponent)?, i128::from(scale.denominator().get()))
        } else {
            let d = i128::from(scale.denominator().get());
            (1, checked(d.checked_mul(shift(exponent)?))?)
        };
        let mut rows = Vec::new();
        for (l, m) in self.reference.support().frequencies().iter().zip(controls) {
            if *m == [0; 3] {
                continue;
            }
            let mut velocity = [ExactRational3::ZERO; 3];
            for (slot, x) in velocity.iter_mut().zip(m) {
                let numerator = checked(
                    i128::from(*x)
                        .checked_mul(2)
                        .and_then(|y| y.checked_mul(lift)),
                )?;
                *slot = ExactRational3::new(numerator, denominator)
                    .map_err(|_| CertificateRefusal::Capacity)?;
            }
            rows.push((*l, velocity));
        }
        EnergyCentre::translated(self.problem, rows)
    }

    /// `H*_k` of `centre` under the [`AnchorNorm`].
    pub fn h_star(&self, centre: &EnergyCentre) -> Result<CertificateRational, CertificateRefusal> {
        match &self.norm {
            AnchorNorm::Centre => centre.h0_upper().dyadic_ceiling(CENTRE_NORM_BITS),
            AnchorNorm::Fixed(h_star) => Ok((**h_star).clone()),
        }
    }

    /// The Schur matrices of the anchor centre at boundary `j` and `level`,
    /// with its `H*`: what a witness supplier factors. Refusals of
    /// [`Self::centre`], then of [`EnergyMatrices::assemble`].
    pub fn matrices(
        &self,
        boundary: usize,
        level: &CertificateRational,
    ) -> Result<EnergyMatrices, CertificateRefusal> {
        let centre = self.centre(boundary)?;
        let h_star = self.h_star(&centre)?;
        EnergyMatrices::assemble(self.problem, &centre, &self.cutoff, level, &h_star)
    }

    /// `Delta >= sup H_0(v(t) - v(j h))` over `t` in `cells`, outward.
    /// Refuses `j > C`, an empty range or one past `C` (`DecayShape`).
    pub fn transfer(
        &self,
        boundary: usize,
        cells: Range<usize>,
    ) -> Result<CertificateRational, CertificateRefusal> {
        let anchor = self.boundary_controls(boundary)?;
        if cells.is_empty() || cells.end > self.reference.cells() {
            return Err(CertificateRefusal::DecayShape);
        }
        let mut largest = Dyadic::ZERO;
        for cell in cells {
            let controls = self
                .reference
                .cell_controls(cell)
                .ok_or(CertificateRefusal::DecayShape)?;
            largest = largest.max(spread(&self.weights, anchor, controls)?);
        }
        up(self.unit, largest)?.to_rational()
    }

    /// The Lean record region of `anchor` under the prefix `anchor<j>`: the
    /// grammar of [`lean_coercivity_region`] at the anchor centre, its
    /// level, its `H*` and the decay's cutoff. Refusals of [`Self::centre`],
    /// then of [`lean_coercivity_region`], which rechecks the witnesses.
    pub fn lean_anchor_region(&self, anchor: &DecayAnchor) -> Result<String, CertificateRefusal> {
        let centre = self.centre(anchor.boundary)?;
        let h_star = self.h_star(&centre)?;
        lean_coercivity_region(
            &format!("anchor{}", anchor.boundary),
            self.problem,
            &centre,
            &self.cutoff,
            &anchor.level,
            &h_star,
            [&anchor.cosine, &anchor.sine],
        )
    }

    /// Checks `anchors` and seals the certificate. Refusals in order: no
    /// anchors (`DecayShape`); more than [`DECAY_ANCHORS`] anchors
    /// (`Capacity`); an anchor with `j > C`, an empty cell range or one past
    /// `C` (`DecayShape`);
    /// the first cell not covered exactly once by the anchors in order
    /// (`DecayCoverage`); per anchor in order, a level wider than the
    /// admitted operands (`OperandWidth`), `a_k < a` (`DecayLevel`) and
    /// `a_k - Delta/2 < a` (`DecayTransfer`); then, per anchor in order, the
    /// refusals of [`Self::centre`], [`EnergyMatrices::assemble`] and
    /// [`EnergyMatrices::certify`].
    pub fn certify(
        &self,
        anchors: &[DecayAnchor],
    ) -> Result<ReferenceDecayCertificate, CertificateRefusal> {
        if anchors.is_empty() {
            return Err(CertificateRefusal::DecayShape);
        }
        if anchors.len() > DECAY_ANCHORS {
            return Err(CertificateRefusal::Capacity);
        }
        let cells = self.reference.cells();
        if anchors.iter().any(|anchor| {
            anchor.boundary > cells || anchor.cells.is_empty() || anchor.cells.end > cells
        }) {
            return Err(CertificateRefusal::DecayShape);
        }
        let mut next = 0;
        for anchor in anchors {
            if anchor.cells.start != next {
                return Err(CertificateRefusal::DecayCoverage {
                    cell: next.min(anchor.cells.start),
                });
            }
            next = anchor.cells.end;
        }
        if next != cells {
            return Err(CertificateRefusal::DecayCoverage { cell: next });
        }
        let mut floors = Vec::with_capacity(anchors.len());
        for (index, anchor) in anchors.iter().enumerate() {
            admitted(&anchor.level)?;
            if anchor.level.compare(&self.rate)? == Ordering::Less {
                return Err(CertificateRefusal::DecayLevel { anchor: index });
            }
            let transfer = self.transfer(anchor.boundary, anchor.cells.clone())?;
            let floor = anchor.level.subtract(&transfer.half()?)?;
            if floor.compare(&self.rate)? == Ordering::Less {
                return Err(CertificateRefusal::DecayTransfer { anchor: index });
            }
            floors.push((transfer, floor));
        }
        let mut certified = Vec::with_capacity(anchors.len());
        for (anchor, (transfer, floor)) in anchors.iter().zip(floors) {
            let matrices = self.matrices(anchor.boundary, &anchor.level)?;
            let coercivity = matrices.certify(&anchor.cosine, &anchor.sine)?;
            certified.push(CertifiedAnchor {
                boundary: anchor.boundary,
                cells: anchor.cells.clone(),
                transfer,
                floor,
                coercivity,
            });
        }
        Ok(ReferenceDecayCertificate {
            problem: self.problem.id().clone(),
            support: self.reference.support().id().clone(),
            digest: *self.reference.digest(),
            horizon: self.reference.horizon().clone(),
            cutoff: self.cutoff.level().clone(),
            rate: self.rate.clone(),
            anchors: certified,
        })
    }
}

/// One checked anchor: its coercivity certificate at `v(j h)`, the transfer
/// bound over its cells and the level they hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedAnchor {
    boundary: usize,
    cells: Range<usize>,
    transfer: CertificateRational,
    floor: CertificateRational,
    coercivity: CoercivityCertificate,
}

impl CertifiedAnchor {
    /// The boundary `j` of `t_k = j h`.
    pub fn boundary(&self) -> usize {
        self.boundary
    }
    /// The cells covered.
    pub fn cells(&self) -> Range<usize> {
        self.cells.clone()
    }
    /// `a_k`, certified at `v(t_k)`.
    pub fn level(&self) -> &CertificateRational {
        self.coercivity.level()
    }
    /// `H*_k >= H_0(v(t_k))`.
    pub fn h_star(&self) -> &CertificateRational {
        self.coercivity.h_star()
    }
    /// `Delta_k >= sup H_0(v(t) - v(t_k))` over the covered cells.
    pub fn transfer(&self) -> &CertificateRational {
        &self.transfer
    }
    /// `a_k - Delta_k/2 >= a`: the level held on every covered cell.
    pub fn floor(&self) -> &CertificateRational {
        &self.floor
    }
    pub fn coercivity(&self) -> &CoercivityCertificate {
        &self.coercivity
    }
}

/// `Q_(v(t))(w) >= a ||w||_2^2` on every cell of one reference, from
/// anchors that tile its cells. Sealed: built only by
/// [`ReferenceDecay::certify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceDecayCertificate {
    problem: ProblemId,
    support: PhysicalSupportId,
    digest: [u8; 32],
    horizon: CertificateRational,
    cutoff: CertificateRational,
    rate: CertificateRational,
    anchors: Vec<CertifiedAnchor>,
}

impl ReferenceDecayCertificate {
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// The reference's physical support.
    pub fn support(&self) -> &PhysicalSupportId {
        &self.support
    }
    /// The reference's digest, recomputed at its admission.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// `b`, in s.
    pub fn horizon(&self) -> &CertificateRational {
        &self.horizon
    }
    /// The energy cutoff `L_e` of every anchor.
    pub fn cutoff(&self) -> &CertificateRational {
        &self.cutoff
    }
    /// The rate `a`, held on every cell.
    pub fn rate(&self) -> &CertificateRational {
        &self.rate
    }
    /// The anchors, tiling the cells in order.
    pub fn anchors(&self) -> &[CertifiedAnchor] {
        &self.anchors
    }
    /// The level held on `cell`, `None` past the last cell.
    pub fn level(&self, cell: usize) -> Option<&CertificateRational> {
        self.anchors
            .iter()
            .find(|anchor| anchor.cells.contains(&cell))
            .map(CertifiedAnchor::floor)
    }
    /// The least level held on any cell, at least [`Self::rate`].
    pub fn least_level(&self) -> &CertificateRational {
        let mut least = self.anchors[0].floor();
        for anchor in &self.anchors[1..] {
            if anchor.floor().compare(least) == Ok(Ordering::Less) {
                least = anchor.floor();
            }
        }
        least
    }
    /// `Conditional`: the form, the `H_0/2` lemma and the convexity bound
    /// are not authored, and no anchor carries a Lean theorem.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

#[cfg(test)]
mod tests;
