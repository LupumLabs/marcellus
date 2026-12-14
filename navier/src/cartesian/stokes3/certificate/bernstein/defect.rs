//! The physical `L^2` defect of an admitted Bernstein reference, per cell.
//!
//! On cell `c` the defect of `v` against the forced equation is
//!
//! ```text
//! r = v_t + nu A v + Pi B(v, v) - g,   g = Pi f = -nu Delta U,
//! ```
//!
//! in the translated sine frame of [`ReferenceCurve`](super::super::ReferenceCurve)'s
//! residual: at a positive output `l`,
//!
//! ```text
//! r_l = d_t b_l + nu |kappa_l|^2 (b_l - U_l) + Pi_l sum_(p+q=l) (kappa_q · b_p) b_q,
//! ```
//!
//! the sum over ordered signed pairs, the derivative on the second factor,
//! `p` parallel to `q` skipped (`kappa_q · b_p = 0` exactly). Since `v` lives
//! at `q <= N_v`, `r` lives at `q <= 2 N_v`, every output is enumerated and
//! the bound covers all of them. With `s` the cell coordinate, every term is
//! a degree-12 Bernstein polynomial: `d_t b = (6/h) sum_k (c_(k+1) - c_k)
//! B_k^5`, elevated; the product of two degree-6 polynomials has the
//! binomial convolution coefficients. Writing `r_k` for the vector of the
//! `k`-th coefficients over all outputs, convexity gives
//!
//! ```text
//! ||r(s)||_2 <= sum_k B_k^12(s) ||r_k||_2 <= max_k ||r_k||_2,
//! ||w||_2^2 = |T| sum_(signed l) |hat w_l|^2 = 2 |T| sum_(l > 0) |w_l|^2,
//! ```
//!
//! `|T|` the torus volume. The [`kernel`] computes every coefficient times
//! `C(12, j)` exactly in integers; the scales `sigma = 2^e/d`, `6/h`,
//! `nu pi^2 |n|^2/D^2` and `pi sigma/(D |n|^2)` enter afterwards as outward
//! [`Enclosure`]s with the one pinned `pi`, and the root is `sqrt_upper`.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::energy::{pi, threshold};
use super::super::pressure::pinned_pi_upper;
use super::super::verdict::{SupplierEvidence, admitted};
use super::{BernsteinReference, BernsteinReferenceCertificate, PHYSICAL_SUPPORT_ROWS, at_most};

mod kernel;
mod sums;

pub use sums::{BernsteinDefectSums, BernsteinDefectTerm};

use kernel::{BINOMIAL12, EMPTY, Frame, SLOTS, TERMS, Wide, Workspace};

/// The largest admitted number of ordered pairs `(p, q)` over all outputs;
/// `N_v = 32` needs 2,809,460 on the terminal fixture torus, `N_v = 40` an estimated
/// `1.1 10^7`.
pub const DEFECT_PAIR_WORK: usize = 1 << 24;
/// The largest admitted number of positive outputs; `N_v = 32` needs 8926,
/// `N_v = 40` an estimated 18,000.
pub const DEFECT_OUTPUT_ROWS: usize = 1 << 15;

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

/// The exact integer `value`, widened outward to 126 significant bits.
fn enclose(value: Wide) -> Result<Enclosure, CertificateRefusal> {
    let limbs = value.magnitude();
    let low = u128::from(limbs[0]) | (u128::from(limbs[1]) << 64);
    let high = u128::from(limbs[2]) | (u128::from(limbs[3]) << 64);
    let length = if high != 0 {
        256 - high.leading_zeros()
    } else {
        128 - low.leading_zeros()
    };
    let magnitude = if length <= 126 {
        Enclosure::integer(low as i128)?
    } else {
        let shift = length - 126;
        let floor = if shift >= 128 {
            high >> (shift - 128)
        } else {
            (low >> shift) | (high << (128 - shift))
        } as i128;
        Enclosure::integer(floor)?
            .hull(Enclosure::integer(floor + 1)?)
            .shifted(shift as i32)?
    };
    Ok(if value.is_negative() {
        magnitude.negate()
    } else {
        magnitude
    })
}

/// The defect frame of one admitted reference: outputs, pairs and scales,
/// built once and reused for every cell.
#[derive(Debug, Clone)]
pub struct BernsteinDefect<'a> {
    reference: &'a BernsteinReference,
    frame: Frame,
    datum: Vec<[i64; 3]>,
    /// `6/h`.
    rate: Enclosure,
    /// `nu pi^2 |n_l|^2/D^2` per output.
    diffusion: Vec<Enclosure>,
    /// `pi sigma/(D |n_l|^2)` per output.
    convection: Vec<Enclosure>,
    /// `2 |T| sigma^2/C(12, j)^2`, rounded up.
    factors: [Dyadic; TERMS],
}

impl<'a> BernsteinDefect<'a> {
    /// Refusals: a box above `ENERGY_BOX_WORK` points, more than
    /// [`DEFECT_PAIR_WORK`] pairs or [`DEFECT_OUTPUT_ROWS`] outputs, or a
    /// word bound above 254 bits (`Capacity`), before any cell; an output
    /// with `q > 2 N_v` for some pinned `pi` (`BernsteinDefectShape`), which
    /// the triangle inequality excludes and the frame checks.
    pub fn new(reference: &'a BernsteinReference) -> Result<Self, CertificateRefusal> {
        let support = reference.support();
        let frame = Frame::new(
            support.frequencies(),
            support.scale().factors(),
            PHYSICAL_SUPPORT_ROWS,
        )?;
        let d = support.wave_denominator();
        let reach = CertificateRational::integer(d)
            .multiply(&CertificateRational::integer(
                2 * i64::from(support.radius()),
            ))?
            .square()?;
        let inside = threshold(&pinned_pi_upper(), &reach)?;
        if frame.output_norms().iter().any(|norm| *norm > inside) {
            return Err(CertificateRefusal::BernsteinDefectShape);
        }
        let pi = pi()?;
        let scale = reference.scale().enclosure()?;
        let nu = Enclosure::from_rational(&reference.viscosity)?;
        let inverse = reference
            .width
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the cell width is positive"));
        let rate = Enclosure::from_rational(&inverse)?.multiply(Enclosure::integer(6)?)?;
        let squared = u128::from(d.unsigned_abs()).pow(2);
        let mut diffusion = Vec::with_capacity(frame.outputs().len());
        let mut convection = Vec::with_capacity(frame.outputs().len());
        for norm in frame.output_norms() {
            let ratio = CertificateRational::new(i128::from(*norm), squared)?;
            diffusion.push(nu.multiply(pi)?.multiply(pi)?.scale(&ratio)?);
            let inverse =
                CertificateRational::new(1, u128::from(d.unsigned_abs()) * *norm as u128)?;
            convection.push(pi.multiply(scale)?.scale(&inverse)?);
        }
        let mass = Enclosure::from_rational(&reference.volume)?
            .shifted(1)?
            .multiply(scale)?
            .multiply(scale)?;
        let mut factors = [Dyadic::ZERO; TERMS];
        for (slot, binomial) in factors.iter_mut().zip(BINOMIAL12) {
            let inverse = CertificateRational::new(1, (binomial * binomial) as u128)?;
            *slot = mass.scale(&inverse)?.upper();
        }
        let datum = reference
            .cell_controls(0)
            .unwrap_or_else(|| unreachable!("an admitted reference has a cell"))
            [..support.frequencies().len()]
            .to_vec();
        Ok(Self {
            reference,
            frame,
            datum,
            rate,
            diffusion,
            convection,
            factors,
        })
    }

    /// `2 N_v`, in 1/m: every output has `q <= 2 N_v`, checked.
    pub fn residual_support(&self) -> u32 {
        2 * self.reference.support().radius()
    }

    /// Signed output frequencies, `2` per positive output.
    pub fn signed_outputs(&self) -> usize {
        2 * self.frame.outputs().len()
    }

    /// Ordered signed pairs `(p, q)` with `p + q` a positive output.
    pub fn pairs(&self) -> usize {
        self.frame.pair_count()
    }

    /// The kernel's slot integers of `cell`; outside `0..C` is
    /// `BernsteinDefectShape`.
    fn slots(&self, cell: usize) -> Result<Workspace, CertificateRefusal> {
        let controls = self
            .reference
            .cell_controls(cell)
            .ok_or(CertificateRefusal::BernsteinDefectShape)?;
        let mut work = Workspace::new(&self.frame);
        kernel::cell(&self.frame, controls, &self.datum, &mut work)?;
        Ok(work)
    }

    /// `eps_up >= sup_(t in cell) ||r(t)||_2`. Refuses a cell outside
    /// `0..C` (`BernsteinDefectShape`).
    pub fn cell_bound(&self, cell: usize) -> Result<CertificateRational, CertificateRefusal> {
        let work = self.slots(cell)?;
        let mut sums = [Dyadic::ZERO; TERMS];
        let (convection, linear) = (work.convection(), work.linear());
        for (o, row) in self.frame.output_rows().iter().enumerate() {
            for (j, sum) in sums.iter_mut().enumerate() {
                for a in 0..3 {
                    let slot = o * SLOTS + 3 * j + a;
                    let (projected, [rate, level]) = (convection[slot], linear[slot]);
                    let mut x = if projected == Wide::ZERO {
                        Enclosure::ZERO
                    } else {
                        enclose(projected)?.multiply(self.convection[o])?
                    };
                    if *row != EMPTY {
                        if rate != 0 {
                            x = x.sum(Enclosure::integer(rate)?.multiply(self.rate)?)?;
                        }
                        if level != 0 {
                            x = x.sum(Enclosure::integer(level)?.multiply(self.diffusion[o])?)?;
                        }
                    }
                    let magnitude = x.magnitude_upper();
                    *sum = plus(*sum, up(magnitude, magnitude)?)?;
                }
            }
        }
        let mut largest = Dyadic::ZERO;
        for (sum, factor) in sums.into_iter().zip(self.factors) {
            largest = largest.max(up(sum, factor)?.sqrt_upper()?);
        }
        largest.to_rational()
    }
}

/// One checked cell: the computed `eps_up` and the accepted supplier `eps_i`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinDefectCell {
    bound: CertificateRational,
    accepted: CertificateRational,
}

impl BernsteinDefectCell {
    /// `eps_up >= sup_(t in cell) ||r(t)||_2`.
    pub fn bound(&self) -> &CertificateRational {
        &self.bound
    }
    /// The supplied `eps_i >= eps_up`.
    pub fn accepted(&self) -> &CertificateRational {
        &self.accepted
    }
}

/// The norm bounds and the defect bounds of one admitted reference, both
/// checked in one call. Sealed: built only by [`check_bernstein_defect`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinDefectCertificate {
    reference: BernsteinReferenceCertificate,
    residual_support: u32,
    signed_outputs: usize,
    cells: Vec<BernsteinDefectCell>,
}

impl BernsteinDefectCertificate {
    /// The `V_c`, `D_c`, `H_c` certificate of the same reference.
    pub fn reference(&self) -> &BernsteinReferenceCertificate {
        &self.reference
    }
    /// `2 N_v`: every output frequency of the defect has `q <= 2 N_v`.
    pub fn residual_support(&self) -> u32 {
        self.residual_support
    }
    /// Signed output frequencies the bound covers.
    pub fn signed_outputs(&self) -> usize {
        self.signed_outputs
    }
    pub fn cells(&self) -> &[BernsteinDefectCell] {
        &self.cells
    }
    /// The defect's tail allowance `eta_L` of Theorem M′ at a cascade cutoff
    /// `L`: zero when `2 N_v <= L`, since the defect lives at `q <= 2 N_v`
    /// and `g` on the datum modes at `q <= N_v`; `None` otherwise, as no
    /// tail is bounded here. At `N_v = 32`, `eta_68 = eta_100 = 0`.
    pub fn tail_allowance(&self, cutoff: u32) -> Option<CertificateRational> {
        (self.residual_support <= cutoff).then(CertificateRational::zero)
    }
    /// `Conditional`: Theorem M′, which consumes the bounds, is not
    /// authored.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// Checks the reference's norm bounds ([`BernsteinReference::certify`],
/// refusals first), then every cell's `eps_up` against the supplied `eps_i`.
/// Refusals: a count other than `C` (`BernsteinDefectShape`), a wide or
/// negative `eps_i`, the refusals of [`BernsteinDefect::new`], then the
/// first `eps_up > eps_i` in cell order (`BernsteinDefectExceeded`).
pub fn check_bernstein_defect(
    reference: &BernsteinReference,
    supplied: &[CertificateRational],
) -> Result<BernsteinDefectCertificate, CertificateRefusal> {
    let certificate = reference.certify()?;
    if supplied.len() != reference.cells() {
        return Err(CertificateRefusal::BernsteinDefectShape);
    }
    for eps in supplied {
        admitted(eps)?;
        if eps.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
    }
    let defect = BernsteinDefect::new(reference)?;
    let mut cells = Vec::with_capacity(supplied.len());
    for (cell, eps) in supplied.iter().enumerate() {
        let bound = defect.cell_bound(cell)?;
        if !at_most(&bound, eps)? {
            return Err(CertificateRefusal::BernsteinDefectExceeded { cell });
        }
        cells.push(BernsteinDefectCell {
            bound,
            accepted: eps.clone(),
        });
    }
    Ok(BernsteinDefectCertificate {
        reference: certificate,
        residual_support: defect.residual_support(),
        signed_outputs: defect.signed_outputs(),
        cells,
    })
}

#[cfg(test)]
mod tests;
