//! The residual upper `eps` of a reference curve: premises (F1) and (F2).
//!
//! On cell `c` the residual of `v` against the forced equation
//! `d_t u + nu |kappa|^2 (u - U) + Pi (u · grad u) = 0` (forcing
//! `g = -nu Delta U`) has, at each positive output mode `m` of
//! [`reference_modes`]`(2N)` (416 for N4: `1 <= |m|_1 <= 8`), the sine
//! coefficient
//!
//! ```text
//! r_m(s) = d_t b_m + nu |kappa_m|^2 (b_m - U_m) + Pi_m sum_(p+q=m) (kappa_q · b_p) b_q
//! ```
//!
//! of degree [`RESIDUAL_TIME_DEGREE`] in `s`, where `b_m = U_m = 0` off the
//! input modes. The sum runs over the signed list: the positive
//! representatives and their conjugates `-m` carrying `-b_m`. It is the sine
//! form of Lean `Bilinear.B`, `Pi_m sum i (kappa_q · v_p) v_q` with
//! `v_m = -i b_m`: the derivative hits the second factor. A pair with
//! `p`, `q` parallel is skipped, since `kappa_q · b_p = 0` exactly by
//! admission. `d_t b = (2/h) sum_p (p + 1) c_(p+1) s^p`.
//!
//! With `L_a = n_a/d_a`, `kappa_m = (2 pi/P) w_m` for the integer
//! `w_a = l_a d_a prod_(b != a) n_b`, `l = K m`, and `P = prod_a n_a`; `pi`
//! is the interval `[pi_lo, pi_hi]` of Mathlib `Real.pi_gt_d20` and
//! `Real.pi_lt_d20`, kept symbolic until the convection and diffusion
//! scales. The Leray projector `Pi_m z = z - w (w · z)/|w|^2` has exact
//! rational entries, in which `pi` cancels. Every operation is an outward
//! [`Enclosure`]. The bound
//!
//! ```text
//! eps_up = 2 sum_m e^(rho r_m) sum_k |r_(m,k)|_2 >= sup_s ||r||_rho
//! ```
//!
//! is split as the bundle's `retained` (`|m|_1 <= N`) plus `omitted`
//! (`N < |m|_1 <= 2N`); both enter `eps_up`.
//!
//! The optional mode ledger retains the unweighted `sum_k |r_(m,k)|_2`
//! before multiplication by the weight and before doubling the sum. The
//! mode table covers the same nonzero positive output representatives. The
//! coefficient at zero vanishes: the linear terms have no zero mode, and
//! every pair `p + q = 0` is parallel and vanishes by solenoidality.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::verdict::{SupplierEvidence, admitted};
use super::{
    ReferenceBound, ReferenceCertificate, ReferenceCurve, at_most, check_reference_cells,
    norm_upper, plus, radii_and_weights, reference_modes, up,
};
use crate::cartesian::ExactRational3;
use std::collections::{HashMap, TryReserveError};
use std::fmt;
use std::sync::Arc;

/// The degree in `s` of every residual coefficient.
pub const RESIDUAL_TIME_DEGREE: u32 = 6;

const POWERS: usize = RESIDUAL_TIME_DEGREE as usize + 1;
type Cubic = [[Enclosure; 3]; 4];
/// At most 8 MiB of cell-mode values with 32-byte dyadics, plus one frequency
/// catalogue. The N4 reference uses 20 × 416 = 8320 entries.
const MODE_DEFECT_WORK: usize = 1 << 18;
const MODE_RADIUS_BITS: u32 = 128;

/// The frequency of one positive output representative and its radius interval.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::cartesian::stokes3::certificate) struct DefectFrequency {
    /// Physical torus frequency `l = K m` before dividing by lengths.
    pub(in crate::cartesian::stokes3::certificate) frequency: [i64; 3],
    /// `[q_lo, q_hi]` encloses `q = |kappa_l|` in inverse metres.
    pub(in crate::cartesian::stokes3::certificate) radius: [Dyadic; 2],
}

/// Per-cell magnitude uppers aligned with a shared catalogue. There is one
/// entry per positive output representative, including those with upper
/// zero. A stored value bounds the norm of that single Fourier coefficient
/// uniformly on its cell, without an analytic weight or a conjugate factor.
#[derive(PartialEq, Eq)]
pub(in crate::cartesian::stokes3::certificate) struct ModeDefectLedger {
    frequencies: Vec<DefectFrequency>,
    magnitudes: Vec<Dyadic>,
}

impl fmt::Debug for ModeDefectLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let modes = self.frequencies.len();
        let entries = self.magnitudes.len();
        let cells = entries.checked_div(modes).unwrap_or_default();
        f.debug_struct("ModeDefectLedger")
            .field("modes", &modes)
            .field("cells", &cells)
            .field("entries", &entries)
            .finish()
    }
}

impl ModeDefectLedger {
    pub(in crate::cartesian::stokes3::certificate) fn frequencies(&self) -> &[DefectFrequency] {
        &self.frequencies
    }

    /// Frequencies and unweighted upper magnitudes for one cell in catalogue
    /// order, or `None` if the cell is outside the reference partition.
    pub(in crate::cartesian::stokes3::certificate) fn cell(
        &self,
        cell: usize,
    ) -> Option<impl ExactSizeIterator<Item = (&DefectFrequency, Dyadic)>> {
        let width = self.frequencies.len();
        let start = cell.checked_mul(width)?;
        let end = start.checked_add(width)?;
        let bounds = self.magnitudes.get(start..end)?;
        Some(self.frequencies.iter().zip(bounds.iter().copied()))
    }
}

fn reserve_mode_defects(cells: usize, modes: usize) -> Result<Vec<Dyadic>, CertificateRefusal> {
    let count = cells
        .checked_mul(modes)
        .filter(|count| *count <= MODE_DEFECT_WORK)
        .ok_or(CertificateRefusal::Capacity)?;
    let mut magnitudes = Vec::new();
    magnitudes
        .try_reserve_exact(count)
        .map_err(|_| CertificateRefusal::Capacity)?;
    Ok(magnitudes)
}

/// Outward uppers of `sup_s ||r(t)||_rho` on one cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceResidualBounds {
    retained: CertificateRational,
    omitted: CertificateRational,
    total: CertificateRational,
}

impl ReferenceResidualBounds {
    /// The part on the output modes with `|m|_1 <= N`.
    pub fn retained(&self) -> &CertificateRational {
        &self.retained
    }
    /// The part on the output modes with `N < |m|_1 <= 2N`.
    pub fn omitted(&self) -> &CertificateRational {
        &self.omitted
    }
    /// `eps_up = retained + omitted`, rounded up.
    pub fn total(&self) -> &CertificateRational {
        &self.total
    }
}

/// One checked cell: the computed uppers and the accepted supplier `eps_i`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceResidualCell {
    bounds: ReferenceResidualBounds,
    residual: CertificateRational,
}

impl ReferenceResidualCell {
    pub fn bounds(&self) -> &ReferenceResidualBounds {
        &self.bounds
    }
    /// The supplied `eps_i >= eps_up`.
    pub fn residual(&self) -> &CertificateRational {
        &self.residual
    }
}

/// The cell and residual uppers of one admitted curve that meet the
/// supplier's `V_i`, `D_i` and `eps_i`: both are checked in one call, so
/// they cannot come from different curves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceResidualCertificate {
    reference: ReferenceCertificate,
    cells: Vec<ReferenceResidualCell>,
    mode_defects: Option<Arc<ModeDefectLedger>>,
}

impl ReferenceResidualCertificate {
    /// Copy the two cell tables with fallible allocation.
    pub(in crate::cartesian::stokes3::certificate) fn try_clone(
        &self,
    ) -> Result<Self, TryReserveError> {
        let ReferenceCertificate {
            problem,
            support,
            analytic_radius,
            width,
            digest,
            terminal,
            exact_terminal,
            cells: source,
            forcing,
        } = &self.reference;
        let mut reference_cells = Vec::new();
        reference_cells.try_reserve_exact(source.len())?;
        let mut cells = Vec::new();
        cells.try_reserve_exact(self.cells.len())?;
        reference_cells.extend_from_slice(source);
        cells.extend_from_slice(&self.cells);
        Ok(Self {
            reference: ReferenceCertificate {
                problem: problem.clone(),
                support: support.clone(),
                analytic_radius: analytic_radius.clone(),
                width: width.clone(),
                digest: *digest,
                terminal: terminal.clone(),
                exact_terminal: exact_terminal.clone(),
                cells: reference_cells,
                forcing: forcing.clone(),
            },
            cells,
            mode_defects: self.mode_defects.clone(),
        })
    }

    /// Retains unweighted, per-mode defect uppers for heat observations.
    /// Checks the output order and the ledger budget before checking the
    /// scalar bounds as [`check_reference_residual`] does. Returns
    /// `Capacity` when the cell count times the positive output mode
    /// count exceeds 262144 or reserving either ledger vector fails. A row
    /// bridge can use the ledger to tighten its vector radius.
    pub fn check_with_mode_defects(
        curve: &ReferenceCurve,
        supplied: &[(CertificateRational, CertificateRational)],
        supplied_eps: &[CertificateRational],
    ) -> Result<Self, CertificateRefusal> {
        check(curve, supplied, supplied_eps, true)
    }

    pub(in crate::cartesian::stokes3::certificate) fn mode_defects(
        &self,
    ) -> Option<&ModeDefectLedger> {
        self.mode_defects.as_deref()
    }

    /// The `V_up`, `D_up` certificate of the same curve.
    pub fn reference(&self) -> &ReferenceCertificate {
        &self.reference
    }
    pub fn cells(&self) -> &[ReferenceResidualCell] {
        &self.cells
    }
    /// `Conditional`: the returned bounds are not yet linked to the Lean premises.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// Signed geometry before the physical projector and diffusion are built.
struct FrequencyFrame {
    outputs: Vec<[i32; 3]>,
    frequencies: Vec<[i64; 3]>,
    input_count: usize,
    axes: [i128; 3],
    period: i128,
    signed: Vec<[Enclosure; 3]>,
    pairs: Vec<Vec<(usize, usize)>>,
}

/// The physical data shared by both time bases.
struct Frame {
    outputs: Vec<[i32; 3]>,
    #[cfg(test)]
    frequencies: Vec<[i64; 3]>,
    /// `w` of signed input `i`: `m_i` for `i < n`, `-m_(i-n)` otherwise.
    signed: Vec<[Enclosure; 3]>,
    /// The signed pairs `(p, q)` with `p + q = m`, `p` not parallel to `q`.
    pairs: Vec<Vec<(usize, usize)>>,
    /// `w_m` and `w_m/|w_m|^2` per output.
    leray: Vec<[[Enclosure; 3]; 2]>,
    /// `nu |kappa_m|^2` per input.
    diffusion: Vec<Enclosure>,
    /// `2 pi/P`.
    scale: Enclosure,
}

struct HermiteFrame {
    physical: Frame,
    order: u32,
    /// `>= e^(rho r_m)` per output.
    weights: Vec<Dyadic>,
    /// `2 (p + 1)/h` for `p = 0, 1, 2`.
    rates: [Enclosure; 3],
}

fn capacity<T>(value: Option<T>) -> Result<T, CertificateRefusal> {
    value.ok_or(CertificateRefusal::Capacity)
}

fn negated(m: [i32; 3]) -> [i32; 3] {
    m.map(|x| -x)
}

fn parallel(a: [i32; 3], b: [i32; 3]) -> bool {
    let (a, b) = (a.map(i64::from), b.map(i64::from));
    a[1] * b[2] == a[2] * b[1] && a[2] * b[0] == a[0] * b[2] && a[0] * b[1] == a[1] * b[0]
}

fn weight(m: &[i32; 3]) -> u32 {
    m.iter().map(|x| x.unsigned_abs()).sum()
}

fn integer_wave(axes: [i128; 3], frequency: [i64; 3]) -> Result<[i128; 3], CertificateRefusal> {
    let mut w = [0_i128; 3];
    for a in 0..3 {
        w[a] = capacity(axes[a].checked_mul(i128::from(frequency[a])))?;
    }
    Ok(w)
}

fn points([x, y, z]: [i128; 3]) -> Result<[Enclosure; 3], CertificateRefusal> {
    Ok([
        Enclosure::integer(x)?,
        Enclosure::integer(y)?,
        Enclosure::integer(z)?,
    ])
}

impl FrequencyFrame {
    /// Builds the signed catalogue for the validated order-`2N` outputs.
    /// Refuses integer scales outside `i128` (`Capacity`).
    fn new(
        modes: &[[i32; 3]],
        outputs: Vec<[i32; 3]>,
        lengths: [ExactRational3; 3],
        k: &[[i64; 3]; 3],
    ) -> Result<Self, CertificateRefusal> {
        let n = modes.len();
        if outputs.get(..n) != Some(modes) {
            return Err(CertificateRefusal::ReferenceShape);
        }
        let mut product = 1_i128;
        for length in &lengths {
            product = capacity(product.checked_mul(length.numerator()))?;
        }
        let mut axis = [0_i128; 3];
        for (a, slot) in axis.iter_mut().enumerate() {
            *slot = capacity(
                (0..3)
                    .filter(|b| *b != a)
                    .try_fold(lengths[a].denominator(), |acc, b| {
                        acc.checked_mul(lengths[b].numerator())
                    }),
            )?;
        }
        // `|m|_1 <= 16` and each entry of K is an i32 frequency.
        let frequency = |m: &[i32; 3]| -> [i64; 3] {
            std::array::from_fn(|a| (0..3).map(|j| k[a][j] * i64::from(m[j])).sum())
        };
        let signed_modes: Vec<[i32; 3]> = modes
            .iter()
            .copied()
            .chain(modes.iter().copied().map(negated))
            .collect();
        let signed = signed_modes
            .iter()
            .map(|m| points(integer_wave(axis, frequency(m))?))
            .collect::<Result<Vec<_>, _>>()?;
        let lookup: HashMap<[i32; 3], usize> = signed_modes
            .iter()
            .enumerate()
            .map(|(i, m)| (*m, i))
            .collect();
        let pairs = outputs
            .iter()
            .map(|m| {
                signed_modes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| {
                        let q = std::array::from_fn(|a| m[a] - p[a]);
                        let j = *lookup.get(&q)?;
                        (!parallel(*p, q)).then_some((i, j))
                    })
                    .collect()
            })
            .collect();
        let frequencies = outputs.iter().map(frequency).collect();
        Ok(Self {
            outputs,
            frequencies,
            input_count: n,
            axes: axis,
            period: product,
            signed,
            pairs,
        })
    }

    fn physical(
        self,
        viscosity: &CertificateRational,
        mut defects: Option<(&mut ModeDefectLedger, &[Dyadic])>,
    ) -> Result<Frame, CertificateRefusal> {
        let pi = Enclosure::from_rational(&pinned_pi_lower())?
            .hull(Enclosure::from_rational(&pinned_pi_upper())?);
        let inverse = CertificateRational::new(1, self.period.unsigned_abs())?;
        let scale = pi
            .shifted(1)?
            .multiply(Enclosure::from_rational(&inverse)?)?;
        let nu = Enclosure::from_rational(viscosity)?;
        let mut leray = Vec::with_capacity(self.outputs.len());
        let mut diffusion = Vec::with_capacity(self.input_count);
        for (index, &frequency) in self.frequencies.iter().enumerate() {
            let w = integer_wave(self.axes, frequency)?;
            let mut norm = 0_u128;
            for x in w {
                let x = x.unsigned_abs();
                norm = capacity(x.checked_mul(x).and_then(|s| norm.checked_add(s)))?;
            }
            let mut ratio = [Enclosure::ZERO; 3];
            for (slot, x) in ratio.iter_mut().zip(w) {
                *slot = Enclosure::from_rational(&CertificateRational::new(x, norm)?)?;
            }
            if index < self.input_count {
                let norm = Enclosure::integer(capacity(i128::try_from(norm).ok())?)?;
                diffusion.push(nu.multiply(scale.multiply(scale)?)?.multiply(norm)?);
            }
            leray.push([points(w)?, ratio]);
            if let Some((ledger, radii)) = &mut defects {
                let square = CertificateRational::from_dyadic(false, norm, 0)?;
                let root = Enclosure::from_rational(&square.sqrt_lower(MODE_RADIUS_BITS)?)?;
                ledger.frequencies.push(DefectFrequency {
                    frequency,
                    radius: [scale.multiply(root)?.lower(), radii[index]],
                });
            }
        }
        Ok(Frame {
            outputs: self.outputs,
            #[cfg(test)]
            frequencies: self.frequencies,
            signed: self.signed,
            pairs: self.pairs,
            leray,
            diffusion,
            scale,
        })
    }
}

impl Frame {
    /// Per-power defect of one output. `rates[p]` turns input power
    /// `p + 1` into power `p` of the time derivative in the chosen basis.
    fn coefficients(
        &self,
        index: usize,
        signed: [&[Cubic]; 2],
        initial: &[[Enclosure; 3]],
        rates: &[Enclosure; 3],
    ) -> Result<[[Enclosure; 3]; POWERS], CertificateRefusal> {
        let n = initial.len();
        let input = |i| {
            if i < n {
                &signed[0][i]
            } else {
                &signed[1][i - n]
            }
        };
        let mut r = [[Enclosure::ZERO; 3]; POWERS];
        for &(i, j) in &self.pairs[index] {
            let (bp, bq, wq) = (input(i), input(j), &self.signed[j]);
            let mut dot = [Enclosure::ZERO; 4];
            for (slot, vector) in dot.iter_mut().zip(bp) {
                for (w, x) in wq.iter().zip(vector) {
                    *slot = slot.sum(w.multiply(*x)?)?;
                }
            }
            for (p, d) in dot.iter().enumerate() {
                for (q, vector) in bq.iter().enumerate() {
                    for (slot, x) in r[p + q].iter_mut().zip(vector) {
                        *slot = slot.sum(d.multiply(*x)?)?;
                    }
                }
            }
        }
        let [w, ratio] = &self.leray[index];
        for vector in &mut r {
            let mut along = Enclosure::ZERO;
            for (slot, w) in vector.iter_mut().zip(w) {
                *slot = slot.multiply(self.scale)?;
                along = along.sum(w.multiply(*slot)?)?;
            }
            for (slot, ratio) in vector.iter_mut().zip(ratio) {
                *slot = slot.subtract(ratio.multiply(along)?)?;
            }
        }
        if index < n {
            let (c, initial) = (&signed[0][index], &initial[index]);
            let diffusion = self.diffusion[index];
            for (p, vector) in c.iter().enumerate() {
                for a in 0..3 {
                    let x = if p == 0 {
                        vector[a].subtract(initial[a])?
                    } else {
                        vector[a]
                    };
                    r[p][a] = r[p][a].sum(diffusion.multiply(x)?)?;
                }
            }
            for (p, rate) in rates.iter().enumerate() {
                for a in 0..3 {
                    r[p][a] = r[p][a].sum(rate.multiply(c[p + 1][a])?)?;
                }
            }
        }
        Ok(r)
    }
}

fn negative_coefficients(positive: &[Cubic]) -> Vec<Cubic> {
    positive
        .iter()
        .map(|c| c.map(|vector| vector.map(Enclosure::negate)))
        .collect()
}

impl HermiteFrame {
    fn new(
        curve: &ReferenceCurve,
        outputs: Vec<[i32; 3]>,
        defects: Option<&mut ModeDefectLedger>,
    ) -> Result<Self, CertificateRefusal> {
        let lattice = FrequencyFrame::new(&curve.modes, outputs, curve.lengths, &curve.matrix)?;
        let (radii, weights) =
            radii_and_weights(&curve.lengths, &lattice.frequencies, &curve.analytic_radius)?;
        let physical = lattice.physical(
            &curve.viscosity,
            defects.map(|ledger| (ledger, radii.as_slice())),
        )?;
        let inverse = curve
            .width
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the cell width is positive"));
        let rate = Enclosure::from_rational(&inverse)?.shifted(1)?;
        let rates = [
            rate,
            rate.multiply(Enclosure::integer(2)?)?,
            rate.multiply(Enclosure::integer(3)?)?,
        ];
        Ok(Self {
            physical,
            order: curve.support.order(),
            weights,
            rates,
        })
    }

    /// The outward residual uppers of `cell`, appending one unweighted
    /// magnitude per output to the preallocated ledger when requested.
    fn bounds(
        &self,
        curve: &ReferenceCurve,
        cell: usize,
        mut defects: Option<&mut Vec<Dyadic>>,
    ) -> Result<ReferenceResidualBounds, CertificateRefusal> {
        let positive = curve.coefficients(cell)?;
        let negative = negative_coefficients(&positive);
        let initial = &curve.nodes[0];
        let (mut retained, mut omitted) = (Dyadic::ZERO, Dyadic::ZERO);
        for (index, m) in self.physical.outputs.iter().enumerate() {
            let r =
                self.physical
                    .coefficients(index, [&positive, &negative], initial, &self.rates)?;
            let mut sum = Dyadic::ZERO;
            for vector in &r {
                sum = plus(sum, norm_upper(vector)?)?;
            }
            if let Some(magnitudes) = &mut defects {
                magnitudes.push(sum);
            }
            let weighted = up(self.weights[index], sum)?;
            if weight(m) <= self.order {
                retained = plus(retained, weighted)?;
            } else {
                omitted = plus(omitted, weighted)?;
            }
        }
        let twice = |x: Dyadic| Enclosure::point(x).shifted(1).map(Enclosure::upper);
        let (retained, omitted) = (twice(retained)?, twice(omitted)?);
        Ok(ReferenceResidualBounds {
            retained: retained.to_rational()?,
            omitted: omitted.to_rational()?,
            total: plus(retained, omitted)?.to_rational()?,
        })
    }
}

impl ReferenceCurve {
    /// The outward residual uppers of `cell`. Refuses a cell outside
    /// `0..M` (`ReferenceShape`), `2N > 16` (`SupportOrder`) and integer
    /// frequency scales outside `i128` (`Capacity`).
    pub fn residual_bounds(
        &self,
        cell: usize,
    ) -> Result<ReferenceResidualBounds, CertificateRefusal> {
        if cell >= self.cells() {
            return Err(CertificateRefusal::ReferenceShape);
        }
        let outputs = reference_modes(2 * self.support.order())?;
        HermiteFrame::new(self, outputs, None)?.bounds(self, cell, None)
    }
}

/// Checks the cells against `supplied` `(V_i, D_i)` as
/// [`check_reference_cells`] does, with its refusals first, then every
/// cell's `eps_up` against the supplied `eps_i`. Refusals: a count other
/// than `M` (`ReferenceShape`), widths, a negative supplied value, the
/// refusals of [`ReferenceCurve::residual_bounds`], then the first
/// `eps_up > eps_i` in cell order (`ReferenceBoundExceeded` with
/// [`ReferenceBound::Residual`]).
pub fn check_reference_residual(
    curve: &ReferenceCurve,
    supplied: &[(CertificateRational, CertificateRational)],
    supplied_eps: &[CertificateRational],
) -> Result<ReferenceResidualCertificate, CertificateRefusal> {
    check(curve, supplied, supplied_eps, false)
}

fn check(
    curve: &ReferenceCurve,
    supplied: &[(CertificateRational, CertificateRational)],
    supplied_eps: &[CertificateRational],
    keep_mode_defects: bool,
) -> Result<ReferenceResidualCertificate, CertificateRefusal> {
    // Bound the extra storage before running the all-cell scalar checks.
    let (outputs, mut defects) = if keep_mode_defects {
        let outputs = reference_modes(2 * curve.support.order())?;
        let mut frequencies = Vec::new();
        frequencies
            .try_reserve_exact(outputs.len())
            .map_err(|_| CertificateRefusal::Capacity)?;
        let ledger = ModeDefectLedger {
            frequencies,
            magnitudes: reserve_mode_defects(curve.cells(), outputs.len())?,
        };
        (Some(outputs), Some(ledger))
    } else {
        (None, None)
    };
    let reference = check_reference_cells(curve, supplied)?;
    if supplied_eps.len() != curve.cells() {
        return Err(CertificateRefusal::ReferenceShape);
    }
    for eps in supplied_eps {
        admitted(eps)?;
        if eps.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
    }
    let outputs = match outputs {
        Some(outputs) => outputs,
        None => reference_modes(2 * curve.support.order())?,
    };
    let frame = HermiteFrame::new(curve, outputs, defects.as_mut())?;
    let mut cells = Vec::with_capacity(supplied_eps.len());
    for (cell, eps) in supplied_eps.iter().enumerate() {
        let magnitudes = defects.as_mut().map(|ledger| &mut ledger.magnitudes);
        let bounds = frame.bounds(curve, cell, magnitudes)?;
        if !at_most(&bounds.total, eps)? {
            let which = ReferenceBound::Residual;
            return Err(CertificateRefusal::ReferenceBoundExceeded { cell, which });
        }
        cells.push(ReferenceResidualCell {
            bounds,
            residual: eps.clone(),
        });
    }
    Ok(ReferenceResidualCertificate {
        reference,
        cells,
        mode_defects: defects.map(Arc::new),
    })
}

#[cfg(test)]
pub(in crate::cartesian::stokes3::certificate) struct DegreeTwo<'p> {
    problem: &'p super::TerminalProblem3,
    frame: Frame,
    initial: Vec<[Enclosure; 3]>,
    positive: Vec<Cubic>,
    negative: Vec<Cubic>,
    rates: [Enclosure; 3],
}

#[cfg(test)]
impl<'p> DegreeTwo<'p> {
    /// Encloses the exact balanced Taylor polynomial in physical seconds.
    pub(in crate::cartesian::stokes3::certificate) fn new(
        problem: &'p super::TerminalProblem3,
    ) -> Result<Self, CertificateRefusal> {
        // Fixed raw catalogues: 31 positive inputs, 62 signed inputs and
        // 188 positive outputs. Pair lookup visits at most 188 * 62 slots.
        let order = 3;
        let (matrix, _, _) = super::super::support::descriptor(problem, order)?;
        let modes = reference_modes(order)?;
        let outputs = reference_modes(2 * order)?;
        let frame = FrequencyFrame::new(&modes, outputs, problem.lengths(), &matrix)?
            .physical(&CertificateRational::exact(problem.viscosity()), None)?;
        let mut initial = vec![[Enclosure::ZERO; 3]; modes.len()];
        for (j, mode) in problem.modes().iter().enumerate() {
            let unit = std::array::from_fn(|axis| i32::from(axis == j));
            let index = modes
                .iter()
                .position(|m| *m == unit)
                .ok_or(CertificateRefusal::ReferenceShape)?;
            for (slot, amplitude) in initial[index].iter_mut().zip(mode.sine().velocity()) {
                *slot = Enclosure::from_rational(&CertificateRational::exact(amplitude).half()?)?;
            }
        }
        let rates = [
            Enclosure::integer(1)?,
            Enclosure::integer(2)?,
            Enclosure::integer(3)?,
        ];
        let mut positive = vec![[[Enclosure::ZERO; 3]; 4]; modes.len()];
        for (c, seed) in positive.iter_mut().zip(&initial) {
            c[0] = *seed;
        }
        for (degree, support) in [2, 3].into_iter().enumerate() {
            let negative = negative_coefficients(&positive);
            // With power p+1 still zero, residual power p lacks only (p+1)c[p+1].
            let count = modes.partition_point(|m| weight(m) <= support);
            let next = (0..count)
                .map(|index| {
                    frame
                        .coefficients(index, [&positive, &negative], &initial, &rates)
                        .map(|r| r[degree])
                })
                .collect::<Result<Vec<_>, _>>()?;
            for (c, r) in positive.iter_mut().zip(next) {
                for (slot, x) in c[degree + 1].iter_mut().zip(r) {
                    *slot = x.negate().shifted(-(degree as i32))?;
                }
            }
        }
        let negative = negative_coefficients(&positive);
        Ok(Self {
            problem,
            frame,
            initial,
            positive,
            negative,
            rates,
        })
    }

    fn residual(&self, index: usize) -> Result<[[Enclosure; 3]; POWERS], CertificateRefusal> {
        self.frame.coefficients(
            index,
            [&self.positive, &self.negative],
            &self.initial,
            &self.rates,
        )
    }

    /// Full signed unweighted mass, physical first moment, and defect at each time power.
    pub(in crate::cartesian::stokes3::certificate) fn finite_caps(
        &self,
    ) -> Result<DegreeTwoCaps, CertificateRefusal> {
        fn signed_sums<const N: usize>(
            positive: [Dyadic; N],
        ) -> Result<[CertificateRational; N], CertificateRefusal> {
            let mut sums = std::array::from_fn(|_| CertificateRational::zero());
            for (sum, bound) in sums.iter_mut().zip(positive) {
                *sum = Enclosure::point(bound).shifted(1)?.upper().to_rational()?;
            }
            Ok(sums)
        }

        let mut mass = [Dyadic::ZERO; 4];
        let mut first_moment = [Dyadic::ZERO; 4];
        for (coefficients, [wave, _]) in self.positive.iter().zip(&self.frame.leray) {
            let radius = up(self.frame.scale.upper(), norm_upper(wave)?)?;
            for (power, vector) in coefficients.iter().enumerate() {
                let norm = norm_upper(vector)?;
                mass[power] = plus(mass[power], norm)?;
                first_moment[power] = plus(first_moment[power], up(radius, norm)?)?;
            }
        }
        let mut defect = [Dyadic::ZERO; POWERS];
        for index in 0..self.frame.outputs.len() {
            for (upper, vector) in defect.iter_mut().zip(self.residual(index)?) {
                *upper = plus(*upper, norm_upper(&vector)?)?;
            }
        }
        Ok(DegreeTwoCaps {
            mass: signed_sums(mass)?,
            first_moment: signed_sums(first_moment)?,
            defect: signed_sums(defect)?,
        })
    }

    pub(in crate::cartesian::stokes3::certificate) fn problem(
        &self,
    ) -> &'p super::TerminalProblem3 {
        self.problem
    }

    /// One row of the signed terminal velocity and its quadratic pressure.
    /// The positive input prefix, its negatives and the output pairs use the same frame.
    pub(in crate::cartesian::stokes3::certificate) fn normal_rows(
        &self,
        axis: crate::cartesian::Axis3,
    ) -> Result<
        impl Iterator<Item = Result<TerminalNormalRow, CertificateRefusal>> + '_,
        CertificateRefusal,
    > {
        let time = Enclosure::from_rational(&CertificateRational::exact(self.problem.time()))?;
        let twice_viscosity =
            Enclosure::from_rational(&CertificateRational::exact(self.problem.viscosity()))?
                .shifted(1)?;
        let mut terminal = Vec::with_capacity(2 * self.positive.len());
        for [constant, first, second, _] in &self.positive {
            let mut value = [Enclosure::ZERO; 3];
            for (a, slot) in value.iter_mut().enumerate() {
                *slot =
                    constant[a].sum(time.multiply(first[a].sum(time.multiply(second[a])?)?)?)?;
            }
            terminal.push(value);
        }
        self.frame.normal_rows(axis, twice_viscosity, terminal)
    }
}

#[cfg(test)]
impl Frame {
    fn normal_rows(
        &self,
        axis: crate::cartesian::Axis3,
        twice_viscosity: Enclosure,
        mut terminal: Vec<[Enclosure; 3]>,
    ) -> Result<
        impl Iterator<Item = Result<TerminalNormalRow, CertificateRefusal>> + '_,
        CertificateRefusal,
    > {
        let input_count = terminal.len();
        for index in 0..input_count {
            terminal.push(terminal[index].map(Enclosure::negate));
        }
        let a = axis.index();
        let viscous_scale = twice_viscosity.multiply(self.scale)?;
        Ok(self.outputs.iter().enumerate().map(move |(index, &raw)| {
            let [wave, ratio] = &self.leray[index];
            let dot = |coefficients: &[Enclosure; 3], row: &[Enclosure; 3]| {
                coefficients
                    .iter()
                    .zip(row)
                    .try_fold(Enclosure::ZERO, |sum, (&w, &x)| sum.sum(w.multiply(x)?))
            };
            let mut pressure = Enclosure::ZERO;
            for &(p, q) in &self.pairs[index] {
                pressure =
                    pressure.sum(dot(wave, &terminal[p])?.multiply(dot(ratio, &terminal[q])?)?)?;
            }
            let viscous = if index < input_count {
                viscous_scale
                    .multiply(wave[a])?
                    .multiply(terminal[index][a])?
            } else {
                Enclosure::ZERO
            };
            Ok(TerminalNormalRow {
                raw,
                frequency: self.frequencies[index],
                viscous,
                pressure,
            })
        }))
    }
}

/// Exact elapsed-time monomial coefficients of one positive archive mode.
#[cfg(test)]
#[derive(Clone, Copy)]
pub(in crate::cartesian::stokes3::certificate) struct ArchivedNormalMode {
    pub(in crate::cartesian::stokes3::certificate) raw: [i32; 3],
    pub(in crate::cartesian::stokes3::certificate) coefficients: [[ExactRational3; 3]; 3],
}

/// The second slab's terminal amplitudes on the original order-three lattice.
#[cfg(test)]
pub(in crate::cartesian::stokes3::certificate) struct ArchivedSecondSlab<'p> {
    problem: &'p super::TerminalProblem3,
    frame: Frame,
    terminal: Vec<[Enclosure; 3]>,
}

#[cfg(test)]
fn archived_amplitude(
    [constant, linear, quadratic]: [ExactRational3; 3],
    duration: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let constant = CertificateRational::exact(constant);
    let linear = CertificateRational::exact(linear);
    let quadratic = CertificateRational::exact(quadratic);
    Ok(quadratic
        .multiply(duration)?
        .add(&linear)?
        .multiply(duration)?
        .add(&constant)?)
}

#[cfg(test)]
impl<'p> ArchivedSecondSlab<'p> {
    pub(in crate::cartesian::stokes3::certificate) fn new(
        problem: &'p super::TerminalProblem3,
        duration: ExactRational3,
        rows: &[ArchivedNormalMode; 31],
    ) -> Result<Self, CertificateRefusal> {
        let time = problem.time();
        if (time.numerator(), time.denominator()) != (1, 16)
            || (duration.numerator(), duration.denominator()) != (1, 32)
        {
            return Err(CertificateRefusal::TimeMismatch);
        }
        let order = 3;
        let modes = reference_modes(order)?;
        if !modes.iter().copied().eq(rows.iter().map(|row| row.raw)) {
            return Err(CertificateRefusal::ReferenceShape);
        }
        let (matrix, _, _) = super::super::support::descriptor(problem, order)?;
        let frequencies = FrequencyFrame::new(
            &modes,
            reference_modes(2 * order)?,
            problem.lengths(),
            &matrix,
        )?;
        let duration = CertificateRational::exact(duration);
        let mut terminal = Vec::with_capacity(rows.len());
        for (index, row) in rows.iter().enumerate() {
            let wave = integer_wave(frequencies.axes, frequencies.frequencies[index])?;
            let mut divergence = CertificateRational::zero();
            let mut endpoint = [Enclosure::ZERO; 3];
            for (axis, slot) in endpoint.iter_mut().enumerate() {
                let amplitude = archived_amplitude(
                    row.coefficients.map(|coefficient| coefficient[axis]),
                    &duration,
                )?;
                divergence = divergence
                    .add(&amplitude.multiply(&CertificateRational::new(wave[axis], 1)?)?)?;
                *slot = Enclosure::from_rational(&amplitude)?;
            }
            // The shared ordered-pair catalogue omits parallel pairs.
            if !divergence.is_zero() {
                return Err(CertificateRefusal::Divergence { mode: index });
            }
            terminal.push(endpoint);
        }
        let frame = frequencies.physical(&CertificateRational::exact(problem.viscosity()), None)?;
        Ok(Self {
            problem,
            frame,
            terminal,
        })
    }

    pub(in crate::cartesian::stokes3::certificate) fn normal_rows(
        &self,
        axis: crate::cartesian::Axis3,
    ) -> Result<
        impl Iterator<Item = Result<TerminalNormalRow, CertificateRefusal>> + '_,
        CertificateRefusal,
    > {
        let twice_viscosity =
            Enclosure::from_rational(&CertificateRational::exact(self.problem.viscosity()))?
                .shifted(1)?;
        self.frame
            .normal_rows(axis, twice_viscosity, self.terminal.clone())
    }
}

#[cfg(test)]
pub(in crate::cartesian::stokes3::certificate) struct DegreeTwoCaps {
    pub(in crate::cartesian::stokes3::certificate) mass: [CertificateRational; 4],
    pub(in crate::cartesian::stokes3::certificate) first_moment: [CertificateRational; 4],
    pub(in crate::cartesian::stokes3::certificate) defect: [CertificateRational; POWERS],
}

/// Phase-free normal amplitudes at one positive nonzero raw-lattice output.
#[cfg(test)]
pub(in crate::cartesian::stokes3::certificate) struct TerminalNormalRow {
    pub(in crate::cartesian::stokes3::certificate) raw: [i32; 3],
    pub(in crate::cartesian::stokes3::certificate) frequency: [i64; 3],
    /// `2 nu kappa_a b_a` with the native `-i b` velocity convention.
    pub(in crate::cartesian::stokes3::certificate) viscous: Enclosure,
    pub(in crate::cartesian::stokes3::certificate) pressure: Enclosure,
}

#[cfg(test)]
mod tests;
