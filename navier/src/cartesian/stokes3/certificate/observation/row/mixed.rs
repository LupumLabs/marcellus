//! Optional six-mode composition of the frozen normal heat row.
//!
//! The same error input sees all six signed projected shifts. Keep their
//! sum before taking its supremum and pay the infinite input complement
//! with a restricted complete output first moment.

use super::super::super::reference::{MixedReferenceCell, MixedReferenceCells};
use super::heat::{decay_at, lag_at, lag_word, row_word};
use super::kernel::{self, HeatRows};
use super::{
    CertificateRational, CertificateRefusal, Dyadic, Enclosure, Frame, ONE, ReferenceCurve,
    RowPlan, sum, times,
};
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

const INPUT_CUTOFF: i128 = 20;
const MAX_INPUTS: usize = 2_048;
const MAX_BOX_POINTS: usize = 500_000;
const MAX_TERMS: usize = 2_000_000;
const MAX_AMPLITUDE_WORK: usize = 16_384;
const RADIUS_BITS: u32 = 32;
const RADIUS_ONE: i128 = 1 << RADIUS_BITS;

type Frequency = [i64; 3];
type RestrictedRows = [[i128; HeatRows::COUNT]; 3];

#[derive(Clone, Copy)]
struct Input {
    physical: Frequency,
    inverse_weight: i128,
}

struct Output {
    physical: Frequency,
    word: Option<(i128, u8)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Shift {
    upper: Dyadic,
    bin: u8,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Rows {
    columns: Vec<[Shift; 6]>,
    restricted: Vec<[Dyadic; HeatRows::COUNT]>,
    weights: [Dyadic; 3],
    cells: Vec<MixedReferenceCell>,
    trace: Trace,
}

#[derive(Clone)]
struct Trace(Arc<[[Enclosure; 3]]>);

impl PartialEq for Trace {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Trace {}

impl fmt::Debug for Rows {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MixedRows")
            .field("inputs", &self.columns.len())
            .field("cells", &self.cells.len())
            .finish()
    }
}

pub(super) struct Collector {
    inputs: Vec<Input>,
    outputs: Vec<Output>,
    thresholds: [i128; 3],
    restricted: RestrictedRows,
    reference: MixedReferenceCells,
    trace: Trace,
    period: i64,
    pi: [i128; 2],
}

pub(super) fn optional<T>(
    result: Result<T, CertificateRefusal>,
) -> Result<Option<T>, CertificateRefusal> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(CertificateRefusal::Capacity | CertificateRefusal::OperandWidth) => Ok(None),
        Err(refusal) => Err(refusal),
    }
}

fn reserve<T>(count: usize) -> Result<Vec<T>, CertificateRefusal> {
    let mut out = Vec::new();
    out.try_reserve_exact(count)
        .map_err(|_| CertificateRefusal::Capacity)?;
    Ok(out)
}

fn lower_radius(period: i64, pi_lo: i128, root: i128) -> i128 {
    let denominator = i128::from(period) * ONE;
    2 * pi_lo * root / denominator
}

/// The positive physical representative and its already-computed input root.
fn mixed_input_root(frame: &Frame, pi_lo: i128, j: Frequency) -> Option<i128> {
    let [x, y, z] = j;
    let positive = x > 0 || (x == 0 && (y > 0 || (y == 0 && z > 0)));
    if !positive || !kernel::on_lattice(frame, j) {
        return None;
    }
    let norm = kernel::squared(kernel::frequency(frame, j));
    let root = kernel::root_floor(norm << 64);
    if lower_radius(frame.period, pi_lo, root) >= INPUT_CUTOFF * RADIUS_ONE {
        return None;
    }
    Some(root)
}

/// A lower and upper Q32 radius and the existing lower-radius heat bin.
/// Under the checked frame root < 2^53 and the radius upper is < 2^56.
fn geometry(period: i64, pi: [i128; 2], norm: i128, root: i128) -> (i128, i128, usize) {
    let denominator = i128::from(period) * ONE;
    let lower = lower_radius(period, pi[0], root);
    let upper_root = root + i128::from(root * root < norm << 64);
    let upper = kernel::ceil_div(2 * pi[1] * upper_root, denominator);
    let bin = (lower / (HeatRows::WIDTH * RADIUS_ONE)).min(HeatRows::COUNT as i128 - 1) as usize;
    (lower, upper, bin)
}

#[allow(clippy::manual_is_multiple_of)] // Keep the extracted remainder explicit.
fn shifted(input: Frequency, shifts: [Frequency; 3], index: usize) -> Frequency {
    let sign = if index % 2 == 0 { 1 } else { -1 };
    let [x, y, z] = input;
    let [a, b, c] = shifts[index / 2];
    // Checked frame box coordinates are bounded by 2^12 and shifts by i32.
    [x + sign * a, y + sign * b, z + sign * c]
}

fn nonzero([x, y, z]: Frequency) -> bool {
    x != 0 || y != 0 || z != 0
}

fn in_box(j: Frequency, half: Frequency) -> bool {
    let [x, y, z] = j;
    let [n0, n1, n2] = half;
    -n0 <= x && x <= n0 && -n1 <= y && y <= n1 && -n2 <= z && z <= n2
}

fn append_input(
    frame: &Frame,
    pi_lo: i128,
    shifts: [Frequency; 3],
    j: Frequency,
    inputs: &mut Vec<Input>,
    outputs: &mut Vec<Output>,
) -> bool {
    let Some(root) = mixed_input_root(frame, pi_lo, j) else {
        return true;
    };
    if inputs.len() == MAX_INPUTS {
        return false;
    }
    inputs.push(Input {
        physical: j,
        inverse_weight: kernel::weight_from_root(root, frame.period, frame.decay),
    });
    let mut index = 0;
    let mut fits = true;
    while index < 6 && fits {
        let l = shifted(j, shifts, index);
        if nonzero(l) {
            fits = in_box(l, frame.half);
            if fits {
                outputs.push(Output {
                    physical: l,
                    word: None,
                });
            }
        }
        index += 1;
    }
    fits
}

fn scan_inputs(
    frame: &Frame,
    pi_lo: i128,
    shifts: [Frequency; 3],
    inputs: &mut Vec<Input>,
    outputs: &mut Vec<Output>,
) -> bool {
    let [n0, n1, n2] = frame.half;
    let first_y = -n1;
    let first_z = -n2;
    let mut x = 0;
    let mut y = first_y;
    let mut z = first_z;
    let mut fits = true;
    while x <= n0 && fits {
        fits = append_input(frame, pi_lo, shifts, [x, y, z], inputs, outputs);
        if fits {
            if z < n2 {
                z += 1;
            } else if y < n1 {
                z = first_z;
                y += 1;
            } else {
                z = first_z;
                y = first_y;
                x += 1;
            }
        }
    }
    fits
}

/// Read the stored product word for one nonzero mixed output.
fn lookup_output(
    outputs: &[Output],
    physical: Frequency,
) -> Result<(i128, u8), CertificateRefusal> {
    let index = outputs
        .binary_search_by_key(&physical, |out| out.physical)
        .map_err(|_| CertificateRefusal::ReferenceMismatch)?;
    outputs[index]
        .word
        .ok_or(CertificateRefusal::ReferenceMismatch)
}

/// Upper Q48 first moment at an upper Q32 radius.
fn first_moment(row: i128, q_hi: i128) -> i128 {
    kernel::ceil_div(row * q_hi, RADIUS_ONE)
}

fn update_restricted(
    bins: &mut [i128; HeatRows::COUNT],
    threshold: i128,
    q_hi: i128,
    bin: usize,
    first: i128,
) {
    // Any possibly eligible finite output is counted in the restriction.
    if (q_hi << 16) >= threshold {
        bins[bin] = bins[bin].max(first);
    }
}

fn include_output(outputs: &mut [Output], physical: Frequency, raw: i128, q_hi: i128, bin: usize) {
    if let Ok(index) = outputs.binary_search_by_key(&physical, |out| out.physical) {
        outputs[index].word = Some((first_moment(raw, q_hi), bin as u8));
    }
}

impl Collector {
    pub(super) fn new(
        curve: &ReferenceCurve,
        frame: &Frame,
        plan: &RowPlan,
        pi: [i128; 2],
    ) -> Result<Option<Self>, CertificateRefusal> {
        if plan
            .cutoff()
            .compare(&CertificateRational::new(INPUT_CUTOFF, 1)?)?
            != Ordering::Greater
            || frame
                .half
                .iter()
                .map(|&n| (2 * n + 1) as u64)
                .product::<u64>()
                > MAX_BOX_POINTS as u64
            || curve
                .cells()
                .checked_mul(curve.modes().len())
                .is_none_or(|work| work > MAX_AMPLITUDE_WORK)
        {
            return Ok(None);
        }
        kernel::check(frame)?;
        // The frame uses the same bound for arithmetic on every input here.
        if pi[0] <= 0 || pi[0] > pi[1] || pi[1] >= 4 * ONE {
            return Ok(None);
        }
        let reference = curve.mixed_reference_cells()?;
        let [a, b, c] = reference.factors;
        let q48_upper = |r: Dyadic| -> Result<i128, CertificateRefusal> {
            Ok(super::fixed(&r.to_rational()?)?[1])
        };
        let thresholds = [q48_upper(a[1])?, q48_upper(b[1])?, q48_upper(c[1])?]
            .map(|r| (INPUT_CUTOFF * ONE - r).max(0));
        let mut inputs = reserve(MAX_INPUTS)?;
        let mut outputs = reserve(MAX_INPUTS * 6)?;
        if !scan_inputs(frame, pi[0], reference.shifts, &mut inputs, &mut outputs) {
            return Ok(None);
        }
        outputs.sort_unstable_by_key(|out| out.physical);
        outputs.dedup_by_key(|out| out.physical);
        Ok(Some(Self {
            inputs,
            outputs,
            thresholds,
            restricted: [[0; HeatRows::COUNT]; 3],
            reference,
            trace: Trace(Arc::clone(curve.terminal_node())),
            period: frame.period,
            pi,
        }))
    }

    pub(super) fn include(
        &mut self,
        physical: Frequency,
        norm: i128,
        root: i128,
        raw: i128,
        weighted: i128,
    ) {
        let (_, q_hi, bin) = geometry(self.period, self.pi, norm, root);
        // Q48 row words are below 2^62 and Q32 q below 2^56.
        let first = first_moment(weighted, q_hi);
        for (&threshold, bins) in self.thresholds.iter().zip(&mut self.restricted) {
            update_restricted(bins, threshold, q_hi, bin, first);
        }
        include_output(&mut self.outputs, physical, raw, q_hi, bin);
    }

    pub(super) fn finish(self) -> Result<Rows, CertificateRefusal> {
        if self.outputs.iter().any(|out| out.word.is_none()) {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        let mut columns = reserve(self.inputs.len())?;
        for input in self.inputs {
            let mut column = [Shift {
                upper: Dyadic::ZERO,
                bin: 0,
            }; 6];
            let inverse = row_word(input.inverse_weight)?;
            for (index, part) in column.iter_mut().enumerate() {
                let l = shifted(input.physical, self.reference.shifts, index);
                if l == [0; 3] {
                    continue;
                }
                let (word, bin) = lookup_output(&self.outputs, l)?;
                *part = Shift {
                    upper: times(inverse, row_word(word)?)?,
                    bin,
                };
            }
            columns.push(column);
        }
        let mut restricted = reserve(3)?;
        for row in self.restricted {
            let mut bounds = [Dyadic::ZERO; HeatRows::COUNT];
            for (slot, word) in bounds.iter_mut().zip(row) {
                *slot = row_word(word)?;
            }
            restricted.push(bounds);
        }
        Ok(Rows {
            columns,
            restricted,
            weights: self.reference.factors.map(|[weight, _]| weight),
            cells: self.reference.cells,
            trace: self.trace,
        })
    }
}

/// Damping for a single paid step and a complete unweighted tail first moment.
pub(super) struct Step {
    pub damping: [Dyadic; HeatRows::COUNT],
    pub tail: [Dyadic; 2],
}

impl Step {
    pub(super) fn new(
        nu: Enclosure,
        terminal: &CertificateRational,
        end: &CertificateRational,
        tail: [Dyadic; 2],
        tail_rate: Dyadic,
    ) -> Result<Self, CertificateRefusal> {
        let lag = Enclosure::from_rational(&lag_at(terminal, end)?)?.lower();
        let a = lag_word(nu, lag)?;
        let mut damping = [Dyadic::ZERO; HeatRows::COUNT];
        for (i, decay) in damping.iter_mut().enumerate() {
            *decay = row_word(kernel::bin_decay(a, i))?;
        }
        let decay = decay_at(tail_rate, lag)?;
        Ok(Self {
            damping,
            tail: [times(tail[0], decay)?, times(tail[1], decay)?],
        })
    }
}

impl Rows {
    pub(super) fn terminal_lineage(&self) -> &Arc<[[Enclosure; 3]]> {
        &self.trace.0
    }

    /// The signed column evaluations are capped separately from the row scan.
    pub(super) fn fits(&self, steps: usize) -> bool {
        self.columns
            .len()
            .checked_mul(6)
            .and_then(|per_step| per_step.checked_mul(steps))
            .is_some_and(|work| work <= MAX_TERMS)
    }

    /// The complete mixed term, divided by the scalar error allowance R.
    /// Use only the two remaining-reference moments and one complete
    /// selected first moment on both finite and infinite input sets.
    pub(super) fn coefficient(
        &self,
        cell: usize,
        step: &Step,
        [plain, first]: [Dyadic; 2],
    ) -> Result<Dyadic, CertificateRefusal> {
        let cell = self
            .cells
            .get(cell)
            .ok_or(CertificateRefusal::ReferenceMismatch)?;
        let mut finite = Dyadic::ZERO;
        for column in &self.columns {
            let mut total = Dyadic::ZERO;
            for (i, part) in column.iter().enumerate() {
                let damped = times(part.upper, step.damping[usize::from(part.bin)])?;
                total = sum(total, times(damped, cell.selected[i / 2])?)?;
            }
            finite = finite.max(total);
        }
        let mut infinite = Dyadic::ZERO;
        for ((restricted, &weight), &amplitude) in self
            .restricted
            .iter()
            .zip(&self.weights)
            .zip(&cell.selected)
        {
            let mut bound = step.tail[1];
            for (&row, &decay) in restricted.iter().zip(&step.damping) {
                bound = bound.max(times(row, decay)?);
            }
            let paired = Enclosure::point(times(weight, amplitude)?)
                .shifted(1)?
                .upper();
            infinite = sum(infinite, times(paired, bound)?)?;
        }
        let remaining = sum(times(cell.rest[0], first)?, times(cell.rest[1], plain)?)?;
        sum(remaining, finite.max(infinite))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::super::tests::{problem, r};
    use super::*;
    use crate::cartesian::{
        Axis3, PatchOrientation3, PeriodicPatch3, REFERENCE_SCHEMA, RationalTurn3, ReferenceData,
        SupportLattice, TurnSpan3, check_reference_cells, reference_modes,
    };

    #[test]
    fn shifted_lookup_uses_the_exact_signed_key_and_requires_its_word() {
        let outputs = [
            Output {
                physical: [-1, 2, 0],
                word: Some((17, 1)),
            },
            Output {
                physical: [0, 0, -1],
                word: Some((21, 2)),
            },
            Output {
                physical: [1, -2, 0],
                word: None,
            },
        ];
        assert_eq!(lookup_output(&outputs, [-1, 2, 0]), Ok((17, 1)));
        assert_eq!(lookup_output(&outputs, [0, 0, -1]), Ok((21, 2)));
        for absent_or_unfilled in [[-1, 1, 0], [0, 0, 0], [1, -2, 0], [2, 0, 0]] {
            assert_eq!(
                lookup_output(&outputs, absent_or_unfilled),
                Err(CertificateRefusal::ReferenceMismatch)
            );
        }
    }

    #[test]
    fn mixed_work_limits_cover_the_exact_product_and_optional_refusals() {
        let shift = Shift {
            upper: Dyadic::ZERO,
            bin: 0,
        };
        let rows = Rows {
            columns: vec![[shift; 6]; MAX_INPUTS],
            restricted: Vec::new(),
            weights: [Dyadic::ZERO; 3],
            cells: Vec::new(),
            trace: Trace(Arc::from([])),
        };
        let limit = MAX_TERMS / (6 * MAX_INPUTS);
        assert!(rows.fits(limit));
        assert!(!rows.fits(limit + 1));
        assert!(!rows.fits(usize::MAX));
        assert_eq!(optional::<()>(Err(CertificateRefusal::Capacity)), Ok(None));
        assert_eq!(
            optional::<()>(Err(CertificateRefusal::OperandWidth)),
            Ok(None)
        );
        assert_eq!(
            optional::<()>(Err(CertificateRefusal::ReferenceMismatch)),
            Err(CertificateRefusal::ReferenceMismatch)
        );
    }

    #[test]
    fn mixed_lineage_distinguishes_equal_terminal_words_and_retains_curve_clones() {
        let problem = problem();
        let modes = reference_modes(1).unwrap();
        let zero = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
        let node: Vec<_> = modes
            .iter()
            .map(|mode| {
                let index = mode.iter().position(|&x| x == 1).unwrap();
                problem.modes()[index]
                    .sine()
                    .velocity()
                    .map(|x| CertificateRational::exact(x).half().unwrap())
            })
            .collect();
        let data = ReferenceData {
            schema: REFERENCE_SCHEMA.into(),
            order: 1,
            cells: 1,
            time_degree: 3,
            time: CertificateRational::exact(problem.time()),
            viscosity: CertificateRational::exact(problem.viscosity()),
            analytic_radius: r(1, 10),
            modes,
            nodes: vec![node.clone(), node],
            slopes: vec![zero.clone(), zero],
            digest: [0; 32],
        };
        let support = SupportLattice::new(&problem, 1).unwrap();
        let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
        let independently_admitted = ReferenceCurve::new(&problem, &support, &data).unwrap();
        let checked = check_reference_cells(&curve, &[(r(100, 1), r(100, 1))]).unwrap();
        assert!(checked.same_trace(curve.clone().terminal_node()));
        assert_eq!(curve, independently_admitted);
        assert!(!checked.same_trace(independently_admitted.terminal_node()));

        // Ordinary heat needs only a small two-order defect box here. The
        // mixed input cutoff is larger, so opting in must preserve that row.
        let zero_turn = RationalTurn3::new(0, 1).unwrap();
        let patch = super::super::SharpSurface3::new(
            &problem,
            PeriodicPatch3::new(
                Axis3::X,
                PatchOrientation3::Positive,
                zero_turn,
                [zero_turn; 2],
                [TurnSpan3::full(); 2],
            ),
        )
        .unwrap();
        let best_small_plan = RowPlan::new(&problem, r(20, 1)).unwrap();
        let plain = super::super::RowSupCertificate::certify_with_heat(
            &problem,
            &patch,
            &curve,
            &best_small_plan,
        )
        .unwrap();
        assert!(plain.heat.is_some());
        let opted_in = super::super::RowSupCertificate::certify_with_mixed_heat(
            &problem,
            &patch,
            &curve,
            &best_small_plan,
        )
        .unwrap();
        assert_eq!(plain, opted_in);
    }
}
