//! Continuous stored-node slabs with exact normalized residual charges.

use super::{
    CellGuardBudget, CellGuardConclusion, CellGuardError, CellGuardField, guard_below, guard_finite,
};
use crate::{
    binary64::Finite,
    reference::{
        Register,
        duration::Duration,
        history::{AmountRadius, ElapsedTime, HistoryError},
        observation::Threshold,
        operations::FiniteBinary64,
        signed::Capacity,
        transport::periodic::Periodic,
        triple::{self, Row, Term},
    },
};

#[cfg(test)]
mod tests;

pub const MAX_POLYGON_SLABS: usize = 8;

/// Stored duration and immutable endpoint for a prospective slab.
/// Checking admits positive duration and the source's cell count. The start
/// is the source or the preceding slab's endpoint.
#[derive(Debug, Clone, Copy)]
pub struct PolygonSlab<'a> {
    duration: Duration,
    endpoint: &'a [FiniteBinary64],
}

impl<'a> PolygonSlab<'a> {
    pub fn new(duration: Duration, endpoint: &'a [FiniteBinary64]) -> Self {
        Self { duration, endpoint }
    }

    pub fn duration(&self) -> Duration {
        self.duration
    }
    pub fn endpoint(&self) -> &[FiniteBinary64] {
        self.endpoint
    }
}

/// A credit reserves one attempted path check, at most eight 64-cell slabs.
#[derive(Debug, PartialEq, Eq)]
pub struct PolygonBudget {
    remaining: usize,
}

impl PolygonBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }
    pub fn remaining(&self) -> usize {
        self.remaining
    }
    fn charge(&mut self) -> Result<(), PolygonError> {
        if self.remaining == 0 {
            return Err(PolygonError::Exhausted);
        }
        self.remaining -= 1;
        Ok(())
    }
}

/// One credit reserves bounded analysis capture and its terminal receipt conversion.
#[derive(Debug, PartialEq, Eq)]
pub struct PolygonCaptureBudget {
    remaining: usize,
}

impl PolygonCaptureBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    fn charge(&mut self) -> Result<(), PolygonCaptureError> {
        if self.remaining == 0 {
            return Err(PolygonCaptureError::Exhausted);
        }
        self.remaining -= 1;
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PolygonCaptureError {
    #[error("polygon capture credit exhausted")]
    Exhausted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PolygonEndpoint {
    Start,
    Finish,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PolygonError {
    #[error("polygon check credit exhausted")]
    Exhausted,
    #[error("polygon requires 1..={MAX_POLYGON_SLABS} slabs, received {actual}")]
    SlabCount { actual: usize },
    #[error("polygon slab {slab} has {actual} cells, expected {expected}")]
    CellCount {
        slab: usize,
        actual: usize,
        expected: usize,
    },
    #[error("polygon slab {slab} has zero duration")]
    ZeroDuration { slab: usize },
    #[error("polygon slab {slab} {endpoint:?} residual at cell {cell}: {error}")]
    Residual {
        slab: usize,
        endpoint: PolygonEndpoint,
        cell: usize,
        #[source]
        error: triple::Error,
    },
    #[error("polygon history at slab {slab}: {error}")]
    History {
        slab: usize,
        #[source]
        error: HistoryError,
    },
}

/// Exact slab charges and inherited radii for one immutable source and path.
///
/// Source-family association is a caller premise. This report carries no event
/// manifest, numerical candidate or installation authority.
///
/// ```compile_fail
/// use navier::reference::{history::AmountRadius, duration::Duration,
///     operations::FiniteBinary64, transport::periodic::{Periodic,
///     audit::polygon::{PolygonSlab, PolygonBudget}}};
/// fn replace(source: &[FiniteBinary64], nodes: &mut [FiniteBinary64],
///     inherited: &AmountRadius, duration: Duration) {
///     let zero = FiniteBinary64::ZERO;
///     let model = Periodic::new(source, zero, zero).unwrap();
///     let slabs = [PolygonSlab::new(duration, nodes)];
///     let checked = model.polygon(&slabs, inherited, &mut PolygonBudget::new(1)).unwrap();
///     nodes[0] = zero;
///     let _ = checked.total_radius();
/// }
/// ```
#[derive(Debug)]
pub struct PolygonBound<'s, 'p, 'r> {
    source: &'s [FiniteBinary64],
    rates: [u64; 2],
    slabs: &'p [PolygonSlab<'p>],
    inherited: &'r AmountRadius,
    charges: [Register<132>; MAX_POLYGON_SLABS],
    radii: [AmountRadius; MAX_POLYGON_SLABS],
    cuts: [ElapsedTime; MAX_POLYGON_SLABS],
}

#[derive(Debug, Clone, Copy)]
struct OwnedPolygonSlab {
    duration: Duration,
    endpoint: [FiniteBinary64; 64],
}

struct OwnedPolygonGeometry {
    source: [FiniteBinary64; 64],
    cells: usize,
    rates: [u64; 2],
    slabs: [OwnedPolygonSlab; MAX_POLYGON_SLABS],
    count: usize,
    inherited: AmountRadius,
}

/// The captured analysis retains no borrow or installation authority.
#[derive(Debug)]
pub(crate) struct OwnedPolygonBound {
    source: [FiniteBinary64; 64],
    cells: usize,
    rates: [u64; 2],
    slabs: [OwnedPolygonSlab; MAX_POLYGON_SLABS],
    count: usize,
    inherited: AmountRadius,
    charges: [Register<132>; MAX_POLYGON_SLABS],
    radii: [AmountRadius; MAX_POLYGON_SLABS],
    cuts: [ElapsedTime; MAX_POLYGON_SLABS],
}

impl OwnedPolygonBound {
    pub(crate) fn source(&self) -> &[FiniteBinary64] {
        &self.source[..self.cells]
    }

    pub(crate) fn rate_bits(&self) -> [u64; 2] {
        self.rates
    }

    pub(crate) fn inherited(&self) -> &AmountRadius {
        &self.inherited
    }

    pub(crate) fn slab_count(&self) -> usize {
        self.count
    }

    pub(crate) fn slab_duration(&self, slab: usize) -> Option<Duration> {
        if slab >= self.count {
            None
        } else {
            Some(self.slabs[slab].duration)
        }
    }

    pub(crate) fn slab_endpoint(&self, slab: usize) -> Option<&[FiniteBinary64]> {
        if slab >= self.count {
            None
        } else {
            Some(&self.slabs[slab].endpoint[..self.cells])
        }
    }

    pub(crate) fn slab_charge(&self, slab: usize) -> Option<&Register<132>> {
        if slab >= self.count {
            None
        } else {
            Some(&self.charges[slab])
        }
    }

    pub(crate) fn slab_radius(&self, slab: usize) -> Option<&AmountRadius> {
        if slab >= self.count {
            None
        } else {
            Some(&self.radii[slab])
        }
    }

    pub(crate) fn slab_cut(&self, slab: usize) -> Option<&ElapsedTime> {
        if slab >= self.count {
            None
        } else {
            Some(&self.cuts[slab])
        }
    }

    pub(crate) fn check_cell_guard(
        &self,
        cell: usize,
        threshold: Threshold,
        budget: &mut CellGuardBudget,
    ) -> Result<Option<usize>, CellGuardError> {
        budget.charge()?;
        self.cell_guard_decision(cell, threshold)
    }

    fn cell_guard_decision(
        &self,
        cell: usize,
        threshold: Threshold,
    ) -> Result<Option<usize>, CellGuardError> {
        let source = self.source();
        if cell >= source.len() {
            return Err(CellGuardError::Cell {
                cell,
                cells: source.len(),
            });
        }
        let threshold_value = guard_finite(threshold.to_bits(), CellGuardField::Threshold, cell)?;
        self.cell_guard_from(0, source[cell], cell, threshold_value)
    }

    // The checked path bounds this traversal to eight slabs.
    fn cell_guard_from(
        &self,
        slab: usize,
        first: FiniteBinary64,
        cell: usize,
        threshold: Finite,
    ) -> Result<Option<usize>, CellGuardError> {
        if slab >= self.count {
            return Ok(None);
        }
        let last = &self.slabs[slab].endpoint[..self.cells];
        if slab_cell_below(first, last, &self.radii, slab, cell, threshold)? {
            self.cell_guard_from(slab + 1, last[cell], cell, threshold)
        } else {
            Ok(Some(slab))
        }
    }
}

impl<'s, 'p, 'r> PolygonBound<'s, 'p, 'r> {
    pub fn source(&self) -> &[FiniteBinary64] {
        self.source
    }
    pub fn rate_bits(&self) -> [u64; 2] {
        self.rates
    }
    pub fn slabs(&self) -> &[PolygonSlab<'p>] {
        self.slabs
    }
    pub fn inherited(&self) -> &AmountRadius {
        self.inherited
    }
    pub fn elapsed(&self) -> &ElapsedTime {
        &self.cuts[self.slabs.len() - 1]
    }
    pub fn total_radius(&self) -> &AmountRadius {
        &self.radii[self.slabs.len() - 1]
    }

    /// Local slab charge in moles, in units of `2^-4297`.
    pub fn slab_charge(&self, slab: usize) -> Option<&Register<132>> {
        if slab >= self.slabs.len() {
            None
        } else {
            Some(&self.charges[slab])
        }
    }
    pub fn slab_radius(&self, slab: usize) -> Option<&AmountRadius> {
        if slab >= self.slabs.len() {
            None
        } else {
            Some(&self.radii[slab])
        }
    }
    pub fn slab_cut(&self, slab: usize) -> Option<&ElapsedTime> {
        if slab >= self.slabs.len() {
            None
        } else {
            Some(&self.cuts[slab])
        }
    }

    /// Captures checked values after reserving one bounded-copy credit.
    pub(crate) fn capture(
        &self,
        budget: &mut PolygonCaptureBudget,
    ) -> Result<OwnedPolygonBound, PolygonCaptureError> {
        budget.charge()?;
        let geometry = self.capture_geometry();
        let mut captured = OwnedPolygonBound {
            source: geometry.source,
            cells: geometry.cells,
            rates: geometry.rates,
            slabs: geometry.slabs,
            count: geometry.count,
            inherited: geometry.inherited,
            charges: [const { Register::ZERO }; MAX_POLYGON_SLABS],
            radii: [const { AmountRadius::ZERO }; MAX_POLYGON_SLABS],
            cuts: [const { ElapsedTime::ZERO }; MAX_POLYGON_SLABS],
        };
        capture_polygon_history(&self.charges, &self.radii, &self.cuts, 0, &mut captured);
        Ok(captured)
    }

    fn capture_geometry(&self) -> OwnedPolygonGeometry {
        let cells = self.source().len();
        let count = self.slabs().len();
        let mut source = [FiniteBinary64::ZERO; 64];
        // Admission guarantees a first duration; inactive slots are never exposed.
        let mut slabs = [OwnedPolygonSlab {
            duration: self.slabs()[0].duration(),
            endpoint: [FiniteBinary64::ZERO; 64],
        }; MAX_POLYGON_SLABS];
        capture_finite_prefix(self.source(), 0, &mut source);
        capture_polygon_slabs(self, 0, &mut slabs);
        OwnedPolygonGeometry {
            source,
            cells,
            rates: self.rate_bits(),
            slabs,
            count,
            inherited: self.inherited().clone(),
        }
    }

    /// Reserves one whole-path cell check and retains its debit on refusal.
    pub fn check_cell_guard<'b>(
        &'b self,
        cell: usize,
        threshold: Threshold,
        budget: &mut CellGuardBudget,
    ) -> Result<PolygonCellGuard<'b, 's, 'p, 'r>, CellGuardError> {
        budget.charge()?;
        let unresolved = self.cell_guard_decision(cell, threshold)?;
        Ok(PolygonCellGuard {
            bound: self,
            cell,
            threshold,
            unresolved,
            conclusion: if unresolved.is_none() {
                CellGuardConclusion::StrictlyBelow
            } else {
                CellGuardConclusion::Unresolved
            },
        })
    }

    fn cell_guard_decision(
        &self,
        cell: usize,
        threshold: Threshold,
    ) -> Result<Option<usize>, CellGuardError> {
        if cell >= self.source.len() {
            return Err(CellGuardError::Cell {
                cell,
                cells: self.source.len(),
            });
        }
        let threshold_value = guard_finite(threshold.to_bits(), CellGuardField::Threshold, cell)?;
        self.cell_guard_from(0, self.source[cell], cell, threshold_value)
    }

    // The checked path bounds this traversal to eight slabs.
    fn cell_guard_from(
        &self,
        slab: usize,
        first: FiniteBinary64,
        cell: usize,
        threshold: Finite,
    ) -> Result<Option<usize>, CellGuardError> {
        if slab >= self.slabs.len() {
            return Ok(None);
        }
        let last = self.slabs[slab].endpoint;
        if slab_cell_below(first, last, &self.radii, slab, cell, threshold)? {
            self.cell_guard_from(slab + 1, last[cell], cell, threshold)
        } else {
            Ok(Some(slab))
        }
    }
}

// Successful construction bounds every original prefix to at most 64 cells.
fn capture_finite_prefix(
    original: &[FiniteBinary64],
    cell: usize,
    captured: &mut [FiniteBinary64; 64],
) {
    if cell >= original.len() {
        return;
    }
    captured[cell] = original[cell];
    capture_finite_prefix(original, cell + 1, captured);
}

fn capture_polygon_slabs(
    bound: &PolygonBound<'_, '_, '_>,
    slab: usize,
    captured: &mut [OwnedPolygonSlab; MAX_POLYGON_SLABS],
) {
    if slab >= bound.slabs().len() {
        return;
    }
    {
        let input = &bound.slabs()[slab];
        let target = &mut captured[slab];
        target.duration = input.duration();
        capture_finite_prefix(input.endpoint(), 0, &mut target.endpoint);
    }
    capture_polygon_slabs(bound, slab + 1, captured);
}

// Admission fixes the storage bound independently of the active slab prefix.
fn capture_polygon_history(
    charges: &[Register<132>; MAX_POLYGON_SLABS],
    radii: &[AmountRadius; MAX_POLYGON_SLABS],
    cuts: &[ElapsedTime; MAX_POLYGON_SLABS],
    slab: usize,
    captured: &mut OwnedPolygonBound,
) {
    if slab >= MAX_POLYGON_SLABS {
        return;
    }
    captured.charges[slab] = charges[slab].clone();
    captured.radii[slab] = radii[slab].clone();
    captured.cuts[slab] = cuts[slab].clone();
    capture_polygon_history(charges, radii, cuts, slab + 1, captured);
}

fn slab_cell_below(
    first: FiniteBinary64,
    last: &[FiniteBinary64],
    radii: &[AmountRadius; MAX_POLYGON_SLABS],
    slab: usize,
    cell: usize,
    threshold: Finite,
) -> Result<bool, CellGuardError> {
    let first_value = guard_finite(first.to_bits(), CellGuardField::Source, cell)?;
    let last_value = guard_finite(last[cell].to_bits(), CellGuardField::Source, cell)?;
    let radius = radii[slab].numerator();
    Ok(endpoints_below(first_value, last_value, radius, threshold)?)
}

/// Both endpoint inequalities are equivalent to the affine maximum.
fn endpoints_below(
    first: Finite,
    last: Finite,
    radius: &Register<132>,
    threshold: Finite,
) -> Result<bool, Capacity> {
    if !guard_below(
        first,
        Finite::ZERO,
        Finite::ZERO.magnitude(),
        radius,
        threshold,
    )? {
        return Ok(false);
    }
    guard_below(
        last,
        Finite::ZERO,
        Finite::ZERO.magnitude(),
        radius,
        threshold,
    )
}

/// A whole-path cell reading borrowing the exact path report it checked.
#[derive(Debug)]
pub struct PolygonCellGuard<'b, 's, 'p, 'r> {
    bound: &'b PolygonBound<'s, 'p, 'r>,
    cell: usize,
    threshold: Threshold,
    conclusion: CellGuardConclusion,
    unresolved: Option<usize>,
}

impl<'b, 's, 'p, 'r> PolygonCellGuard<'b, 's, 'p, 'r> {
    pub fn bound(&self) -> &PolygonBound<'s, 'p, 'r> {
        self.bound
    }
    pub fn cell(&self) -> usize {
        self.cell
    }
    pub fn threshold(&self) -> Threshold {
        self.threshold
    }
    pub fn conclusion(&self) -> CellGuardConclusion {
        self.conclusion
    }
    /// First slab whose enclosure is not strictly separated; no crossing is inferred.
    pub fn unresolved_slab(&self) -> Option<usize> {
        self.unresolved
    }
}

#[derive(Debug, Clone, Copy)]
struct CellWords {
    first: u64,
    last: u64,
    at: [u64; 3],
}

fn residual_terms(cell: CellWords, rates: [u64; 2], duration: u64) -> [Term; 6] {
    let one = 0x3ff0_0000_0000_0000;
    [
        Term {
            factors: [one, one, cell.last],
            subtract: false,
        },
        Term {
            factors: [one, one, cell.first],
            subtract: true,
        },
        Term {
            factors: [duration, rates[0], cell.at[0]],
            subtract: true,
        },
        Term {
            factors: [duration, rates[0], cell.at[1]],
            subtract: false,
        },
        Term {
            factors: [duration, rates[1], cell.at[2]],
            subtract: true,
        },
        Term {
            factors: [duration, rates[1], cell.at[1]],
            subtract: false,
        },
    ]
}

fn add_row(sum: &mut Register<99>, row: &Row<'_>) -> Result<(), Capacity> {
    let mut next = sum.clone();
    if next.overflowing_add(row.numerator()) {
        return Err(Capacity);
    }
    *sum = next;
    Ok(())
}

fn align_charge(sum: &Register<99>) -> Register<132> {
    // Sum of both residual norms / 2 uses 2^-3223, not a truncated division.
    let mut limbs = [0; 132];
    let mut index = 0;
    while index < 132 {
        limbs[index] = sum.shifted_limb(1074, index);
        index += 1;
    }
    Register::from_limbs(limbs)
}

fn accumulate_endpoint(
    first: &[FiniteBinary64],
    last: &[FiniteBinary64],
    rates: [u64; 2],
    duration: Duration,
    slab: usize,
    endpoint: PolygonEndpoint,
    sum: &mut Register<99>,
) -> Result<(), PolygonError> {
    let cells = first.len();
    let at = match endpoint {
        PolygonEndpoint::Start => first,
        PolygonEndpoint::Finish => last,
    };
    let mut cell = 0;
    while cell < cells {
        let previous = if cell == 0 { cells - 1 } else { cell - 1 };
        let next = if cell + 1 == cells { 0 } else { cell + 1 };
        let terms = residual_terms(
            CellWords {
                first: first[cell].to_bits(),
                last: last[cell].to_bits(),
                at: [
                    at[previous].to_bits(),
                    at[cell].to_bits(),
                    at[next].to_bits(),
                ],
            },
            rates,
            duration.to_bits(),
        );
        let row = match triple::evaluate(&terms) {
            Ok(row) => row,
            Err(error) => {
                return Err(PolygonError::Residual {
                    slab,
                    endpoint,
                    cell,
                    error,
                });
            }
        };
        match add_row(sum, &row) {
            Ok(()) => {}
            Err(_) => {
                return Err(PolygonError::Residual {
                    slab,
                    endpoint,
                    cell,
                    error: triple::Error::Capacity,
                });
            }
        }
        cell += 1;
    }
    Ok(())
}

fn slab_charge(
    first: &[FiniteBinary64],
    last: &[FiniteBinary64],
    rates: [u64; 2],
    duration: Duration,
    slab: usize,
) -> Result<Register<132>, PolygonError> {
    let mut sum = Register::ZERO;
    accumulate_endpoint(
        first,
        last,
        rates,
        duration,
        slab,
        PolygonEndpoint::Start,
        &mut sum,
    )?;
    accumulate_endpoint(
        first,
        last,
        rates,
        duration,
        slab,
        PolygonEndpoint::Finish,
        &mut sum,
    )?;
    Ok(align_charge(&sum))
}

/// One complete prefix update; a refusal exposes none of its fields.
struct SlabUpdate {
    charge: Register<132>,
    radius: AmountRadius,
    elapsed: ElapsedTime,
}

fn advance_slab(
    first: &[FiniteBinary64],
    last: &[FiniteBinary64],
    rates: [u64; 2],
    duration: Duration,
    slab: usize,
    radius: &AmountRadius,
    elapsed: &ElapsedTime,
) -> Result<SlabUpdate, PolygonError> {
    let charge = slab_charge(first, last, rates, duration, slab)?;
    let radius = match radius.after_delay(&charge) {
        Ok(next) => next,
        Err(error) => return Err(PolygonError::History { slab, error }),
    };
    let elapsed = match elapsed.after_delay(duration) {
        Ok(next) => next,
        Err(error) => return Err(PolygonError::History { slab, error }),
    };
    Ok(SlabUpdate {
        charge,
        radius,
        elapsed,
    })
}

/// Immutable original inputs for complete slab admission.
struct PolygonInput<'s, 'p, 'r> {
    source: &'s [FiniteBinary64],
    rates: [u64; 2],
    slabs: &'p [PolygonSlab<'p>],
    inherited: &'r AmountRadius,
}

impl PolygonInput<'_, '_, '_> {
    fn check_shape(&self, budget: &mut PolygonBudget) -> Result<(), PolygonError> {
        budget.charge()?;
        self.validate()
    }

    fn validate(&self) -> Result<(), PolygonError> {
        let count = self.slabs.len();
        if count == 0 || count > MAX_POLYGON_SLABS {
            return Err(PolygonError::SlabCount { actual: count });
        }
        self.validate_from(count, 0)
    }

    fn validate_from(&self, count: usize, slab: usize) -> Result<(), PolygonError> {
        if slab >= count {
            return Ok(());
        }
        let last = self.slabs[slab].endpoint;
        let actual = last.len();
        let cells = self.source.len();
        if actual != cells {
            return Err(PolygonError::CellCount {
                slab,
                actual,
                expected: cells,
            });
        }
        if self.slabs[slab].duration.parts().0 == 0 {
            return Err(PolygonError::ZeroDuration { slab });
        }
        self.validate_from(count, slab + 1)
    }

    // Admission bounds this suffix to eight updates and one terminal call.
    fn construct_from(
        &self,
        slab: usize,
        first: &[FiniteBinary64],
        history: &mut PolygonHistory,
    ) -> Result<(), PolygonError> {
        if slab >= self.slabs.len() {
            return Ok(());
        }
        let last = self.slabs[slab].endpoint;
        let duration = self.slabs[slab].duration;
        history.advance(first, last, self.rates, duration, slab)?;
        self.construct_from(slab + 1, last, history)
    }
}

fn capture_input<'s, 'p, 'r>(
    model: &Periodic<'s>,
    slabs: &'p [PolygonSlab<'p>],
    inherited: &'r AmountRadius,
    budget: &mut PolygonBudget,
) -> Result<PolygonInput<'s, 'p, 'r>, PolygonError> {
    let input = PolygonInput {
        source: model.source,
        rates: [model.right_rate.to_bits(), model.left_rate.to_bits()],
        slabs,
        inherited,
    };
    input.check_shape(budget)?;
    Ok(input)
}

/// Scratch prefixes; a refused update is never exposed as a path report.
struct PolygonHistory {
    charges: [Register<132>; MAX_POLYGON_SLABS],
    radii: [AmountRadius; MAX_POLYGON_SLABS],
    cuts: [ElapsedTime; MAX_POLYGON_SLABS],
    radius: AmountRadius,
    elapsed: ElapsedTime,
}

impl PolygonHistory {
    fn new(inherited: &AmountRadius) -> Self {
        Self {
            charges: [const { Register::ZERO }; MAX_POLYGON_SLABS],
            radii: [const { AmountRadius::ZERO }; MAX_POLYGON_SLABS],
            cuts: [const { ElapsedTime::ZERO }; MAX_POLYGON_SLABS],
            radius: inherited.clone(),
            elapsed: ElapsedTime::ZERO,
        }
    }

    fn advance(
        &mut self,
        first: &[FiniteBinary64],
        last: &[FiniteBinary64],
        rates: [u64; 2],
        duration: Duration,
        slab: usize,
    ) -> Result<(), PolygonError> {
        let update = advance_slab(
            first,
            last,
            rates,
            duration,
            slab,
            &self.radius,
            &self.elapsed,
        )?;
        self.radius = update.radius;
        self.elapsed = update.elapsed;
        self.charges[slab] = update.charge;
        self.radii[slab] = self.radius.clone();
        self.cuts[slab] = self.elapsed.clone();
        Ok(())
    }
}

impl<'a> Periodic<'a> {
    /// Checks a continuous stored-node polygon against this fixed operator.
    /// The inherited radius must enclose this source's reference family.
    pub fn polygon<'p, 'r>(
        &self,
        slabs: &'p [PolygonSlab<'p>],
        inherited: &'r AmountRadius,
        budget: &mut PolygonBudget,
    ) -> Result<PolygonBound<'a, 'p, 'r>, PolygonError> {
        evaluate(self, slabs, inherited, budget)
    }
}

pub(in crate::reference::transport::periodic) fn evaluate<'s, 'p, 'r>(
    model: &Periodic<'s>,
    slabs: &'p [PolygonSlab<'p>],
    inherited: &'r AmountRadius,
    budget: &mut PolygonBudget,
) -> Result<PolygonBound<'s, 'p, 'r>, PolygonError> {
    let input = capture_input(model, slabs, inherited, budget)?;
    let mut history = PolygonHistory::new(input.inherited);
    input.construct_from(0, input.source, &mut history)?;
    Ok(PolygonBound {
        source: input.source,
        rates: input.rates,
        slabs: input.slabs,
        inherited: input.inherited,
        charges: history.charges,
        radii: history.radii,
        cuts: history.cuts,
    })
}
