//! Regional heat bounds for a frozen signed current using sparse exterior flows.
//!
//! The target is the resistance-orthogonal projection of the represented current
//! onto charge-free currents. Heat uses the original duration and the requested
//! fractions of the named faces. Source preparation and topology enumeration
//! precede the per-replay cap on distinct exterior material reads.
//!
//! The native seam controls run with `cargo test --features cert --test exterior_receipt` in
//! the MHD workspace. The graph controls also run in a standalone replay build.

use std::fmt;

use super::{ReplayDimension, zeroed};

mod kernel;
mod rational;

pub use rational::Rational;

/// One original face, oriented from tail to head, with positive resistance.
#[derive(Clone, Copy, Debug)]
pub struct Face {
    tail: usize,
    head: usize,
    resistance: Rational,
}

impl Face {
    /// Use the supplied resistance in ohms. Zero and negative values are invalid.
    pub fn new(tail: usize, head: usize, resistance: Rational) -> Option<Self> {
        (resistance > Rational::ZERO).then_some(Self {
            tail,
            head,
            resistance,
        })
    }

    /// Derive the exact resistance from a conductance in siemens.
    pub fn from_conductance(tail: usize, head: usize, conductance: Rational) -> Option<Self> {
        Self::new(tail, head, Rational::ONE.div(conductance)?)
    }
}

/// Dimension limits and the cumulative exterior read cap for a replay.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Maximum number of original faces, including parallel faces and loops.
    pub faces: usize,
    /// Maximum number of original cells.
    pub cells: usize,
    /// Maximum number of probe columns.
    pub probes: usize,
    /// Maximum combined rational entries in one attempt's Gram and balance tables.
    pub scratch_values: usize,
    /// Maximum number of distinct original exterior face IDs inspected across attempts.
    pub exterior_reads: usize,
}

/// Input tables in original face or cell order.
#[derive(Clone, Copy, Debug)]
pub struct SourceWitness<'a, 'correction> {
    /// Represented signed current in amperes.
    pub current: &'a [Rational],
    /// Feasible correction in amperes, with the same signed inflow as the current.
    pub correction: &'correction [Rational],
    /// Trial correction potential in volts.
    pub potential: &'a [Rational],
}

/// A probe with unit native face load and a zero-extended trial potential.
#[derive(Clone, Copy, Debug)]
pub struct Probe<'a> {
    /// Original face ID, equal to its index in the frozen face table.
    pub face: usize,
    /// Fraction of the face heat assigned to this request, in `[0, 1]`.
    pub share: Rational,
    /// Trial potential in volts, in original cell order.
    pub potential: &'a [Rational],
}

/// Signed flows on one original face, in the replay's probe order.
#[derive(Clone, Copy, Debug)]
pub struct FlowRow<'a> {
    /// Original face ID.
    pub face: usize,
    /// One signed current in amperes for each probe's unit load.
    pub currents: &'a [Rational],
}

/// Evidence for one attempt on the replay's frozen source and trials.
#[derive(Clone, Copy, Debug)]
pub struct PrimalWitness<'a> {
    /// Sorted distinct exterior face IDs admitted for this attempt.
    pub exterior: &'a [usize],
    /// Sorted distinct flow rows on the base and declared exterior faces.
    /// Omitted flows are zero.
    pub flow: &'a [FlowRow<'a>],
}

/// Tables checked or indexed by the replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    /// Original face records.
    Faces,
    /// Original cells.
    Cells,
    /// Requested probe columns.
    Probes,
    /// Represented source current.
    Current,
    /// Feasible source correction.
    Correction,
    /// A source or probe potential.
    Potential,
    /// Declared patch cells.
    Patch,
    /// Proposed exterior face IDs.
    Exterior,
    /// Sparse rows or their probe entries.
    Flow,
    /// Combined Gram and balance entries for an attempt.
    ScratchValues,
}

/// Stage at which bounded arithmetic ran out of capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// Source balances and residual budget.
    Source,
    /// Probe centers, balances, and Gram entries.
    Probe,
    /// Conversion to an interval in joules.
    Heat,
    /// Cumulative row accounting.
    Work,
}

/// Why preparation or replay could not provide a verified interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A dimension exceeds its declared or representable limit.
    Limit(Table),
    /// A table has the wrong length.
    Length(Table),
    /// IDs must be strictly increasing.
    Order(Table),
    /// The face ID is out of range.
    Face(usize),
    /// The cell ID is out of range.
    Cell(usize),
    /// The duration must be positive.
    Duration,
    /// The named face has an invalid heat share.
    Share(usize),
    /// The named probe face is not internal to the patch.
    ProbeSupport(usize),
    /// A trial has a nonzero value at an exterior cell.
    TrialSupport {
        /// Probe column.
        probe: usize,
        /// Exterior cell.
        cell: usize,
    },
    /// A proposed exterior face is already in the incident base.
    ExteriorInBase(usize),
    /// A flow row is outside the admitted support.
    FlowSupport(usize),
    /// The correction and represented source have different inflows at this cell.
    SourceBalance(usize),
    /// A probe flow has the wrong signed inflow.
    ProbeBalance {
        /// Probe column.
        probe: usize,
        /// Unbalanced cell.
        cell: usize,
    },
    /// The proposed union would exceed the cap before any new material is read.
    ReadCap {
        /// Distinct exterior faces in the prospective union.
        required: usize,
        /// Configured maximum.
        limit: usize,
    },
    /// Scratch storage could not be reserved.
    Allocation,
    /// The exact bounded arithmetic or an outward endpoint exceeded capacity.
    Arithmetic(Stage),
    /// Two computed enclosures of the same heat have an empty intersection.
    InconsistentEnclosures,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Limit(table) => write!(f, "{table:?} exceed an exterior replay limit"),
            Self::Length(table) => write!(f, "wrong {table:?} length for exterior replay"),
            Self::Order(table) => write!(f, "{table:?} IDs must be strictly increasing"),
            Self::Face(face) => write!(f, "face {face} is out of range"),
            Self::Cell(cell) => write!(f, "cell {cell} is out of range"),
            Self::Duration => f.write_str("exterior replay duration must be positive"),
            Self::Share(face) => write!(f, "heat share on face {face} must be in [0, 1]"),
            Self::ProbeSupport(face) => {
                write!(f, "probe face {face} must be internal to the patch")
            }
            Self::TrialSupport { probe, cell } => {
                write!(f, "trial {probe} is nonzero at exterior cell {cell}")
            }
            Self::ExteriorInBase(face) => write!(f, "exterior face {face} is in the incident base"),
            Self::FlowSupport(face) => write!(f, "flow on face {face} is outside admitted support"),
            Self::SourceBalance(cell) => write!(f, "source correction has wrong inflow at {cell}"),
            Self::ProbeBalance { probe, cell } => {
                write!(f, "probe {probe} has wrong inflow at cell {cell}")
            }
            Self::ReadCap { required, limit } => {
                write!(
                    f,
                    "{required} distinct exterior reads exceed the cap of {limit}"
                )
            }
            Self::Allocation => f.write_str("could not reserve exterior replay scratch"),
            Self::Arithmetic(stage) => {
                write!(f, "exterior replay arithmetic capacity at {stage:?}")
            }
            Self::InconsistentEnclosures => f.write_str("exterior heat enclosures are disjoint"),
        }
    }
}

impl std::error::Error for Error {}

/// An independently checked source bound to immutable original records.
///
/// Preparation scans the complete source tables. Its work is separate from the
/// subsequent exterior read cap.
pub struct Source<'a> {
    faces: &'a [Face],
    current: &'a [Rational],
    potential: &'a [Rational],
    residual: Vec<Rational>,
    budget: Rational,
    duration: Rational,
    limits: Limits,
}

impl fmt::Debug for Source<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Source")
            .field("faces", &self.faces.len())
            .field("cells", &self.residual.len())
            .finish_non_exhaustive()
    }
}

impl<'a> Source<'a> {
    /// Verify the correction balance and compute a common residual energy budget.
    pub fn verify(
        faces: &'a [Face],
        cells: usize,
        duration: Rational,
        witness: SourceWitness<'a, '_>,
        limits: Limits,
    ) -> Result<Self, Error> {
        if faces.len() > limits.faces {
            return Err(Error::Limit(Table::Faces));
        }
        if cells > limits.cells {
            return Err(Error::Limit(Table::Cells));
        }
        if duration <= Rational::ZERO {
            return Err(Error::Duration);
        }
        check_length(witness.current.len(), faces.len(), Table::Current)?;
        check_length(witness.correction.len(), faces.len(), Table::Correction)?;
        check_length(witness.potential.len(), cells, Table::Potential)?;
        let mut balance = buffer(cells, Rational::ZERO, ReplayDimension::Cells)?;
        let mut residual = buffer(cells, Rational::ZERO, ReplayDimension::Cells)?;
        let mut budget = Rational::ZERO;
        for ((face, &current), &correction) in
            faces.iter().zip(witness.current).zip(witness.correction)
        {
            for cell in [face.tail, face.head] {
                if cell >= cells {
                    return Err(Error::Cell(cell));
                }
            }
            budget = kernel::source_row(
                face,
                current,
                correction,
                witness.potential,
                &mut balance,
                &mut residual,
                budget,
            )
            .ok_or(Error::Arithmetic(Stage::Source))?;
        }
        if let Some(cell) = balance.iter().position(|&value| value != Rational::ZERO) {
            return Err(Error::SourceBalance(cell));
        }
        Ok(Self {
            faces,
            current: witness.current,
            potential: witness.potential,
            residual,
            budget,
            duration,
            limits,
        })
    }

    /// Squared resistance norm of the verified feasible residual flow.
    pub const fn residual_budget(&self) -> Rational {
        self.budget
    }
}

/// A closed interval in joules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeatRange {
    lower: Rational,
    upper: Rational,
}

impl HeatRange {
    /// Construct a closed interval if its endpoints are ordered.
    pub fn new(lower: Rational, upper: Rational) -> Option<Self> {
        (lower <= upper).then_some(Self { lower, upper })
    }

    /// Return its lower and upper endpoints.
    pub const fn bounds(self) -> (Rational, Rational) {
        (self.lower, self.upper)
    }

    fn verdict(self, request: Self) -> Verdict {
        if request.lower <= self.lower && self.upper <= request.upper {
            Verdict::Contained
        } else if self.upper < request.lower || request.upper < self.lower {
            Verdict::Separated
        } else {
            Verdict::Unresolved
        }
    }
}

/// What the verified enclosure establishes about a closed request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The enclosure is contained in the request, including equal endpoints.
    Contained,
    /// A strict gap separates the enclosure from the request.
    Separated,
    /// The enclosure overlaps the request and extends beyond it.
    Unresolved,
}

/// Verified Gram and heat evidence for the source and probes it borrows.
pub struct Certificate<'a> {
    source: &'a Source<'a>,
    probes: &'a [Probe<'a>],
    gram: Vec<Rational>,
    interval: HeatRange,
    verdict: Verdict,
}

impl fmt::Debug for Certificate<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Certificate")
            .field("probes", &self.probes.len())
            .field("verdict", &self.verdict)
            .finish_non_exhaustive()
    }
}

impl<'a> Certificate<'a> {
    /// Immutable source whose projected heat is enclosed.
    pub const fn source(&self) -> &'a Source<'a> {
        self.source
    }

    /// Original probe order and query weights.
    pub const fn probes(&self) -> &'a [Probe<'a>] {
        self.probes
    }

    /// A signed entry of the Gram of the current attempt's flow-gradient errors.
    pub fn gram_entry(&self, row: usize, column: usize) -> Option<Rational> {
        let count = self.probes.len();
        (row < count && column < count).then(|| self.gram[row * count + column])
    }

    /// Intersection of the verified heat enclosures from this replay.
    pub const fn interval(&self) -> HeatRange {
        self.interval
    }

    /// Comparison of the verified interval against the current request.
    pub const fn verdict(&self) -> Verdict {
        self.verdict
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Access {
    Base,
    Unread,
    Read,
}

impl Access {
    fn resistance(&mut self, face: &Face, exterior_reads: &mut usize) -> Rational {
        let resistance = face.resistance;
        if *self == Self::Unread {
            *self = Self::Read;
            *exterior_reads += 1;
        }
        resistance
    }
}

/// A frozen probe set and its cumulative read ledger and verified enclosure.
pub struct Replay<'a> {
    source: &'a Source<'a>,
    probes: &'a [Probe<'a>],
    terms: Vec<kernel::HeatTerm>,
    base: Vec<usize>,
    access: Vec<Access>,
    exterior_reads: usize,
    row_visits: usize,
    best: Option<HeatRange>,
}

impl fmt::Debug for Replay<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Replay")
            .field("base_faces", &self.base.len())
            .field("probes", &self.probes.len())
            .field("exterior_reads", &self.exterior_reads)
            .field("row_visits", &self.row_visits)
            .finish_non_exhaustive()
    }
}

impl<'a> Replay<'a> {
    /// Derive every incident face, including crossings, from the frozen topology.
    ///
    /// Patch cells and distinct probe face IDs are strictly increasing. A probe's
    /// face is internal to the patch, so its unit load is feasible there.
    pub fn new(
        source: &'a Source<'a>,
        patch: &[usize],
        probes: &'a [Probe<'a>],
    ) -> Result<Self, Error> {
        let cells = source.residual.len();
        if patch.len() > cells {
            return Err(Error::Limit(Table::Patch));
        }
        if probes.len() > source.limits.probes || probes.len() > source.faces.len() {
            return Err(Error::Limit(Table::Probes));
        }
        if probes.is_empty() {
            return Err(Error::Length(Table::Probes));
        }
        check_order(patch.iter().copied(), Table::Patch)?;
        check_order(probes.iter().map(|probe| probe.face), Table::Probes)?;
        let mut in_patch = buffer(cells, false, ReplayDimension::Cells)?;
        for &cell in patch {
            *in_patch.get_mut(cell).ok_or(Error::Cell(cell))? = true;
        }

        let mut terms = Vec::new();
        terms
            .try_reserve_exact(probes.len())
            .map_err(|_| Error::Allocation)?;
        for (column, probe) in probes.iter().enumerate() {
            let face = source
                .faces
                .get(probe.face)
                .ok_or(Error::Face(probe.face))?;
            if !in_patch[face.tail] || !in_patch[face.head] {
                return Err(Error::ProbeSupport(probe.face));
            }
            if probe.share < Rational::ZERO || probe.share > Rational::ONE {
                return Err(Error::Share(probe.face));
            }
            check_length(probe.potential.len(), cells, Table::Potential)?;
            if let Some(cell) = probe
                .potential
                .iter()
                .zip(&in_patch)
                .position(|(&value, &inside)| !inside && value != Rational::ZERO)
            {
                return Err(Error::TrialSupport {
                    probe: column,
                    cell,
                });
            }
            terms.push(
                kernel::heat_term(source, probe, face).ok_or(Error::Arithmetic(Stage::Probe))?,
            );
        }

        let mut base = Vec::new();
        let mut access = buffer(source.faces.len(), Access::Unread, ReplayDimension::Faces)?;
        for (edge, (face, access)) in source.faces.iter().zip(&mut access).enumerate() {
            if in_patch[face.tail] || in_patch[face.head] {
                base.try_reserve(1).map_err(|_| Error::Allocation)?;
                base.push(edge);
                *access = Access::Base;
            }
        }
        Ok(Self {
            source,
            probes,
            terms,
            base,
            access,
            exterior_reads: 0,
            row_visits: 0,
            best: None,
        })
    }

    /// Number of distinct exterior records inspected, including failed attempts.
    pub const fn exterior_reads(&self) -> usize {
        self.exterior_reads
    }

    /// Number of flow replay row visits, including repeats and failed attempts.
    pub const fn row_visits(&self) -> usize {
        self.row_visits
    }

    /// Best verified enclosure retained even when a later attempt fails.
    pub const fn best_interval(&self) -> Option<HeatRange> {
        self.best
    }

    fn preflight(&self, witness: PrimalWitness<'_>) -> Result<(), Error> {
        for (count, table) in [
            (witness.exterior.len(), Table::Exterior),
            (witness.flow.len(), Table::Flow),
        ] {
            if count > self.access.len() {
                return Err(Error::Limit(table));
            }
        }
        check_order(witness.exterior.iter().copied(), Table::Exterior)?;
        check_order(witness.flow.iter().map(|row| row.face), Table::Flow)?;
        let mut required = self.exterior_reads;
        for &face in witness.exterior {
            match self.access.get(face).ok_or(Error::Face(face))? {
                Access::Base => return Err(Error::ExteriorInBase(face)),
                // Unread members are distinct from each other and from all prior reads.
                Access::Unread => required += 1,
                Access::Read => {}
            }
        }
        let limit = self.source.limits.exterior_reads;
        if required > limit {
            return Err(Error::ReadCap { required, limit });
        }
        for row in witness.flow {
            check_length(row.currents.len(), self.probes.len(), Table::Flow)?;
            match self.access.get(row.face).ok_or(Error::Face(row.face))? {
                Access::Base => {}
                _ if witness.exterior.binary_search(&row.face).is_ok() => {}
                _ => return Err(Error::FlowSupport(row.face)),
            }
        }
        Ok(())
    }

    /// Check a primal witness, retaining the charges of exterior records inspected.
    ///
    /// Balance scratch covers only endpoints of submitted flows and probe loads.
    pub fn verify(
        &mut self,
        witness: PrimalWitness<'_>,
        request: HeatRange,
    ) -> Result<Certificate<'a>, Error> {
        self.preflight(witness)?;
        let columns = self.probes.len();
        let gram_count = columns
            .checked_mul(columns)
            .ok_or(Error::Limit(Table::ScratchValues))?;
        let balance_limit = self
            .source
            .limits
            .scratch_values
            .checked_sub(gram_count)
            .ok_or(Error::Limit(Table::ScratchValues))?;
        let endpoints = witness
            .flow
            .len()
            .checked_add(columns)
            .and_then(|count| count.checked_mul(2))
            .ok_or(Error::Limit(Table::Cells))?;
        let mut balance_cells = Vec::new();
        balance_cells
            .try_reserve_exact(endpoints)
            .map_err(|_| Error::Allocation)?;
        let flow_faces = witness.flow.iter().map(|row| row.face);
        let load_faces = self.probes.iter().map(|probe| probe.face);
        for edge in flow_faces.chain(load_faces) {
            let face = &self.source.faces[edge];
            balance_cells.extend([face.tail, face.head]);
        }
        balance_cells.sort_unstable();
        balance_cells.dedup();
        let balance_count = balance_cells
            .len()
            .checked_mul(columns)
            .ok_or(Error::Limit(Table::ScratchValues))?;
        if balance_count > balance_limit {
            return Err(Error::Limit(Table::ScratchValues));
        }
        let mut balance = buffer(balance_count, Rational::ZERO, ReplayDimension::Cells)?;
        let mut gram = buffer(gram_count, Rational::ZERO, ReplayDimension::Faces)?;
        let mut errors = Vec::new();
        errors
            .try_reserve_exact(columns)
            .map_err(|_| Error::Allocation)?;
        let mut rows = witness.flow.iter().peekable();
        let mut base = self.base.iter().copied().peekable();
        let mut exterior = witness.exterior.iter().copied().peekable();
        let support = std::iter::from_fn(|| match (base.peek(), exterior.peek()) {
            (Some(left), Some(right)) if right < left => exterior.next(),
            (Some(_), _) => base.next(),
            (None, _) => exterior.next(),
        });
        let joint_heat = columns > 1 && self.source.budget != Rational::ZERO;
        let mut variance = kernel::JointVariance::zero();
        // Visiting omitted base rows accounts for the full zero-extended gradient.
        for edge in support {
            self.row_visits = self
                .row_visits
                .checked_add(1)
                .ok_or(Error::Arithmetic(Stage::Work))?;
            let face = &self.source.faces[edge];
            let flow = rows.next_if(|row| row.face == edge).map(|row| row.currents);
            if let Some(currents) = flow {
                let tail = balance_cells
                    .binary_search(&face.tail)
                    .map_err(|_| Error::Cell(face.tail))?;
                let head = balance_cells
                    .binary_search(&face.head)
                    .map_err(|_| Error::Cell(face.head))?;
                kernel::add_probe_flow(currents, tail, head, &mut balance)
                    .ok_or(Error::Arithmetic(Stage::Probe))?;
            }
            let resistance = self.access[edge].resistance(face, &mut self.exterior_reads);
            kernel::probe_row(
                [face.tail, face.head],
                resistance,
                self.probes,
                flow,
                &mut errors,
                &mut gram,
            )
            .ok_or(Error::Arithmetic(Stage::Probe))?;
            if joint_heat {
                variance = kernel::accumulate_variance(
                    variance,
                    self.source.duration,
                    self.source.budget,
                    resistance,
                    &self.terms,
                    &errors,
                )
                .ok_or(Error::Arithmetic(Stage::Heat))?;
            }
        }
        for (column, probe) in self.probes.iter().enumerate() {
            let face = &self.source.faces[probe.face];
            for (&cell, row) in balance_cells.iter().zip(balance.chunks_exact(columns)) {
                let expected = i64::from(cell == face.head) - i64::from(cell == face.tail);
                if row[column] != Rational::integer(expected) {
                    return Err(Error::ProbeBalance {
                        probe: column,
                        cell,
                    });
                }
            }
            for row in 0..column {
                gram[column * columns + row] = gram[row * columns + column];
            }
        }
        let (lower, upper) =
            kernel::heat_interval(self.source.budget, &self.terms, &gram, variance)
                .ok_or(Error::Arithmetic(Stage::Heat))?;
        let (lower, upper) = match self.best {
            Some(best) => (lower.max(best.lower), upper.min(best.upper)),
            None => (lower, upper),
        };
        let interval = HeatRange::new(lower, upper).ok_or(Error::InconsistentEnclosures)?;
        self.best = Some(interval);
        Ok(Certificate {
            source: self.source,
            probes: self.probes,
            gram,
            interval,
            verdict: interval.verdict(request),
        })
    }
}

fn buffer<T: Copy>(len: usize, value: T, dimension: ReplayDimension) -> Result<Vec<T>, Error> {
    zeroed(len, value, dimension).map_err(|_| Error::Allocation)
}

fn check_length(actual: usize, expected: usize, table: Table) -> Result<(), Error> {
    if actual == expected {
        Ok(())
    } else {
        Err(Error::Length(table))
    }
}

fn check_order(ids: impl Iterator<Item = usize>, table: Table) -> Result<(), Error> {
    let mut previous = None;
    for id in ids {
        if previous.is_some_and(|last| last >= id) {
            return Err(Error::Order(table));
        }
        previous = Some(id);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
