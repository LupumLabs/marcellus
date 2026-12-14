//! Exact lower-bound replay for a scalar spring forest with prescribed displacements.

mod arithmetic;
mod interval;
mod ordered;

use arithmetic::{anchor_matches, cap_matches, retain_matches, score_difference, sum_matches};
pub use interval::Breakpoint;

const MAX_VERTICES: usize = 256;
const MAX_ROWS: usize = 65_536;
const MAX_BRANCHES: usize = 1024;
const MAX_CELLS: usize = 2048;
const WORK_BUDGET: usize = 4_194_304;

/// An exact rational word. Replay requires a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    /// Signed numerator.
    pub numerator: i64,
    /// Positive denominator.
    pub denominator: u64,
}

impl Rational {
    const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
}

/// The unique spring from a vertex to its later parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParentSpring {
    /// Parent vertex index in the physical input.
    pub vertex: usize,
    /// Positive elastic stiffness.
    pub stiffness: Rational,
    /// Positive cost of rupturing this spring in the current increment.
    pub charge: Rational,
}

/// A vertex of the physical forest, in postorder.
///
/// The child index identifies its current spring. Previously ruptured springs
/// are absent from this input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vertex {
    /// Prescribed displacement, if this vertex is anchored.
    pub anchor: Option<Rational>,
    /// Current parent spring, if this vertex is outside the roots.
    pub parent: Option<ParentSpring>,
}

/// A full-line polynomial with a common positive denominator.
///
/// Replay admits constants and strictly convex quadratics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Polynomial {
    /// Numerator of the square coefficient.
    pub quadratic: i64,
    /// Numerator of the linear coefficient.
    pub linear: i64,
    /// Numerator of the constant coefficient.
    pub constant: i64,
    /// Common denominator of the three coefficients.
    pub denominator: u64,
}

impl Polynomial {
    const ZERO: Self = Self {
        quadratic: 0,
        linear: 0,
        constant: 0,
        denominator: 1,
    };

    fn valid(self) -> bool {
        self.denominator != 0 && (self.quadratic > 0 || (self.quadratic == 0 && self.linear == 0))
    }
}

/// A start and length in the table indicated by its containing field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// First row in the table.
    pub start: usize,
    /// Number of rows.
    pub len: usize,
}

impl Span {
    fn fits(self, length: usize) -> bool {
        self.start <= length && self.len <= length - self.start
    }
}

/// One cell in an ordered envelope cover.
///
/// Its lower endpoint is the previous cell's upper endpoint, or negative
/// infinity for the first cell. Finite cuts increase strictly. The winner
/// attains the envelope throughout the cell, including its finite endpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Upper endpoint. The last cell uses `None` for the right tail.
    pub upper: Option<Breakpoint>,
    /// Index within the stage's kept list or the ordered join's branches.
    pub winner: usize,
}

/// A reconstructed candidate envelope followed by exact pruning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage {
    /// Range in `Trace::polynomials` of all candidates, in operation order.
    pub candidates: Span,
    /// Range in `Trace::kept` of offsets within this stage's candidates.
    pub kept: Span,
    /// Range in `Trace::cells` of ordered cells covering the full line.
    pub cells: Span,
}

/// Evidence for adding a child message to its parent's running envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Join {
    /// All branch sums, with the running envelope outermost, and a pruning cover.
    Cartesian(Stage),
    /// Only the sums of the simultaneous winners of the two source covers.
    Ordered(OrderedJoin),
}

/// The refinement of the running envelope's cover and the child message's cover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderedJoin {
    /// Range in `Trace::polynomials` of the encountered sums, in first-use order.
    /// Each branch must win a cell. A branch can win multiple cells.
    pub branches: Span,
    /// Range in `Trace::cells` covering the union of the source cuts and the right tail.
    /// Copy each cut word from its source, choosing the running envelope's word at ties.
    pub cells: Span,
}

/// The routing of a vertex's conditional response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeOutput {
    /// The new sum of the minima of roots encountered so far.
    Root(Rational),
    /// A free row minimizes each joined branch plus the retained spring over the
    /// child coordinate, in branch order. An anchored row emits one
    /// quadratic centered at its prescribed displacement with the joined
    /// envelope evaluated there. Both append the charge plus the row minimum.
    ToParent(Stage),
}

/// Evidence for one vertex, at its physical postorder index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeTrace {
    /// Joins for the physical children in increasing order of child index.
    ///
    /// Each join starts from the preceding envelope, initially zero.
    pub joins: Span,
    /// Minimum over all real coordinates, or the joined value at the anchor.
    pub minimum: Rational,
    /// Root sum or outgoing message, according to the physical vertex.
    pub output: NodeOutput,
}

/// Borrowed witness tables for postorder replay.
#[derive(Clone, Copy, Debug)]
pub struct Trace<'a> {
    /// Exactly one row per physical vertex.
    pub nodes: &'a [NodeTrace],
    /// Evidence for adding each child message to its parent's running sum.
    /// Wrap each existing join stage in [`Join::Cartesian`] and reuse its spans.
    pub joins: &'a [Join],
    /// Full-line polynomials submitted for reconstruction.
    pub polynomials: &'a [Polynomial],
    /// Candidate offsets selected by each stage.
    pub kept: &'a [usize],
    /// Cells of the verified stage covers and ordered refinements.
    pub cells: &'a [Cell],
}

/// A rejection of a fracture trace. Every rejection leaves the bound unresolved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayError {
    /// Physical vertex at which replay stopped, when applicable.
    pub vertex: Option<usize>,
    /// Reason replay stopped.
    pub fault: Fault,
}

/// The reason a postorder trace could not be accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// An anchor, stiffness, charge, or parent index is invalid.
    Forest,
    /// A required entry or range is missing, misplaced, or out of bounds.
    Shape,
    /// A submitted candidate, minimum, or root sum fails exact reconstruction.
    Algebra,
    /// The cells fail to cover the real line or a winner is not minimal.
    Coverage,
    /// A row, branch, cell, or work limit has been reached.
    Budget,
    /// An arithmetic intermediate exceeds the exact signed word range.
    Arithmetic,
}

#[derive(Clone, Copy)]
enum Envelope {
    Zero,
    Stage(Stage),
    Ordered(OrderedJoin),
}

fn branch_count(envelope: Envelope) -> usize {
    match envelope {
        Envelope::Zero => 1,
        Envelope::Stage(stage) => stage.kept.len,
        Envelope::Ordered(join) => join.branches.len,
    }
}

fn candidate(trace: Trace<'_>, stage: Stage, offset: usize) -> Polynomial {
    trace.polynomials[stage.candidates.start + offset]
}

fn branch(trace: Trace<'_>, envelope: Envelope, offset: usize) -> Polynomial {
    match envelope {
        Envelope::Zero => Polynomial::ZERO,
        Envelope::Stage(stage) => candidate(trace, stage, trace.kept[stage.kept.start + offset]),
        Envelope::Ordered(join) => trace.polynomials[join.branches.start + offset],
    }
}

fn require(test: Option<bool>, fault: Fault) -> Result<(), Fault> {
    match test {
        Some(true) => Ok(()),
        Some(false) => Err(fault),
        None => Err(Fault::Arithmetic),
    }
}

fn admit_stage(trace: Trace<'_>, stage: Stage, fuel: usize) -> Result<usize, Fault> {
    if stage.candidates.len == 0
        || stage.kept.len == 0
        || stage.cells.len == 0
        || !stage.candidates.fits(trace.polynomials.len())
        || !stage.kept.fits(trace.kept.len())
        || !stage.cells.fits(trace.cells.len())
    {
        return Err(Fault::Shape);
    }
    if stage.candidates.len > MAX_BRANCHES
        || stage.kept.len > MAX_BRANCHES
        || stage.cells.len > MAX_CELLS
    {
        return Err(Fault::Budget);
    }
    // Charge the full scan before visiting any candidate or cell.
    let work = stage.candidates.len * (stage.cells.len + 1) + stage.kept.len + stage.cells.len;
    if work > fuel {
        return Err(Fault::Budget);
    }
    Ok(fuel - work)
}

fn check_kept(trace: Trace<'_>, stage: Stage) -> Result<(), Fault> {
    let mut i = 0;
    loop {
        if i >= stage.kept.len {
            break Ok(());
        }
        if trace.kept[stage.kept.start + i] >= stage.candidates.len {
            break Err(Fault::Shape);
        }
        i += 1;
    }
}

fn check_interval(
    trace: Trace<'_>,
    stage: Stage,
    cell: Cell,
    lower: Option<Breakpoint>,
) -> Result<(), Fault> {
    if cell.winner >= stage.kept.len {
        return Err(Fault::Shape);
    }
    let winner = branch(trace, Envelope::Stage(stage), cell.winner);
    let mut i = 0;
    loop {
        if i >= stage.candidates.len {
            break Ok(());
        }
        if let Err(fault) = require(
            interval::dominates(winner, candidate(trace, stage, i), lower, cell.upper),
            Fault::Coverage,
        ) {
            break Err(fault);
        }
        i += 1;
    }
}

#[allow(clippy::question_mark, clippy::collapsible_if)] // Keep the extracted branches explicit.
fn check_cover(trace: Trace<'_>, stage: Stage) -> Result<(), Fault> {
    if let Err(fault) = check_kept(trace, stage) {
        return Err(fault);
    }
    let mut lower = None;
    let mut i = 0;
    loop {
        if i >= stage.cells.len {
            break Ok(());
        }
        let cell = trace.cells[stage.cells.start + i];
        match cell.upper {
            Some(upper) => {
                if i + 1 == stage.cells.len {
                    break Err(Fault::Coverage);
                }
                if let Err(fault) = require(interval::valid(upper), Fault::Coverage) {
                    break Err(fault);
                }
                if let Some(lower) = lower {
                    if let Err(fault) =
                        require(interval::strictly_before(lower, upper), Fault::Coverage)
                    {
                        break Err(fault);
                    }
                }
            }
            None => {
                if i + 1 != stage.cells.len {
                    break Err(Fault::Coverage);
                }
            }
        }
        if let Err(fault) = check_interval(trace, stage, cell, lower) {
            break Err(fault);
        }
        lower = cell.upper;
        i += 1;
    }
}

fn check_add_row(
    trace: Trace<'_>,
    stage: Stage,
    left: Polynomial,
    right: Envelope,
    start: usize,
) -> Result<(), Fault> {
    let mut j = 0;
    loop {
        if j >= branch_count(right) {
            break Ok(());
        }
        let sum = candidate(trace, stage, start + j);
        if !sum.valid() {
            break Err(Fault::Algebra);
        }
        if let Err(fault) = require(
            sum_matches(left, branch(trace, right, j), sum),
            Fault::Algebra,
        ) {
            break Err(fault);
        }
        j += 1;
    }
}

#[allow(clippy::question_mark)] // Keep the extracted result branches explicit.
fn check_add(
    trace: Trace<'_>,
    stage: Stage,
    left: Envelope,
    right: Envelope,
    fuel: usize,
) -> Result<usize, Fault> {
    let fuel = match admit_stage(trace, stage, fuel) {
        Ok(fuel) => fuel,
        Err(fault) => return Err(fault),
    };
    let width = branch_count(right);
    if stage.candidates.len != branch_count(left) * width {
        return Err(Fault::Shape);
    }
    let mut i = 0;
    loop {
        if i >= branch_count(left) {
            break match check_cover(trace, stage) {
                Ok(()) => Ok(fuel),
                Err(fault) => Err(fault),
            };
        }
        if let Err(fault) = check_add_row(trace, stage, branch(trace, left, i), right, i * width) {
            break Err(fault);
        }
        i += 1;
    }
}

fn check_join(
    trace: Trace<'_>,
    join: Join,
    left: Envelope,
    right: Envelope,
    fuel: usize,
) -> Result<(Envelope, usize), Fault> {
    let (envelope, checked) = match join {
        Join::Cartesian(stage) => (
            Envelope::Stage(stage),
            check_add(trace, stage, left, right, fuel),
        ),
        Join::Ordered(join) => (
            Envelope::Ordered(join),
            ordered::check_add(trace, join, left, right, fuel),
        ),
    };
    match checked {
        Ok(fuel) => Ok((envelope, fuel)),
        Err(fault) => Err(fault),
    }
}

fn check_minimum(
    trace: Trace<'_>,
    envelope: Envelope,
    anchor: Option<Rational>,
    minimum: Rational,
) -> Result<(), Fault> {
    if minimum.denominator == 0 {
        return Err(Fault::Algebra);
    }
    let mut attained = false;
    let mut i = 0;
    loop {
        if i >= branch_count(envelope) {
            break if attained {
                Ok(())
            } else {
                Err(Fault::Algebra)
            };
        }
        let Some(difference) = score_difference(branch(trace, envelope, i), anchor, minimum) else {
            break Err(Fault::Arithmetic);
        };
        if difference < 0 {
            break Err(Fault::Algebra);
        }
        if difference == 0 {
            attained = true;
        }
        i += 1;
    }
}

fn check_retained(
    trace: Trace<'_>,
    stage: Stage,
    envelope: Envelope,
    spring: Rational,
) -> Result<(), Fault> {
    let mut i = 0;
    loop {
        if i >= branch_count(envelope) {
            break Ok(());
        }
        let retained = candidate(trace, stage, i);
        if !retained.valid() {
            break Err(Fault::Algebra);
        }
        if let Err(fault) = require(
            retain_matches(branch(trace, envelope, i), spring, retained),
            Fault::Algebra,
        ) {
            break Err(fault);
        }
        i += 1;
    }
}

#[allow(clippy::question_mark)] // Keep the extracted result branches explicit.
fn check_advance(
    trace: Trace<'_>,
    stage: Stage,
    envelope: Envelope,
    vertex: Vertex,
    spring: ParentSpring,
    minimum: Rational,
    fuel: usize,
) -> Result<usize, Fault> {
    let fuel = match admit_stage(trace, stage, fuel) {
        Ok(fuel) => fuel,
        Err(fault) => return Err(fault),
    };
    let retained_count = match vertex.anchor {
        None => branch_count(envelope),
        Some(_) => 1,
    };
    if stage.candidates.len != retained_count + 1 {
        return Err(Fault::Shape);
    }
    let retained = match vertex.anchor {
        None => check_retained(trace, stage, envelope, spring.stiffness),
        Some(anchor) => {
            let retained = candidate(trace, stage, 0);
            if !retained.valid() {
                return Err(Fault::Algebra);
            }
            require(
                anchor_matches(anchor, spring.stiffness, minimum, retained),
                Fault::Algebra,
            )
        }
    };
    if let Err(fault) = retained {
        return Err(fault);
    }
    let reset = candidate(trace, stage, retained_count);
    if !reset.valid() {
        return Err(Fault::Algebra);
    }
    if let Err(fault) = require(cap_matches(reset, spring.charge, minimum), Fault::Algebra) {
        return Err(fault);
    }
    match check_cover(trace, stage) {
        Ok(()) => Ok(fuel),
        Err(fault) => Err(fault),
    }
}

fn check_children(
    vertices: &[Vertex],
    trace: Trace<'_>,
    i: usize,
    joins: Span,
    mut fuel: usize,
) -> Result<(Envelope, usize), Fault> {
    if !joins.fits(trace.joins.len()) {
        return Err(Fault::Shape);
    }
    let mut aggregate = Envelope::Zero;
    let mut used = 0;
    let mut child = 0;
    loop {
        if child >= i {
            break if used == joins.len {
                Ok((aggregate, fuel))
            } else {
                Err(Fault::Shape)
            };
        }
        let vertex = vertices[child];
        if let Some(edge) = vertex.parent
            && edge.vertex == i
        {
            if used >= joins.len {
                break Err(Fault::Shape);
            }
            let node = trace.nodes[child];
            let NodeOutput::ToParent(message) = node.output else {
                break Err(Fault::Shape);
            };
            let join = trace.joins[joins.start + used];
            let (next, remaining) =
                match check_join(trace, join, aggregate, Envelope::Stage(message), fuel) {
                    Ok(checked) => checked,
                    Err(fault) => break Err(fault),
                };
            aggregate = next;
            fuel = remaining;
            used += 1;
        }
        child += 1;
    }
}

#[allow(clippy::question_mark)] // Keep the extracted result branches explicit.
fn check_vertex(
    vertices: &[Vertex],
    trace: Trace<'_>,
    i: usize,
    total: Rational,
    fuel: usize,
) -> Result<(Rational, usize), Fault> {
    let vertex = vertices[i];
    if let Some(anchor) = vertex.anchor
        && anchor.denominator == 0
    {
        return Err(Fault::Forest);
    }
    if let Some(spring) = vertex.parent
        && (spring.vertex <= i
            || spring.vertex >= vertices.len()
            || spring.stiffness.numerator <= 0
            || spring.stiffness.denominator == 0
            || spring.charge.numerator <= 0
            || spring.charge.denominator == 0)
    {
        return Err(Fault::Forest);
    }
    let node = trace.nodes[i];
    let (aggregate, fuel) = match check_children(vertices, trace, i, node.joins, fuel) {
        Ok(result) => result,
        Err(fault) => return Err(fault),
    };
    if let Err(fault) = check_minimum(trace, aggregate, vertex.anchor, node.minimum) {
        return Err(fault);
    }
    match vertex.parent {
        Some(spring) => {
            let NodeOutput::ToParent(stage) = node.output else {
                return Err(Fault::Shape);
            };
            match check_advance(trace, stage, aggregate, vertex, spring, node.minimum, fuel) {
                Ok(fuel) => Ok((total, fuel)),
                Err(fault) => Err(fault),
            }
        }
        None => {
            let NodeOutput::Root(next) = node.output else {
                return Err(Fault::Shape);
            };
            if next.denominator == 0 {
                return Err(Fault::Algebra);
            }
            match require(
                arithmetic::rat_sum_matches(total, node.minimum, next),
                Fault::Algebra,
            ) {
                Ok(()) => Ok((next, fuel)),
                Err(fault) => Err(fault),
            }
        }
    }
}

/// Replay a lower-bound witness for the supplied physical forest.
///
/// A rupture mask may contain any subset of the current parent springs.
/// Each retained spring contributes `k * d * d / 2` for stiffness `k` and
/// endpoint displacement difference `d`. Each ruptured spring contributes
/// its rupture charge. The accepted rational bounds the sum from below for
/// every such mask and every real displacement satisfying the anchors.
///
/// Replay uses borrowed tables. It allows 256 vertices with one node row
/// per vertex and 65,536 rows in each other table. Each stage can have
/// 1,024 candidates, 1,024 kept branches, and 2,048 cells. Ordered joins
/// can have 1,024 branches and 2,048 cells. The cumulative budget is
/// 4,194,304 units, charging `candidates * (cells + 1) + kept + cells`
/// per stage and four units per ordered join cell.
///
/// # Errors
///
/// Reports invalid input or evidence, or refusal at a work or arithmetic limit.
pub fn verify(vertices: &[Vertex], trace: &Trace<'_>) -> Result<Rational, ReplayError> {
    verify_tables(vertices, *trace)
}

fn verify_tables(vertices: &[Vertex], trace: Trace<'_>) -> Result<Rational, ReplayError> {
    if vertices.len() > MAX_VERTICES
        || trace.nodes.len() > MAX_VERTICES
        || trace.joins.len() > MAX_ROWS
        || trace.polynomials.len() > MAX_ROWS
        || trace.kept.len() > MAX_ROWS
        || trace.cells.len() > MAX_ROWS
    {
        return Err(ReplayError {
            vertex: None,
            fault: Fault::Budget,
        });
    }
    if vertices.len() != trace.nodes.len() {
        return Err(ReplayError {
            vertex: None,
            fault: Fault::Shape,
        });
    }
    let mut total = Rational::ZERO;
    let mut fuel = WORK_BUDGET;
    let mut i = 0;
    loop {
        if i >= vertices.len() {
            break Ok(total);
        }
        match check_vertex(vertices, trace, i, total, fuel) {
            Ok((next, remaining)) => {
                total = next;
                fuel = remaining;
            }
            Err(fault) => {
                break Err(ReplayError {
                    vertex: Some(i),
                    fault,
                });
            }
        }
        i += 1;
    }
}
