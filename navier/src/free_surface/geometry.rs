//! Bounded CPU geometry for the three-mode, single-valued height graph.
//!
//! Original binary64 words denote exact dyadic real numbers. The checker uses
//! checked integer endpoint arithmetic and the source-linked Q48 phase kernel.
//! A success concerns this finite graph and closed ray-parameter domain only.
//! It grants no continuum, physical-time, image, or GPU arithmetic certificate.

mod fixed;
mod kernel;
mod search;

pub use fixed::Enclosure;
use fixed::{Capacity, SCALE, checked, decode, sqrt_bounds};
use response::{Cancellation, Snapshot, WAVES};

use super::response;

/// Maximum search depth and number of inspected nodes, independent of inputs.
pub const MAX_DEPTH: u8 = 24;
pub const MAX_NODES: u16 = 128;

/// Original native coefficients in metres, and the original k0 in inverse metres.
/// The normalized phases and ordering are exactly those of `response::WAVES`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphWords {
    pub height: [[u64; 2]; 3],
    pub k0: u64,
}

/// A copied producer label, useful to bind a host publication to its snapshot.
/// It grants no stepping or restore authority and is not a geometry proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotSource {
    pub time: u64,
    pub steps: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    Height { mode: usize, phase: usize },
    Wavenumber,
    Origin(usize),
    Direction(usize),
    Cutoff,
    ParameterWidth,
    NormalChord,
}

/// Unsupported means outside this certification profile, not physically invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Coefficient,
    Wavenumber,
    HeightEnvelope,
    SlopeEnvelope,
    Origin,
    AboveEnvelope,
    Direction,
    Cutoff,
    ExactCutoffGrid,
    Tolerance,
    SearchLimits,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum GeometryRefusal {
    #[error("nonfinite original geometry word in {0:?}")]
    Nonfinite(Field),
    #[error("expected a positive original geometry word in {0:?}")]
    Nonpositive(Field),
    #[error("geometry certification profile does not cover {0:?}")]
    Unsupported(Profile),
    #[error("geometry integer capacity or consistency check refused")]
    Capacity,
    #[error("geometry work credits exhausted")]
    Work,
    #[error("geometry check cancelled")]
    Cancelled,
}

impl From<Capacity> for GeometryRefusal {
    fn from(_: Capacity) -> Self {
        Self::Capacity
    }
}

/// Named bounded batches, not a wall-clock promise. Spent credits are retained
/// after refusal. A borrowed cancellation token introduces no new shared owner.
#[derive(Debug)]
pub struct Work<'a> {
    meter: Meter,
    cancellation: Option<&'a Cancellation>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Statistics {
    pub batches: u32,
    pub nodes: u32,
    pub point_bundles: u32,
    pub phase_calls: u32,
}

/// Pure accounting. Cancellation is one explicit observation at admission or
/// node entry; point arithmetic never reads or assumes an immutable atomic.
#[derive(Debug)]
struct Meter {
    remaining: u32,
    statistics: Statistics,
}

impl Meter {
    const fn new(batches: u32) -> Self {
        Self {
            remaining: batches,
            statistics: Statistics {
                batches: 0,
                nodes: 0,
                point_bundles: 0,
                phase_calls: 0,
            },
        }
    }

    fn observed(&mut self, cancelled: bool) -> Result<(), GeometryRefusal> {
        if cancelled {
            return Err(GeometryRefusal::Cancelled);
        }
        self.charge()
    }

    fn charge(&mut self) -> Result<(), GeometryRefusal> {
        if self.remaining == 0 {
            return Err(GeometryRefusal::Work);
        }
        let next = checked(self.statistics.batches.checked_add(1))?;
        self.remaining -= 1;
        self.statistics.batches = next;
        Ok(())
    }

    fn node(&mut self, cancelled: bool) -> Result<(), GeometryRefusal> {
        self.observed(cancelled)?;
        self.statistics.nodes = checked(self.statistics.nodes.checked_add(1))?;
        Ok(())
    }

    fn point(&mut self) -> Result<(), GeometryRefusal> {
        self.charge()?;
        self.statistics.point_bundles = checked(self.statistics.point_bundles.checked_add(1))?;
        Ok(())
    }

    fn phase(&mut self) -> Result<(), GeometryRefusal> {
        self.statistics.phase_calls = checked(self.statistics.phase_calls.checked_add(1))?;
        Ok(())
    }
}

impl<'a> Work<'a> {
    pub const fn new(batches: u32) -> Self {
        Self {
            meter: Meter::new(batches),
            cancellation: None,
        }
    }

    pub const fn with_cancellation(batches: u32, cancellation: &'a Cancellation) -> Self {
        Self {
            cancellation: Some(cancellation),
            ..Self::new(batches)
        }
    }

    pub const fn remaining(&self) -> u32 {
        self.meter.remaining
    }
    pub const fn statistics(&self) -> Statistics {
        self.meter.statistics
    }

    fn observe(&self) -> bool {
        match self.cancellation {
            Some(cancellation) => cancellation.is_cancelled(),
            None => false,
        }
    }

    fn charge(&mut self) -> Result<(), GeometryRefusal> {
        let cancelled = self.observe();
        self.meter.observed(cancelled)
    }
}

/// An admitted certification graph. Wider producer states remain legitimate
/// producer states, but cannot be certified by this bounded checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Graph {
    words: GraphWords,
    source: Option<SnapshotSource>,
    coefficients: [[Enclosure; 2]; 3],
    k0: Enclosure,
    amplitudes: [i128; 3],
    height: i128,
    slope: i128,
}

impl Graph {
    pub fn from_snapshot(
        snapshot: &Snapshot,
        work: &mut Work<'_>,
    ) -> Result<Self, GeometryRefusal> {
        let heights = snapshot.height_phases();
        let mut graph = Self::from_words(
            GraphWords {
                height: heights.map(|pair| pair.map(f64::to_bits)),
                k0: snapshot.parameters().bits()[5],
            },
            work,
        )?;
        graph.source = Some(SnapshotSource {
            time: snapshot.time().to_bits(),
            steps: snapshot.steps(),
        });
        Ok(graph)
    }

    pub fn from_words(words: GraphWords, work: &mut Work<'_>) -> Result<Self, GeometryRefusal> {
        let cancelled = work.observe();
        admit_graph(words, &mut work.meter, cancelled)
    }

    pub const fn words(&self) -> GraphWords {
        self.words
    }

    pub const fn source(&self) -> Option<SnapshotSource> {
        self.source
    }

    pub const fn height_upper_q48(&self) -> i128 {
        self.height
    }

    pub const fn slope_upper_q48(&self) -> i128 {
        self.slope
    }
}

/// Exact original-word ray `origin + t*direction` on the closed `[0, cutoff]`.
/// Origin components are metres; directions are metres per caller parameter
/// unit. Cutoff and parameter width use that same unit. The third axis is up.
/// Direction need not have unit norm. Parameter widths are not arclengths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RayWords {
    pub origin: [u64; 3],
    pub direction: [u64; 3],
    pub cutoff: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Requirements {
    parameter_word: u64,
    normal_word: u64,
    parameter: i128,
    normal: i128,
}

impl Requirements {
    /// Tolerances retain their original words. The checker compares outward
    /// result widths against their positive Q48 LOWER endpoints.
    pub fn from_bits(parameter_width: u64, normal_chord: u64) -> Result<Self, GeometryRefusal> {
        positive_word(parameter_width, Field::ParameterWidth)?;
        let parameter = bounded_word(
            parameter_width,
            Field::ParameterWidth,
            0x4080_0000_0000_0000,
            Profile::Tolerance,
        )?;
        positive_word(normal_chord, Field::NormalChord)?;
        let normal = bounded_word(
            normal_chord,
            Field::NormalChord,
            0x4000_0000_0000_0000,
            Profile::Tolerance,
        )?;
        if parameter.lower == 0 || normal.lower == 0 {
            return Err(GeometryRefusal::Unsupported(Profile::Tolerance));
        }
        Ok(Self {
            parameter_word: parameter_width,
            normal_word: normal_chord,
            parameter: parameter.lower,
            normal: normal.lower,
        })
    }

    pub const fn bits(&self) -> [u64; 2] {
        [self.parameter_word, self.normal_word]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ray {
    origin: [Enclosure; 3],
    direction: [Enclosure; 3],
    cutoff: i128,
}

/// Owns the graph and every original query/tolerance word. Receipts borrow this
/// exact immutable query rather than a lossy hash or a caller validity flag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    graph: Graph,
    words: RayWords,
    ray: Ray,
    requirements: Requirements,
}

impl Query {
    pub fn new(
        graph: Graph,
        words: RayWords,
        requirements: Requirements,
        work: &mut Work<'_>,
    ) -> Result<Self, GeometryRefusal> {
        let cancelled = work.observe();
        admit_query(graph, words, requirements, &mut work.meter, cancelled)
    }

    pub const fn graph(&self) -> &Graph {
        &self.graph
    }

    pub const fn words(&self) -> RayWords {
        self.words
    }

    pub const fn requirements(&self) -> Requirements {
        self.requirements
    }

    pub fn check<'q>(&'q self, limits: Limits, work: &mut Work<'_>) -> Receipt<'q> {
        search::check(self, limits, work)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    nodes: u16,
    depth: u8,
}

impl Limits {
    pub fn new(nodes: u16, depth: u8) -> Result<Self, GeometryRefusal> {
        if nodes > MAX_NODES || depth > MAX_DEPTH {
            return Err(GeometryRefusal::Unsupported(Profile::SearchLimits));
        }
        Ok(Self { nodes, depth })
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            nodes: MAX_NODES,
            depth: MAX_DEPTH,
        }
    }
}

/// Existence in this closed interval AND root exclusion on every earlier
/// parameter. Uniqueness is separate and is not implied by this value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct First {
    parameter: Enclosure,
    normal: [Enclosure; 3],
    normal_chord: i128,
}

impl First {
    pub const fn parameter(&self) -> Enclosure {
        self.parameter
    }

    /// Component enclosures of the upward unit graph normal at every parameter
    /// in the accepted interval. The chord bound is checked separately.
    pub const fn normal(&self) -> [Enclosure; 3] {
        self.normal
    }

    pub const fn normal_chord_upper_q48(&self) -> i128 {
        self.normal_chord
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnresolvedReason {
    Refused(GeometryRefusal),
    Nodes,
    Depth,
    Precision,
    NormalQuality,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    First(First),
    /// No root anywhere in the query's complete CLOSED `[0, cutoff]` domain.
    Miss,
    Unresolved {
        reason: UnresolvedReason,
        /// Every parameter strictly below this exact endpoint is root-free.
        excluded_before_q48: i128,
        /// An existence-backed interval retained even if quality/work failed.
        /// This is not a first-hit or normal-quality success.
        existence: Option<Enclosure>,
    },
}

#[derive(Debug)]
pub struct Receipt<'q> {
    query: &'q Query,
    outcome: Outcome,
    statistics: Statistics,
}

impl<'q> Receipt<'q> {
    pub const fn query(&self) -> &'q Query {
        self.query
    }

    pub const fn outcome(&self) -> Outcome {
        self.outcome
    }

    /// Batches/attempts spent by this check only, excluding graph/query admission.
    pub const fn statistics(&self) -> Statistics {
        self.statistics
    }
}

fn admit_graph(
    words: GraphWords,
    meter: &mut Meter,
    cancelled: bool,
) -> Result<Graph, GeometryRefusal> {
    meter.observed(cancelled)?;
    positive_word(words.k0, Field::Wavenumber)?;
    let k0 = bounded_word(
        words.k0,
        Field::Wavenumber,
        0x3ff0_0000_0000_0000,
        Profile::Wavenumber,
    )?;
    let first = admit_mode(words, k0, 0)?;
    let second = admit_mode(words, k0, 1)?;
    let third = admit_mode(words, k0, 2)?;
    let height = fixed::add3(first.amplitude, second.amplitude, third.amplitude)?;
    let slope = fixed::add3(first.slope, second.slope, third.slope)?;
    if height > SCALE / 4 {
        return Err(GeometryRefusal::Unsupported(Profile::HeightEnvelope));
    }
    if slope > 3 * SCALE / 20 {
        return Err(GeometryRefusal::Unsupported(Profile::SlopeEnvelope));
    }
    Ok(Graph {
        words,
        source: None,
        coefficients: [first.coefficients, second.coefficients, third.coefficients],
        k0,
        amplitudes: [first.amplitude, second.amplitude, third.amplitude],
        height,
        slope,
    })
}

fn admit_query(
    graph: Graph,
    words: RayWords,
    requirements: Requirements,
    meter: &mut Meter,
    cancelled: bool,
) -> Result<Query, GeometryRefusal> {
    meter.observed(cancelled)?;
    let first = admit_axis(words, 0, 0x4080_0000_0000_0000)?;
    let second = admit_axis(words, 1, 0x4080_0000_0000_0000)?;
    let third = admit_axis(words, 2, 0x4030_0000_0000_0000)?;
    let origin = [first.0, second.0, third.0];
    let direction = [first.1, second.1, third.1];
    if origin[2].lower <= graph.height {
        return Err(GeometryRefusal::Unsupported(Profile::AboveEnvelope));
    }
    let cutoff = bounded_word(
        words.cutoff,
        Field::Cutoff,
        0x4080_0000_0000_0000,
        Profile::Cutoff,
    )?;
    if words.cutoff >> 63 != 0 && words.cutoff << 1 != 0 {
        return Err(GeometryRefusal::Unsupported(Profile::Cutoff));
    }
    if cutoff.lower != cutoff.upper {
        return Err(GeometryRefusal::Unsupported(Profile::ExactCutoffGrid));
    }
    Ok(Query {
        graph,
        words,
        ray: Ray {
            origin,
            direction,
            cutoff: cutoff.lower,
        },
        requirements,
    })
}

struct AdmittedMode {
    coefficients: [Enclosure; 2],
    amplitude: i128,
    slope: i128,
}

fn admit_mode(
    words: GraphWords,
    k0: Enclosure,
    mode: usize,
) -> Result<AdmittedMode, GeometryRefusal> {
    let first = bounded_word(
        words.height[mode][0],
        Field::Height { mode, phase: 0 },
        0x3fd0_0000_0000_0000,
        Profile::Coefficient,
    )?;
    let second = bounded_word(
        words.height[mode][1],
        Field::Height { mode, phase: 1 },
        0x3fd0_0000_0000_0000,
        Profile::Coefficient,
    )?;
    let a = first.magnitude()? as u128;
    let b = second.magnitude()? as u128;
    let first_square = checked(a.checked_mul(a))?;
    let second_square = checked(b.checked_mul(b))?;
    let squared_sum = checked(first_square.checked_add(second_square))?;
    let squared = checked(squared_sum.checked_mul(2))?;
    let amplitude = sqrt_bounds(squared)?.1;
    if amplitude > i128::MAX as u128 {
        return Err(GeometryRefusal::Capacity);
    }
    let amplitude = amplitude as i128;
    // L1 bounds Euclidean wavevector length; rejection remains conservative.
    let mode_length = i128::from(WAVES[mode][0] + WAVES[mode][1]) * SCALE;
    let slope = Enclosure::point(amplitude)
        .mul(k0)?
        .mul(Enclosure::point(mode_length))?
        .upper;
    Ok(AdmittedMode {
        coefficients: [first, second],
        amplitude,
        slope,
    })
}

fn admit_axis(
    words: RayWords,
    axis: usize,
    origin_bound: u64,
) -> Result<(Enclosure, Enclosure), GeometryRefusal> {
    let origin = bounded_word(
        words.origin[axis],
        Field::Origin(axis),
        origin_bound,
        Profile::Origin,
    )?;
    let direction = bounded_word(
        words.direction[axis],
        Field::Direction(axis),
        0x4000_0000_0000_0000,
        Profile::Direction,
    )?;
    Ok((origin, direction))
}

fn bounded_word(
    word: u64,
    field: Field,
    bound: u64,
    profile: Profile,
) -> Result<Enclosure, GeometryRefusal> {
    let magnitude = word & !(1_u64 << 63);
    if magnitude >> 52 == 2047 {
        return Err(GeometryRefusal::Nonfinite(field));
    }
    if magnitude > bound {
        return Err(GeometryRefusal::Unsupported(profile));
    }
    Ok(decode(word)?)
}

fn positive_word(word: u64, field: Field) -> Result<(), GeometryRefusal> {
    let magnitude = word & !(1_u64 << 63);
    if magnitude >> 52 == 2047 {
        return Err(GeometryRefusal::Nonfinite(field));
    }
    if word >> 63 != 0 || word == 0 {
        return Err(GeometryRefusal::Nonpositive(field));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
