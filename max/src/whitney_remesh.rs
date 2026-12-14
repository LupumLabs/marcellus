use std::{fmt, num::NonZeroU64};

use crate::{RationalValue, ellipsoid_curl::Rational};

mod annulus;
mod geometry;
mod kernel;
mod replay;
mod vacuum;

pub use annulus::{
    PlanarFineField, PlanarHarmonicAmplitude, PlanarHarmonicWitness, PlanarLoopCirculation,
    PlanarMeshLevel, PlanarTimeEdgeError, PlanarTimeEdgeResult, PlanarVacuumEndpoint,
    PlanarVacuumStep, VerifiedPlanarHarmonicTimeEdge, VerifiedPlanarLoopTimeEdge,
};
pub use geometry::PlanarMeshError;

use geometry::{Geometry, OldEdge};
use replay::Columns;

/// One counterclockwise triangle with constant material.
#[derive(Clone, Copy, Debug)]
pub struct PlanarWhitneyTriangle {
    /// Indices in the original vertex directory, in counterclockwise order.
    pub vertices: [usize; 3],
    /// Entries `[xx, xy, yy]` of the symmetric positive definite electric tensor.
    pub electric: [RationalValue; 3],
    /// Positive magnetic energy density multiplier, inherited by both children.
    pub magnetic: RationalValue,
}

/// A conforming planar mesh and one original boundary edge to bisect.
#[derive(Clone, Copy, Debug)]
pub struct PlanarWhitneySplit<'a> {
    /// Original vertex coordinates in integral grid ticks.
    pub vertices: &'a [[i16; 2]],
    /// Original triangles in magnetic coefficient order.
    pub cells: &'a [PlanarWhitneyTriangle],
    /// Either ordering of the endpoint IDs of the boundary edge.
    pub split_edge: [usize; 2],
}

/// Two projected detail columns and two writable correction columns.
///
/// Rows are in registered coarse edge order. Column zero uses the unit median
/// coefficient directed toward the midpoint. Column one uses unit coefficients
/// on both subedges directed toward the midpoint.
#[derive(Clone, Copy, Debug)]
pub struct PlanarWriteWitness<'a> {
    /// The coarse mass projection of the two fine detail columns.
    pub projected: &'a [[RationalValue; 2]],
    /// The correction added to signed old-edge integration on those details.
    pub correction: &'a [[RationalValue; 2]],
}

/// The exact operator data for one bounded planar boundary midpoint split.
#[derive(Debug)]
pub struct PlanarWhitneyRemap {
    geometry: Geometry,
}

impl PlanarWhitneyRemap {
    /// Register a conforming planar mesh with two through sixteen coarse triangles.
    ///
    /// The triangles must be connected across full edges. Each boundary
    /// vertex must have exactly two incident boundary edges.
    ///
    /// The midpoint is appended to the vertex directory. Both children inherit
    /// the parent's materials. Following the split edge around the parent
    /// boundary orders its children. The first replaces the parent in the
    /// fine face directory and the second is appended.
    pub fn register(input: PlanarWhitneySplit<'_>) -> Result<Self, PlanarMeshError> {
        Ok(Self {
            geometry: geometry::register(input)?,
        })
    }

    /// Coarse edges, lexicographically ordered and oriented from lower to higher vertex ID.
    pub fn coarse_edges(&self) -> &[[usize; 2]] {
        &self.geometry.coarse_edges
    }

    /// Fine edges in the same order convention, including the new midpoint ID.
    pub fn fine_edges(&self) -> &[[usize; 2]] {
        &self.geometry.fine_edges
    }

    /// First permitted write radius for each coarse edge in face-dual layers.
    ///
    /// An unchanged edge is protected if any incident face is outside the
    /// halo. The bisected boundary edge is eligible at radius zero.
    pub fn write_release_layers(&self) -> &[usize] {
        &self.geometry.release
    }

    /// Check the original-mass projection and the exact writable map at this radius.
    ///
    /// The dimensionless budget `excess` bounds squared gain by `1 + excess`.
    /// A failed witness leaves the radius uncertified by this call.
    pub fn verify(
        &self,
        radius: usize,
        excess: RationalValue,
        witness: PlanarWriteWitness<'_>,
    ) -> Result<VerifiedPlanarWrite<'_>, PlanarWriteError> {
        self.check_write(radius, excess, witness)
            .map(|(writer, _)| writer)
    }

    /// Certify a coarse return that preserves the evolved fine inner-loop integral.
    ///
    /// The registration must describe an annulus. In addition to the bounded
    /// write checks, the return preserves coarse Gauss charge against inherited
    /// nodal tests.
    pub fn verify_loop_time_edge(
        &self,
        radius: usize,
        excess: RationalValue,
        witness: PlanarWriteWitness<'_>,
    ) -> Result<VerifiedPlanarLoopTimeEdge<'_>, PlanarTimeEdgeError> {
        annulus::verify_loop_time_edge(self, radius, excess, witness)
    }

    /// Certify a coarse return that preserves the fine harmonic amplitude.
    ///
    /// The registration must describe an annulus. The return preserves coarse
    /// Gauss charge against inherited nodal tests, and both harmonic
    /// representatives are verified in the original electric masses.
    pub fn verify_harmonic_time_edge(
        &self,
        radius: usize,
        excess: RationalValue,
        witness: PlanarWriteWitness<'_>,
        harmonic: PlanarHarmonicWitness<'_>,
    ) -> Result<VerifiedPlanarHarmonicTimeEdge<'_>, PlanarTimeEdgeError> {
        annulus::verify_harmonic_time_edge(self, radius, excess, witness, harmonic)
    }

    fn check_write(
        &self,
        radius: usize,
        excess: RationalValue,
        witness: PlanarWriteWitness<'_>,
    ) -> Result<(VerifiedPlanarWrite<'_>, Vec<Columns>), PlanarWriteError> {
        if excess.numerator < 0 {
            return Err(PlanarWriteError::NegativeBudget);
        }
        let edges = self.geometry.coarse_edges.len();
        if witness.projected.len() != edges {
            return Err(PlanarWriteError::ProjectionShape);
        }
        if witness.correction.len() != edges {
            return Err(PlanarWriteError::CorrectionShape);
        }
        let projected = decode_columns(witness.projected)?;
        let correction = decode_columns(witness.correction)?;
        let mass_error = replay::verify(
            &self.geometry,
            radius,
            word(excess),
            &projected,
            &correction,
        )?;
        let writer = VerifiedPlanarWrite {
            geometry: &self.geometry,
            radius,
            excess,
            correction,
        };
        Ok((writer, mass_error))
    }
}

/// A checked writable map borrowing its original mesh registration.
#[derive(Debug)]
pub struct VerifiedPlanarWrite<'a> {
    geometry: &'a Geometry,
    radius: usize,
    excess: RationalValue,
    correction: Vec<Columns>,
}

/// Exact coarse coefficients in the registered electric and magnetic orders.
#[derive(Debug)]
pub struct PlanarCoarseField {
    /// Oriented electric edge integrals.
    pub electric: Vec<RationalValue>,
    /// Oriented magnetic face fluxes.
    pub magnetic: Vec<RationalValue>,
}

impl VerifiedPlanarWrite<'_> {
    /// Return the checked face-dual write radius.
    pub const fn radius(&self) -> usize {
        self.radius
    }

    /// Return the checked excess in dimensionless squared gain.
    pub const fn excess(&self) -> RationalValue {
        self.excess
    }

    /// Apply the checked map with exact rational arithmetic.
    ///
    /// Unchanged rows with no correction keep the supplied rational word.
    /// Split fluxes sum with the parent orientation. A range failure returns
    /// an error before exposing any partial result.
    pub fn apply(
        &self,
        electric: &[RationalValue],
        magnetic: &[RationalValue],
    ) -> Result<PlanarCoarseField, PlanarApplyError> {
        if electric.len() != self.geometry.fine_edges.len() {
            return Err(PlanarApplyError::ElectricShape);
        }
        if magnetic.len() != self.geometry.fine.len() {
            return Err(PlanarApplyError::MagneticShape);
        }
        let detail = Self::detail(self.geometry, &self.correction, electric)
            .ok_or(PlanarApplyError::Arithmetic)?;
        let electric =
            Self::apply_electric(&self.geometry.old, &self.correction, electric, detail)?;
        let magnetic = Self::apply_flux(
            self.geometry.coarse.len(),
            self.geometry.split.parent,
            magnetic,
        )?;
        Ok(PlanarCoarseField { electric, magnetic })
    }

    fn apply_electric(
        old: &[OldEdge],
        correction: &[Columns],
        electric: &[RationalValue],
        detail: Columns,
    ) -> Result<Vec<RationalValue>, PlanarApplyError> {
        let mut coarse = reserve(old.len()).ok_or(PlanarApplyError::Allocation)?;
        let mut edge = 0;
        loop {
            if edge == old.len() {
                return Ok(coarse);
            }
            let value = electric_word(old[edge], correction[edge], electric, detail)
                .ok_or(PlanarApplyError::Arithmetic)?;
            coarse.push(value);
            edge += 1;
        }
    }

    fn apply_flux(
        count: usize,
        parent: usize,
        magnetic: &[RationalValue],
    ) -> Result<Vec<RationalValue>, PlanarApplyError> {
        let mut flux = reserve(count).ok_or(PlanarApplyError::Allocation)?;
        let mut cell = 0;
        while cell < count {
            flux.push(magnetic[cell]);
            cell += 1;
        }
        flux[parent] = encode(
            word(magnetic[parent])
                .add(word(magnetic[count]))
                .ok_or(PlanarApplyError::Arithmetic)?,
        )
        .ok_or(PlanarApplyError::Arithmetic)?;
        Ok(flux)
    }

    fn detail(
        geometry: &Geometry,
        correction: &[Columns],
        electric: &[RationalValue],
    ) -> Option<Columns> {
        let mut detail = [Rational::ZERO; 2];
        let split = &geometry.split;
        if Self::detail_is_used(correction, 0) {
            let [left, right] = geometry.injection[split.median];
            let injected = add_trace_term(Rational::ZERO, left, &geometry.old, electric)?;
            let injected = add_trace_term(injected, right, &geometry.old, electric)?;
            detail[0] = word(electric[split.median]).sub(injected)?;
        }
        if Self::detail_is_used(correction, 1) {
            let half = Rational::from_word(1, 2);
            detail[1] = word(electric[split.tail])
                .add(word(electric[split.head]))?
                .mul(half)?;
        }
        Some(detail)
    }

    fn detail_is_used(correction: &[Columns], column: usize) -> bool {
        let mut edge = 0;
        while edge < correction.len() {
            if !correction[edge][column].same(Rational::ZERO) {
                return true;
            }
            edge += 1;
        }
        false
    }
}

/// A failure to establish the submitted bounded-write certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarWriteError {
    /// The squared excess budget is negative.
    NegativeBudget,
    /// The projected detail table has the wrong number of coarse rows.
    ProjectionShape,
    /// The writable detail table has the wrong number of coarse rows.
    CorrectionShape,
    /// A projected detail fails the original-mass equation.
    ProjectionMismatch {
        /// Original edge row.
        edge: usize,
        /// Projected detail column.
        detail: usize,
    },
    /// The original electric mass projection fails to preserve circulation.
    GlobalCurl {
        /// Original face row.
        cell: usize,
        /// Projected detail column.
        detail: usize,
    },
    /// The writable correction changes an original circulation.
    CorrectionCurl {
        /// Original face row.
        cell: usize,
        /// Correction detail column.
        detail: usize,
    },
    /// The writable correction changes a protected exterior coefficient.
    ExteriorWrite {
        /// Original edge row.
        edge: usize,
    },
    /// The submitted operator's squared gain exceeds the budget.
    Budget,
    /// Exact witness replay exceeded the working arithmetic range.
    Arithmetic,
    /// Allocation for bounded replay scratch failed.
    Allocation,
}

impl fmt::Display for PlanarWriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NegativeBudget => f.write_str("planar squared excess budget is negative"),
            Self::ProjectionShape => f.write_str("planar projection has the wrong row count"),
            Self::CorrectionShape => f.write_str("planar correction has the wrong row count"),
            Self::ProjectionMismatch { edge, detail } => {
                write!(f, "planar mass residual at edge {edge}, detail {detail}")
            }
            Self::GlobalCurl { cell, detail } => {
                write!(
                    f,
                    "planar projection changes circulation at cell {cell}, detail {detail}"
                )
            }
            Self::CorrectionCurl { cell, detail } => {
                write!(
                    f,
                    "planar correction changes circulation at cell {cell}, detail {detail}"
                )
            }
            Self::ExteriorWrite { edge } => {
                write!(f, "planar correction writes exterior edge {edge}")
            }
            Self::Budget => f.write_str("planar correction exceeds the squared gain budget"),
            Self::Arithmetic => f.write_str("planar replay exceeded its exact arithmetic range"),
            Self::Allocation => f.write_str("could not allocate planar replay scratch"),
        }
    }
}

impl std::error::Error for PlanarWriteError {}

/// A failure to apply the checked map in its exact coefficient format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarApplyError {
    /// The electric input does not match the fine edge count.
    ElectricShape,
    /// The magnetic input does not match the fine face count.
    MagneticShape,
    /// Arithmetic or a result coefficient exceeded its exact working range.
    Arithmetic,
    /// Allocation for the coarse field failed.
    Allocation,
}

impl fmt::Display for PlanarApplyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ElectricShape => "planar electric input has the wrong edge count",
            Self::MagneticShape => "planar magnetic input has the wrong face count",
            Self::Arithmetic => "planar application exceeded its exact coefficient range",
            Self::Allocation => "could not allocate planar coarse coefficients",
        })
    }
}

impl std::error::Error for PlanarApplyError {}

fn add_trace_term(
    sum: Rational,
    term: Option<(usize, i8)>,
    old: &[OldEdge],
    electric: &[RationalValue],
) -> Option<Rational> {
    match term {
        Some((edge, numerator)) => {
            let value = old_value(old[edge], electric)?;
            let weight = Rational::from_word(i64::from(numerator), 2);
            sum.add(weight.mul(value)?)
        }
        None => Some(sum),
    }
}

fn electric_word(
    old: OldEdge,
    [left, right]: Columns,
    electric: &[RationalValue],
    [median, halves]: Columns,
) -> Option<RationalValue> {
    match old {
        OldEdge::Copy(fine) if left.same(Rational::ZERO) && right.same(Rational::ZERO) => {
            Some(electric[fine])
        }
        _ => {
            let base = old_value(old, electric)?;
            encode(kernel::apply_row(base, left, right, median, halves)?)
        }
    }
}

fn old_value(old: OldEdge, electric: &[RationalValue]) -> Option<Rational> {
    match old {
        OldEdge::Copy(fine) => Some(word(electric[fine])),
        OldEdge::Split { tail, head } => word(electric[tail]).sub(word(electric[head])),
    }
}

fn decode_columns(values: &[[RationalValue; 2]]) -> Result<Vec<Columns>, PlanarWriteError> {
    let mut columns = reserve(values.len()).ok_or(PlanarWriteError::Allocation)?;
    let mut index = 0;
    while index < values.len() {
        let [left, right] = values[index];
        columns.push([word(left), word(right)]);
        index += 1;
    }
    Ok(columns)
}

fn word(value: RationalValue) -> Rational {
    Rational::from_word(value.numerator, value.denominator.get())
}

fn encode(value: Rational) -> Option<RationalValue> {
    let (numerator, denominator) = value.to_word()?;
    Some(RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator)?,
    })
}

fn reserve<T>(size: usize) -> Option<Vec<T>> {
    let mut values = Vec::new();
    match values.try_reserve_exact(size) {
        Ok(()) => Some(values),
        Err(_) => None,
    }
}

fn filled<T: Copy>(size: usize, value: T) -> Option<Vec<T>> {
    let mut values = reserve(size)?;
    let mut index = 0;
    while index < size {
        values.push(value);
        index += 1;
    }
    Some(values)
}

mod observation;

pub use observation::{
    CapturedPlanarLoop, CapturedPlanarLoopWord, PlanarLoopEstimates, PlanarLoopObservationError,
    PlanarLoopObservationWitness, PlanarLoopPrefixEstimate, PlanarLoopRetention, PlanarLoopWord,
    PlanarLoopWordError, PlanarLoopWordEstimates, PlanarLoopWordRetention,
    VerifiedPlanarLoopObservation, VerifiedPlanarLoopWord,
};
