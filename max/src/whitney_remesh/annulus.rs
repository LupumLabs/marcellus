use std::fmt;

use crate::{RationalValue, ellipsoid_curl::Rational};

use super::{
    OldEdge, PlanarApplyError, PlanarCoarseField, PlanarWhitneyRemap, PlanarWriteError,
    PlanarWriteWitness, VerifiedPlanarWrite, encode, filled,
    geometry::{Cell, Geometry},
    replay, reserve, vacuum, word,
};

/// Electric edge integrals and signed magnetic face fluxes on the registered fine mesh.
#[derive(Clone, Copy, Debug)]
pub struct PlanarFineField<'a> {
    /// Coefficients in the registered fine edge order.
    pub electric: &'a [RationalValue],
    /// Fluxes in the registered fine face order and orientation.
    pub magnetic: &'a [RationalValue],
}

/// Supplied endpoints of one source-free vacuum midpoint step on the fine mesh.
#[derive(Clone, Copy, Debug)]
pub struct PlanarVacuumStep<'a> {
    /// Strictly positive step duration in the units of the registered masses.
    pub duration: RationalValue,
    /// Fine state before the midpoint step.
    pub before: PlanarFineField<'a>,
    /// Fine state after the midpoint step, before the write to the coarse mesh.
    pub after: PlanarFineField<'a>,
}

/// The endpoint of a supplied midpoint step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarVacuumEndpoint {
    /// Fine state before the step.
    Before,
    /// Fine state after the step.
    After,
}

/// Electric harmonic representatives in the original masses.
///
/// Each representative must be curl free, mass orthogonal to all nodal
/// gradients, and have unit counterclockwise circulation around the hole.
#[derive(Clone, Copy, Debug)]
pub struct PlanarHarmonicWitness<'a> {
    /// Representative in the coarse edge order.
    pub coarse: &'a [RationalValue],
    /// Representative in the fine edge order.
    pub fine: &'a [RationalValue],
}

/// Counterclockwise line integral along the inner boundary.
#[derive(Clone, Copy, Debug)]
pub struct PlanarLoopCirculation(RationalValue);

impl PlanarLoopCirculation {
    /// Return the exact signed loop integral.
    pub const fn value(self) -> RationalValue {
        self.0
    }
}

/// Electric mass projection coefficient onto the unit-circulation harmonic field.
#[derive(Clone, Copy, Debug)]
pub struct PlanarHarmonicAmplitude(RationalValue);

impl PlanarHarmonicAmplitude {
    /// Return the exact signed coefficient.
    pub const fn value(self) -> RationalValue {
        self.0
    }
}

/// Fine midpoint replay followed by the registered coarse write.
#[derive(Debug)]
pub struct PlanarTimeEdgeResult<O> {
    /// Signed coarse electric and magnetic coefficients.
    pub coarse: PlanarCoarseField,
    /// Observation on the incoming fine field.
    pub before: O,
    /// Observation on the evolved fine field.
    pub after_midpoint: O,
    /// Observation on the resulting coarse field.
    pub after_coarsening: O,
}

/// A vacuum time edge with a checked literal loop transfer.
#[derive(Debug)]
pub struct VerifiedPlanarLoopTimeEdge<'a>(TimeEdge<'a>);

impl VerifiedPlanarLoopTimeEdge<'_> {
    /// Return the excess in the bound `1 + excess` on squared energy gain.
    pub const fn excess(&self) -> RationalValue {
        self.0.writer.excess()
    }

    /// Check and replay the step, preserving the evolved fine loop integral on return.
    ///
    /// The vacuum step itself may change this observation.
    pub fn apply(
        &self,
        step: PlanarVacuumStep<'_>,
    ) -> Result<PlanarTimeEdgeResult<PlanarLoopCirculation>, PlanarTimeEdgeError> {
        let result = self.0.apply(step)?;
        Ok(PlanarTimeEdgeResult {
            coarse: result.coarse,
            before: PlanarLoopCirculation(result.before),
            after_midpoint: PlanarLoopCirculation(result.after_midpoint),
            after_coarsening: PlanarLoopCirculation(result.after_coarsening),
        })
    }
}

/// A vacuum time edge with a checked harmonic amplitude transfer.
#[derive(Debug)]
pub struct VerifiedPlanarHarmonicTimeEdge<'a>(TimeEdge<'a>);

impl VerifiedPlanarHarmonicTimeEdge<'_> {
    /// Return the excess in the bound `1 + excess` on squared energy gain.
    pub const fn excess(&self) -> RationalValue {
        self.0.writer.excess()
    }

    /// Check and replay the step, preserving harmonic amplitude through both stages.
    pub fn apply(
        &self,
        step: PlanarVacuumStep<'_>,
    ) -> Result<PlanarTimeEdgeResult<PlanarHarmonicAmplitude>, PlanarTimeEdgeError> {
        let result = self.0.apply(step)?;
        Ok(PlanarTimeEdgeResult {
            coarse: result.coarse,
            before: PlanarHarmonicAmplitude(result.before),
            after_midpoint: PlanarHarmonicAmplitude(result.after_midpoint),
            after_coarsening: PlanarHarmonicAmplitude(result.after_coarsening),
        })
    }
}

pub(super) fn verify_loop_time_edge<'mesh>(
    remap: &'mesh PlanarWhitneyRemap,
    radius: usize,
    excess: RationalValue,
    witness: PlanarWriteWitness<'_>,
) -> Result<VerifiedPlanarLoopTimeEdge<'mesh>, PlanarTimeEdgeError> {
    let (writer, rows) = check_annulus_write(remap, radius, excess, witness)?;
    rows.verify(&writer)?;
    Ok(VerifiedPlanarLoopTimeEdge(TimeEdge { writer, rows }))
}

pub(super) fn verify_harmonic_time_edge<'mesh>(
    remap: &'mesh PlanarWhitneyRemap,
    radius: usize,
    excess: RationalValue,
    witness: PlanarWriteWitness<'_>,
    harmonic: PlanarHarmonicWitness<'_>,
) -> Result<VerifiedPlanarHarmonicTimeEdge<'mesh>, PlanarTimeEdgeError> {
    let (writer, cycle) = check_annulus_write(remap, radius, excess, witness)?;
    let geometry = writer.geometry;
    let rows = ObservationRows {
        coarse: harmonic_row(
            PlanarMeshLevel::Coarse,
            geometry.coarse_vertex_count,
            &geometry.coarse_edges,
            &geometry.coarse,
            &cycle.coarse,
            harmonic.coarse,
        )?,
        fine: harmonic_row(
            PlanarMeshLevel::Fine,
            geometry.coarse_vertex_count + 1,
            &geometry.fine_edges,
            &geometry.fine,
            &cycle.fine,
            harmonic.fine,
        )?,
    };
    rows.verify(&writer)?;
    Ok(VerifiedPlanarHarmonicTimeEdge(TimeEdge { writer, rows }))
}

fn check_annulus_write<'mesh>(
    remap: &'mesh PlanarWhitneyRemap,
    radius: usize,
    excess: RationalValue,
    witness: PlanarWriteWitness<'_>,
) -> Result<(VerifiedPlanarWrite<'mesh>, ObservationRows), PlanarTimeEdgeError> {
    let (writer, mass_error) = match remap.check_write(radius, excess, witness) {
        Ok(checked) => checked,
        Err(error) => return Err(PlanarTimeEdgeError::Write(error)),
    };
    let geometry = writer.geometry;
    let rows = ObservationRows::inner_cycle(geometry)?;
    if let Some((vertex, detail)) = first_gauss(
        geometry.coarse_vertex_count,
        &geometry.coarse_edges,
        &mass_error,
    )? {
        return Err(PlanarTimeEdgeError::CoarseGauss { vertex, detail });
    }
    Ok((writer, rows))
}

/// The registered mesh on which a harmonic witness failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarMeshLevel {
    /// The original coarse mesh.
    Coarse,
    /// The fine mesh with the boundary split.
    Fine,
}

/// Failure to certify an annulus writer or replay its vacuum time step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarTimeEdgeError {
    /// The bounded coarse writer did not pass its checks.
    Write(PlanarWriteError),
    /// The coarse field could not be represented or allocated.
    Apply(PlanarApplyError),
    /// The registered domain has no unique inner boundary.
    NotAnnulus,
    /// The write changes charge relative to the original mass projection.
    CoarseGauss {
        /// Original vertex index.
        vertex: usize,
        /// Residual detail column.
        detail: usize,
    },
    /// The harmonic field has the wrong edge count.
    HarmonicShape {
        /// Mesh on which the check failed.
        level: PlanarMeshLevel,
    },
    /// The harmonic field has nonzero signed curl.
    HarmonicCurl {
        /// Mesh on which the check failed.
        level: PlanarMeshLevel,
        /// Registered face index.
        cell: usize,
    },
    /// The harmonic field lacks unit counterclockwise circulation.
    HarmonicPeriod {
        /// Mesh on which the check failed.
        level: PlanarMeshLevel,
    },
    /// The harmonic field has a nonzero mass pairing with a nodal gradient.
    HarmonicGauss {
        /// Mesh on which the check failed.
        level: PlanarMeshLevel,
        /// Registered vertex index.
        vertex: usize,
    },
    /// Fine and coarse observations disagree on an injected coarse edge basis vector.
    ObservationPullback {
        /// Original edge index.
        edge: usize,
    },
    /// The coarse write changes the observation of a fine detail vector.
    ObservationDetail {
        /// Fine detail column.
        detail: usize,
    },
    /// The midpoint duration must be strictly positive.
    NonPositiveDuration,
    /// The electric field has the wrong fine edge count.
    ElectricShape {
        /// Supplied state with the wrong shape.
        endpoint: PlanarVacuumEndpoint,
    },
    /// The magnetic field has the wrong fine face count.
    MagneticShape {
        /// Supplied state with the wrong shape.
        endpoint: PlanarVacuumEndpoint,
    },
    /// The electric midpoint equation fails on a fine edge.
    Ampere {
        /// Registered fine edge index.
        edge: usize,
    },
    /// The magnetic midpoint equation fails on a fine face.
    Faraday {
        /// Registered fine face index.
        cell: usize,
    },
    /// The check or observation exceeded the exact arithmetic range.
    Arithmetic,
    /// Allocation for bounded time-edge scratch failed.
    Allocation,
}

impl fmt::Display for PlanarTimeEdgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Write(error) => error.fmt(f),
            Self::Apply(error) => error.fmt(f),
            Self::NotAnnulus => f.write_str("planar time edge needs a unique inner boundary"),
            Self::CoarseGauss { vertex, detail } => {
                write!(
                    f,
                    "planar write changes charge at vertex {vertex}, detail {detail}"
                )
            }
            Self::HarmonicShape { level } => {
                write!(f, "{level:?} harmonic field has the wrong edge count")
            }
            Self::HarmonicCurl { level, cell } => {
                write!(
                    f,
                    "{level:?} harmonic field has nonzero curl at face {cell}"
                )
            }
            Self::HarmonicPeriod { level } => {
                write!(
                    f,
                    "{level:?} harmonic field must have unit inner-loop circulation"
                )
            }
            Self::HarmonicGauss { level, vertex } => {
                write!(
                    f,
                    "{level:?} harmonic field has nonzero charge at vertex {vertex}"
                )
            }
            Self::ObservationPullback { edge } => {
                write!(
                    f,
                    "planar observations disagree on injected coarse edge {edge}"
                )
            }
            Self::ObservationDetail { detail } => {
                write!(
                    f,
                    "planar write changes the observation on fine detail {detail}"
                )
            }
            Self::NonPositiveDuration => f.write_str("planar vacuum duration must be positive"),
            Self::ElectricShape { endpoint } => {
                write!(
                    f,
                    "{endpoint:?} vacuum electric field has the wrong fine edge count"
                )
            }
            Self::MagneticShape { endpoint } => {
                write!(
                    f,
                    "{endpoint:?} vacuum magnetic field has the wrong fine face count"
                )
            }
            Self::Ampere { edge } => write!(f, "vacuum Ampere residual at fine edge {edge}"),
            Self::Faraday { cell } => write!(f, "vacuum Faraday residual at fine face {cell}"),
            Self::Arithmetic => f.write_str("planar time edge exceeded its exact arithmetic range"),
            Self::Allocation => f.write_str("could not allocate planar time-edge scratch"),
        }
    }
}

impl std::error::Error for PlanarTimeEdgeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Write(error) => Some(error),
            Self::Apply(error) => Some(error),
            _ => None,
        }
    }
}

use PlanarTimeEdgeError::{Allocation, Arithmetic};

#[derive(Debug)]
struct TimeEdge<'a> {
    writer: VerifiedPlanarWrite<'a>,
    rows: ObservationRows,
}

impl TimeEdge<'_> {
    fn apply(
        &self,
        step: PlanarVacuumStep<'_>,
    ) -> Result<PlanarTimeEdgeResult<RationalValue>, PlanarTimeEdgeError> {
        vacuum::verify(self.writer.geometry, step)?;
        let coarse = match self.writer.apply(step.after.electric, step.after.magnetic) {
            Ok(coarse) => coarse,
            Err(error) => return Err(PlanarTimeEdgeError::Apply(error)),
        };
        Ok(PlanarTimeEdgeResult {
            before: observe(&self.rows.fine, step.before.electric)?,
            after_midpoint: observe(&self.rows.fine, step.after.electric)?,
            after_coarsening: observe(&self.rows.coarse, &coarse.electric)?,
            coarse,
        })
    }
}

fn observe(
    row: &[Rational],
    values: &[RationalValue],
) -> Result<RationalValue, PlanarTimeEdgeError> {
    let mut sum = Rational::ZERO;
    let mut edge = 0;
    loop {
        if edge == row.len() {
            return encode(sum).ok_or(Arithmetic);
        }
        let term = row[edge].mul(word(values[edge])).ok_or(Arithmetic)?;
        sum = sum.add(term).ok_or(Arithmetic)?;
        edge += 1;
    }
}

#[derive(Debug)]
struct ObservationRows {
    coarse: Vec<Rational>,
    fine: Vec<Rational>,
}

impl ObservationRows {
    fn inner_cycle(geometry: &Geometry) -> Result<Self, PlanarTimeEdgeError> {
        let cycle = geometry
            .inner_cycle()
            .ok_or(PlanarTimeEdgeError::NotAnnulus)?;
        let mut coarse = reserve(cycle.len()).ok_or(Allocation)?;
        let mut fine = filled(geometry.fine_edges.len(), Rational::ZERO).ok_or(Allocation)?;
        let mut edge = 0;
        while edge < cycle.len() {
            let signed = cycle[edge];
            let coefficient = Rational::from_word(i64::from(signed), 1);
            coarse.push(coefficient);
            match geometry.old[edge] {
                OldEdge::Copy(fine_edge) => fine[fine_edge] = coefficient,
                OldEdge::Split { tail, head } => {
                    fine[tail] = coefficient;
                    fine[head] = Rational::from_word(-i64::from(signed), 1);
                }
            }
            edge += 1;
        }
        Ok(Self { coarse, fine })
    }

    fn verify(&self, writer: &VerifiedPlanarWrite<'_>) -> Result<(), PlanarTimeEdgeError> {
        let geometry = writer.geometry;
        // The injected edges and the two fine details span the fine cochains.
        let pullback = observation_pullback(self.coarse.len(), &self.fine, &geometry.injection)?;
        check_observation_pullback(&self.coarse, &pullback)?;
        let split = geometry.split;
        let fine = [
            self.fine[split.median],
            self.fine[split.tail]
                .add(self.fine[split.head])
                .ok_or(Arithmetic)?,
        ];
        self.check_detail(&writer.correction, 0, fine[0])?;
        self.check_detail(&writer.correction, 1, fine[1])
    }

    fn check_detail(
        &self,
        correction: &[[Rational; 2]],
        detail: usize,
        expected: Rational,
    ) -> Result<(), PlanarTimeEdgeError> {
        let actual = pair_column(&self.coarse, correction, detail).ok_or(Arithmetic)?;
        if !actual.same(expected) {
            return Err(PlanarTimeEdgeError::ObservationDetail { detail });
        }
        Ok(())
    }
}

fn observation_pullback(
    coarse_count: usize,
    fine: &[Rational],
    injection: &[[Option<(usize, i8)>; 2]],
) -> Result<Vec<Rational>, PlanarTimeEdgeError> {
    let mut pullback = filled(coarse_count, Rational::ZERO).ok_or(Allocation)?;
    let mut fine_edge = 0;
    loop {
        if fine_edge == fine.len() {
            return Ok(pullback);
        }
        pull_observation(&mut pullback, injection[fine_edge], fine[fine_edge]).ok_or(Arithmetic)?;
        fine_edge += 1;
    }
}

fn check_observation_pullback(
    coarse: &[Rational],
    pullback: &[Rational],
) -> Result<(), PlanarTimeEdgeError> {
    let mut edge = 0;
    loop {
        if edge == pullback.len() {
            return Ok(());
        }
        if !coarse[edge].same(pullback[edge]) {
            return Err(PlanarTimeEdgeError::ObservationPullback { edge });
        }
        edge += 1;
    }
}

fn pull_observation(
    pullback: &mut [Rational],
    [first, second]: [Option<(usize, i8)>; 2],
    coefficient: Rational,
) -> Option<()> {
    pull_term(pullback, first, coefficient)?;
    pull_term(pullback, second, coefficient)
}

fn pull_term(
    pullback: &mut [Rational],
    term: Option<(usize, i8)>,
    coefficient: Rational,
) -> Option<()> {
    match term {
        Some((edge, numerator)) => {
            let weight = Rational::from_word(i64::from(numerator), 2);
            pullback[edge] = pullback[edge].add(weight.mul(coefficient)?)?;
            Some(())
        }
        None => Some(()),
    }
}

fn harmonic_row(
    level: PlanarMeshLevel,
    vertex_count: usize,
    edges: &[[usize; 2]],
    cells: &[Cell],
    cycle: &[Rational],
    witness: &[RationalValue],
) -> Result<Vec<Rational>, PlanarTimeEdgeError> {
    if witness.len() != edges.len() {
        return Err(PlanarTimeEdgeError::HarmonicShape { level });
    }
    let values = decode_harmonic(witness)?;
    if let Some((cell, _)) = mass_result(replay::first_curl(cells, &values))? {
        return Err(PlanarTimeEdgeError::HarmonicCurl { level, cell });
    }
    let period = pair_column(cycle, &values, 0).ok_or(Arithmetic)?;
    if !period.same(Rational::ONE) {
        return Err(PlanarTimeEdgeError::HarmonicPeriod { level });
    }
    let image = mass_result(replay::mass_image(cells, &values))?;
    if let Some((vertex, _)) = first_gauss(vertex_count, edges, &image)? {
        return Err(PlanarTimeEdgeError::HarmonicGauss { level, vertex });
    }
    let energy = harmonic_energy(values, &image).ok_or(Arithmetic)?;
    let inverse = energy.positive_reciprocal().ok_or(Arithmetic)?;
    normalize_mass_row(&image, inverse)
}

fn decode_harmonic(witness: &[RationalValue]) -> Result<Vec<[Rational; 1]>, PlanarTimeEdgeError> {
    let mut values = reserve(witness.len()).ok_or(Allocation)?;
    let mut edge = 0;
    while edge < witness.len() {
        values.push([word(witness[edge])]);
        edge += 1;
    }
    Ok(values)
}

fn harmonic_energy(values: Vec<[Rational; 1]>, image: &[[Rational; 1]]) -> Option<Rational> {
    let mut energy = Rational::ZERO;
    let mut edge = 0;
    loop {
        if edge == values.len() {
            return Some(energy);
        }
        let term = values[edge][0].mul(image[edge][0])?;
        energy = energy.add(term)?;
        edge += 1;
    }
}

fn normalize_mass_row(
    image: &[[Rational; 1]],
    inverse: Rational,
) -> Result<Vec<Rational>, PlanarTimeEdgeError> {
    let mut row = reserve(image.len()).ok_or(Allocation)?;
    let mut edge = 0;
    loop {
        if edge == image.len() {
            return Ok(row);
        }
        row.push(image[edge][0].mul(inverse).ok_or(Arithmetic)?);
        edge += 1;
    }
}

fn pair_column<const N: usize>(
    row: &[Rational],
    values: &[[Rational; N]],
    column: usize,
) -> Option<Rational> {
    let mut sum = Rational::ZERO;
    let mut edge = 0;
    loop {
        if edge == row.len() {
            return Some(sum);
        }
        sum = sum.add(row[edge].mul(values[edge][column])?)?;
        edge += 1;
    }
}

// Apply the transpose of the vertex-to-edge coboundary to the mass image.
fn first_gauss<const N: usize>(
    vertex_count: usize,
    edges: &[[usize; 2]],
    mass_image: &[[Rational; N]],
) -> Result<Option<(usize, usize)>, PlanarTimeEdgeError> {
    let charges = charge_image(vertex_count, edges, mass_image)?;
    Ok(first_nonzero_charge(&charges))
}

fn charge_image<const N: usize>(
    vertex_count: usize,
    edges: &[[usize; 2]],
    mass_image: &[[Rational; N]],
) -> Result<Vec<[Rational; N]>, PlanarTimeEdgeError> {
    let mut charges = filled(vertex_count, [Rational::ZERO; N]).ok_or(Allocation)?;
    let mut edge = 0;
    loop {
        if edge == edges.len() {
            return Ok(charges);
        }
        scatter_charge(&mut charges, edges[edge], mass_image[edge]).ok_or(Arithmetic)?;
        edge += 1;
    }
}

fn first_nonzero_charge<const N: usize>(charges: &[[Rational; N]]) -> Option<(usize, usize)> {
    let mut vertex = 0;
    loop {
        if vertex == charges.len() {
            return None;
        }
        if let Some(column) = replay::first_nonzero(charges[vertex]) {
            return Some((vertex, column));
        }
        vertex += 1;
    }
}

fn scatter_charge<const N: usize>(
    charges: &mut [[Rational; N]],
    [tail, head]: [usize; 2],
    values: [Rational; N],
) -> Option<()> {
    let mut column = 0;
    loop {
        if column == N {
            return Some(());
        }
        let value = values[column];
        charges[tail][column] = charges[tail][column].sub(value)?;
        charges[head][column] = charges[head][column].add(value)?;
        column += 1;
    }
}

pub(super) fn mass_result<T>(
    result: Result<T, PlanarWriteError>,
) -> Result<T, PlanarTimeEdgeError> {
    match result {
        Ok(value) => Ok(value),
        Err(PlanarWriteError::Allocation) => Err(Allocation),
        Err(PlanarWriteError::Arithmetic) => Err(Arithmetic),
        Err(other) => Err(PlanarTimeEdgeError::Write(other)),
    }
}
