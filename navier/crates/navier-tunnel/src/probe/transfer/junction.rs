use super::field::{Cell, FaceRates, Geometry, TraceField, commanded_rates};
use super::interval::{AffineEnvelope, Interval};
use super::junction_words::{EdgeRates, RateWindow, check_edge};
use super::{FirstGateEpisode, FirstGateField, TransferFailure, TransferWork};
use crate::domain::FaceConnection;
use crate::{Domain, Face, VelocityComponent};

/// A named interior edge and bounds on the location and clock of a live contact.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EdgeJunctionContact {
    /// Incident voxel on the lower side of both planes.
    pub lower_cell: [usize; 3],
    /// Axis parallel to the edge.
    pub along: VelocityComponent,
    /// Coordinate along the edge in metres, strictly inside the voxel interval.
    pub along_m: [f64; 2],
    /// Bounds on the absolute physical time of the same contact.
    pub time_s: [f64; 2],
}

/// A shared face and its commanded normal rate in the positive axis direction.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EdgeJunctionNormal {
    pub lower_cell: [usize; 3],
    pub upper_cell: [usize; 3],
    pub positive_face: Face,
    pub rate_m_s: [f64; 2],
}

/// One of the four incident voxels and whether its affine flow enters it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdgeJunctionSector {
    pub cell: [usize; 3],
    pub enters: bool,
}

/// Evidence about immediate open-sector continuations at the named contact.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EdgeJunctionCertificate {
    contact_m: [[f64; 2]; 3],
    time_s: [f64; 2],
    outgoing_hold: usize,
    axial_speed_lower_m_s: f64,
    normals: [EdgeJunctionNormal; 4],
    sectors: [EdgeJunctionSector; 4],
}

impl EdgeJunctionCertificate {
    pub fn contact_m(&self) -> [[f64; 2]; 3] {
        self.contact_m
    }

    pub fn time_s(&self) -> [f64; 2] {
        self.time_s
    }

    pub fn outgoing_hold(&self) -> usize {
        self.outgoing_hold
    }

    /// Common lower bound on the axial speed in all four traces at contact.
    pub fn axial_speed_lower_m_s(&self) -> f64 {
        self.axial_speed_lower_m_s
    }

    /// First incident axis at the lower and upper sides of the second, then
    /// second axis at the lower and upper sides of the first. Axes are in X, Y, Z order.
    pub fn normals(&self) -> &[EdgeJunctionNormal; 4] {
        &self.normals
    }

    /// Lower/lower, upper/lower, lower/upper, upper/upper on the two incident axes.
    pub fn sectors(&self) -> &[EdgeJunctionSector; 4] {
        &self.sectors
    }
}

/// Refusal to certify the local edge continuations from this evidence.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum EdgeJunctionError {
    InvalidEpisode,
    InvalidContact,
    UnresolvedClock,
    InactiveSector {
        cell: [usize; 3],
    },
    Evidence(TransferFailure),
    /// Rate bounds in certificate normal order, with at least one containing zero.
    UnresolvedNormals {
        rate_bounds_m_s: [[f64; 2]; 4],
    },
    NoStrictSector,
}

impl core::fmt::Display for EdgeJunctionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "edge junction refused ({self:?})")
    }
}

impl std::error::Error for EdgeJunctionError {}

/// Certifies all immediate strict open-sector continuations at a live edge.
///
/// The caller supplies the fact of first arrival at the named edge and the
/// outward bounds on its absolute time and remaining coordinate. The checker
/// establishes the local classification for every contact within those bounds,
/// using the same stationary graph field and one outgoing hold. A singleton at
/// a command tick uses the new hold. The entire time interval must precede the
/// end of that hold. The contact must lie inside the corridor and before the
/// finish, with four active incident voxels and a positive axial floor in all
/// four traces. All four shared normals must be bounded strictly away from zero.
/// The certificate covers positive-time local arcs from the contact.
pub fn certify_edge_junction(
    episode: FirstGateEpisode<'_>,
    field: FirstGateField<'_>,
    contact: EdgeJunctionContact,
) -> Result<EdgeJunctionCertificate, EdgeJunctionError> {
    episode
        .validate()
        .map_err(|_| EdgeJunctionError::InvalidEpisode)?;
    let time = Interval::new(contact.time_s[0], contact.time_s[1])
        .filter(|time| time.lower >= 0.0)
        .ok_or(EdgeJunctionError::InvalidContact)?;
    let outgoing_hold = episode
        .holds
        .partition_point(|hold| hold.until_s <= time.lower);
    let hold = episode
        .holds
        .get(outgoing_hold)
        .filter(|hold| time.upper < hold.until_s)
        .ok_or(EdgeJunctionError::UnresolvedClock)?;

    let [along, first, second] = match contact.along {
        VelocityComponent::X => [0, 1, 2],
        VelocityComponent::Y => [1, 0, 2],
        VelocityComponent::Z => [2, 0, 1],
    };
    let geometry = Geometry::new(field.domain.grid()).map_err(EdgeJunctionError::Evidence)?;
    let low_low = contact.lower_cell;
    if !field.domain.is_fluid(low_low) {
        return Err(EdgeJunctionError::InactiveSector { cell: low_low });
    }
    let mut high_low = low_low;
    high_low[first] += 1;
    let mut low_high = low_low;
    low_high[second] += 1;
    let mut high_high = high_low;
    high_high[second] += 1;
    let cells = [low_low, high_low, low_high, high_high];
    for cell in [high_low, low_high, high_high] {
        if !field.domain.is_fluid(cell) {
            return Err(EdgeJunctionError::InactiveSector { cell });
        }
    }

    let lower_bounds = geometry.cell_bounds(low_low);
    let along_coordinate = Interval::new(contact.along_m[0], contact.along_m[1])
        .filter(|x| lower_bounds[along][0] < x.lower && x.upper < lower_bounds[along][1])
        .ok_or(EdgeJunctionError::InvalidContact)?;
    let mut position = lower_bounds.map(|bounds| Interval::point(bounds[1]));
    position[along] = along_coordinate;
    if position[0].upper >= episode.finish_x_m
        || position
            .iter()
            .zip(episode.corridor_m)
            .any(|(x, [lo, hi])| x.lower <= lo || x.upper >= hi)
    {
        return Err(EdgeJunctionError::InvalidContact);
    }

    let mut traces =
        TraceField::new(field, episode.inlet_speed_m_s).map_err(EdgeJunctionError::Evidence)?;
    let mut work = TransferWork::default();
    let mut rates = [[[Interval::point(0.0); 2]; 3]; 4];
    let mut axial_floor = f64::INFINITY;
    for (cell, rates) in cells.into_iter().zip(&mut rates) {
        *rates = traces
            .rates(cell, &mut work)
            .and_then(|rates| commanded_rates(rates, hold.lateral_velocity_m_s))
            .map_err(EdgeJunctionError::Evidence)?;
        let bounds = geometry.cell_bounds(cell)[0];
        let envelope = AffineEnvelope::new(bounds, rates[0].map(|rate| rate.lower));
        for x in position[0].endpoints() {
            let speed =
                envelope
                    .and_then(|flow| flow.velocity(x))
                    .ok_or(EdgeJunctionError::Evidence(
                        TransferFailure::ArithmeticRange,
                    ))?;
            axial_floor = axial_floor.min(speed.lower);
        }
    }
    if axial_floor <= 0.0 {
        return Err(EdgeJunctionError::Evidence(
            TransferFailure::NonpositiveAxialSpeed {
                lower_m_s: axial_floor,
            },
        ));
    }

    let normals = [
        shared_normal(field.domain, &cells, &rates, first, 0, 1)?,
        shared_normal(field.domain, &cells, &rates, first, 2, 3)?,
        shared_normal(field.domain, &cells, &rates, second, 0, 2)?,
        shared_normal(field.domain, &cells, &rates, second, 1, 3)?,
    ];
    let rate_bounds_m_s = normals.map(|normal| normal.rate_m_s);
    let [first_low, first_high, second_low, second_high] = rate_bounds_m_s.map(rate_words);
    let sectors = check_edge(EdgeRates {
        first_low,
        first_high,
        second_low,
        second_high,
    })
    .ok_or(EdgeJunctionError::UnresolvedNormals { rate_bounds_m_s })?;
    let enters = [
        sectors.low_low,
        sectors.high_low,
        sectors.low_high,
        sectors.high_high,
    ];
    if !enters.into_iter().any(|enters| enters) {
        return Err(EdgeJunctionError::NoStrictSector);
    }
    Ok(EdgeJunctionCertificate {
        contact_m: position.map(Interval::endpoints),
        time_s: time.endpoints(),
        outgoing_hold,
        axial_speed_lower_m_s: axial_floor,
        normals,
        sectors: core::array::from_fn(|i| EdgeJunctionSector {
            cell: cells[i],
            enters: enters[i],
        }),
    })
}

fn shared_normal(
    domain: &Domain,
    cells: &[Cell; 4],
    rates: &[FaceRates; 4],
    axis: usize,
    low: usize,
    high: usize,
) -> Result<EdgeJunctionNormal, EdgeJunctionError> {
    let positive_face = Face::PAIRS[axis][1];
    let lower_cell = cells[low];
    let upper_cell = cells[high];
    let lo = domain.fluid_index(lower_cell).unwrap();
    let hi = domain.fluid_index(upper_cell).unwrap();
    if !matches!(domain.face_connection(lo, positive_face), FaceConnection::Shared(i) if i == hi) {
        return Err(EdgeJunctionError::Evidence(
            TransferFailure::UnresolvedContinuation {
                face: positive_face,
            },
        ));
    }
    // Both trace enclosures bound the same exact normal by the shared graph
    // edge law. The Y command is common to both views.
    let other = rates[high][axis][0];
    let common =
        rates[low][axis][1]
            .clip(other.lower, other.upper)
            .ok_or(EdgeJunctionError::Evidence(
                TransferFailure::ArithmeticRange,
            ))?;
    Ok(EdgeJunctionNormal {
        lower_cell,
        upper_cell,
        positive_face,
        rate_m_s: common.endpoints(),
    })
}

fn rate_words([lower, upper]: [f64; 2]) -> RateWindow {
    let ordered = |value: f64| {
        let magnitude = value.abs().to_bits() as i64;
        if value.is_sign_negative() {
            -magnitude
        } else {
            magnitude
        }
    };
    RateWindow {
        lower: ordered(lower),
        upper: ordered(upper),
    }
}
