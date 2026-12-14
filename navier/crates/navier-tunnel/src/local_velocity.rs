mod impedance;
mod impedance_words;
mod point;
mod primal;
mod primal_words;

pub use impedance::{
    LocalVelocityBasisCurrent, LocalVelocityImpedance, LocalVelocityImpedanceError,
};
pub use primal::{LocalVelocityPrimal, LocalVelocityTree};

use core::fmt;

use crate::domain::{FaceConnection, OUTLET, OUTLET_CONDUCTANCE};
use crate::local_velocity_interval::{
    check_local_velocity_interval, current_energy_twice, exact_local_velocity_interval,
    subtract_local_velocity_bounds,
};
use crate::{Domain, Face, LOCAL_VELOCITY_SCALE, LocalVelocityBounds};

const SCALE: i128 = LOCAL_VELOCITY_SCALE as i128;
const OUTLET_WEIGHT: i128 = OUTLET_CONDUCTANCE as i128;
// The captured energy kernel uses twice the resistances 1 and 1/2.
const _: () = assert!(OUTLET_CONDUCTANCE == 2);

/// Signed component in the tunnel's Cartesian frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VelocityComponent {
    X,
    Y,
    Z,
}

/// A named trace in an active voxel, including either side of a shared face.
///
/// The fraction numerators are in `[0, D]`, where `D` is
/// [`LOCAL_VELOCITY_SCALE`]. The point is `origin + size * (cell + fractions / D)`,
/// with the grid's stored binary64 origin and size interpreted exactly.
///
/// At an internal plane, the exact geometric half-open convention selects the
/// higher-index cell with fraction zero on that axis. A certificate covers the
/// explicitly named trace, including the lower voxel at its upper face.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalVelocityTrace {
    pub cell: [usize; 3],
    pub fractions: [u32; 3],
}

/// An exact candidate for one normalized velocity observation.
#[derive(Clone, Copy, Debug)]
pub struct LocalVelocityCandidate<'a> {
    pub domain: &'a Domain,
    pub trace: LocalVelocityTrace,
    /// Correction numerators over [`LOCAL_VELOCITY_SCALE`], in X-fast order.
    /// Provide one entry per voxel. Values in inactive voxels are ignored.
    pub primal: &'a [i64],
    /// Trial dual numerators in the same order and scale. `None` uses zero.
    pub dual: Option<&'a [i64]>,
    /// Proposed nonnegative radius over [`LOCAL_VELOCITY_SCALE`].
    pub radius: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalVelocityError {
    WrongCandidateLength,
    InvalidTrace,
    DifferentPoints,
    ArithmeticRange,
    ScratchAllocation,
    RadiusTooSmall,
}

impl fmt::Display for LocalVelocityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::WrongCandidateLength => "candidate length does not match the tunnel grid",
            Self::InvalidTrace => "trace must select an active cell with valid fractions",
            Self::DifferentPoints => "coarse and fine traces select different physical points",
            Self::ArithmeticRange => "the exact certificate exceeds the supported integer range",
            Self::ScratchAllocation => "could not allocate local velocity verification buffers",
            Self::RadiusTooSmall => "the proposed radius does not cover the residual energy bound",
        })
    }
}

impl std::error::Error for LocalVelocityError {}

/// Certifies a signed component of the exact finite-volume solution at the
/// supplied [`LocalVelocityTrace`], normalized by the positive inlet speed.
/// The primal and dual are unchecked approximations. Their residuals and
/// feasible-current energies are recomputed on the outlet-connected voxel
/// graph before the proposed radius is checked.
pub fn certify_local_velocity(
    candidate: LocalVelocityCandidate<'_>,
    component: VelocityComponent,
) -> Result<LocalVelocityBounds, LocalVelocityError> {
    let domain = candidate.domain;
    let count = domain.grid.cell_count();
    if candidate.primal.len() != count || candidate.dual.is_some_and(|dual| dual.len() != count) {
        return Err(LocalVelocityError::WrongCandidateLength);
    }
    let index = active_trace_index(domain, candidate.trace)?;
    let mut primal_residual = filled(count, 0_i128)?;
    let mut dual_residual = filled(count, 0_i128)?;
    let observation = Observation::new(candidate.trace, component, index);
    let mut center = observation.evaluate(domain, candidate.primal, Some(&mut dual_residual));
    let mut direct_dual_energy = Some(0);
    let mut has_primal_load = false;
    let mut has_dual_load = false;
    // Six faces with widened i64 operands leave each load below 2^68 in
    // magnitude. Summing at most MAX_CELLS loads along the forest fits i128.
    for (index, &stencil) in domain.stencils.iter().enumerate() {
        if stencil == 0 {
            continue;
        }
        let primal = i128::from(candidate.primal[index]);
        let dual = candidate.dual.map_or(0, |values| i128::from(values[index]));
        let r = &mut primal_residual[index];
        let s = &mut dual_residual[index];
        for face in Face::ALL {
            let connection = domain.face_connection(index, face);
            *r += primal_face_numerator(&connection, face, primal, candidate.primal);
            match connection {
                FaceConnection::Shared(neighbor) => {
                    let dual_flux = candidate
                        .dual
                        .map_or(0, |values| i128::from(values[neighbor]))
                        - dual;
                    *s += dual_flux;
                    if index < neighbor {
                        let current = dual_flux + observation.shared_current(index, face, neighbor);
                        direct_dual_energy = add_energy(direct_dual_energy, current, false);
                    }
                }
                FaceConnection::Outlet => {
                    *s -= OUTLET_WEIGHT * dual;
                    let current = -OUTLET_WEIGHT * (dual + observation.weight(index, face));
                    direct_dual_energy = add_energy(direct_dual_energy, current, true);
                }
                FaceConnection::Inlet | FaceConnection::Sealed => {}
            }
        }
        has_primal_load |= *r != 0;
        has_dual_load |= *s != 0;
        // Keep the sign of z^T r in the corrected centre.
        let correction = dual
            .checked_mul(*r)
            .ok_or(LocalVelocityError::ArithmeticRange)?;
        center = center
            .checked_add(correction)
            .ok_or(LocalVelocityError::ArithmeticRange)?;
    }
    let center = i64::try_from(center).map_err(|_| LocalVelocityError::ArithmeticRange)?;
    // A zero load on either side makes the algebraic remainder exactly zero.
    // The unused energy may exceed the range of an integer witness.
    if !has_primal_load || !has_dual_load {
        return Ok(exact_local_velocity_interval(center));
    }
    let (primal_energy, routed_dual_energy) =
        routed_energies(domain, primal_residual, dual_residual)?;
    let primal_energy = primal_energy.ok_or(LocalVelocityError::ArithmeticRange)?;
    // Both currents have divergence s. An unrepresentable alternative need
    // not prevent using the other feasible current.
    let dual_energy = routed_dual_energy
        .into_iter()
        .chain(direct_dual_energy)
        .min()
        .ok_or(LocalVelocityError::ArithmeticRange)?;
    check_local_velocity_interval(center, primal_energy, dual_energy, candidate.radius)
        .ok_or(LocalVelocityError::RadiusTooSmall)
}

/// Certifies the signed coarse-minus-fine difference divided by a common
/// positive inlet speed. Both traces must select the same exact physical point
/// and are observed in the same Cartesian component. Grid coordinates are
/// interpreted as the exact values of their stored binary64 numbers.
pub fn certify_local_velocity_difference(
    coarse: LocalVelocityCandidate<'_>,
    fine: LocalVelocityCandidate<'_>,
    component: VelocityComponent,
) -> Result<LocalVelocityBounds, LocalVelocityError> {
    paired_trace_indices(coarse.domain, coarse.trace, fine.domain, fine.trace)?;
    let coarse = certify_local_velocity(coarse, component)?;
    let fine = certify_local_velocity(fine, component)?;
    Ok(subtract_local_velocity_bounds(coarse, fine))
}

fn paired_trace_indices(
    coarse_domain: &Domain,
    coarse: LocalVelocityTrace,
    fine_domain: &Domain,
    fine: LocalVelocityTrace,
) -> Result<(usize, usize), LocalVelocityError> {
    let coarse_index = active_trace_index(coarse_domain, coarse)?;
    let fine_index = active_trace_index(fine_domain, fine)?;
    if !point::same_point(coarse_domain.grid, coarse, fine_domain.grid, fine) {
        return Err(LocalVelocityError::DifferentPoints);
    }
    Ok((coarse_index, fine_index))
}

// The exact normalized face law in units of 1/D. Widening the candidate
// words before applying it leaves ample room for a sum over six faces.
fn primal_face_numerator(
    connection: &FaceConnection,
    face: Face,
    center: i128,
    primal: &[i64],
) -> i128 {
    let correction = match *connection {
        FaceConnection::Shared(neighbor) => i128::from(primal[neighbor]) - center,
        FaceConnection::Outlet => -OUTLET_WEIGHT * center,
        FaceConnection::Inlet | FaceConnection::Sealed => 0,
    };
    SCALE * i128::from(connection.baseline(face)) + correction
}

fn active_trace_index(
    domain: &Domain,
    trace: LocalVelocityTrace,
) -> Result<usize, LocalVelocityError> {
    if trace.fractions.iter().any(|&n| n > LOCAL_VELOCITY_SCALE) {
        return Err(LocalVelocityError::InvalidTrace);
    }
    domain
        .fluid_index(trace.cell)
        .ok_or(LocalVelocityError::InvalidTrace)
}

struct Observation {
    index: usize,
    faces: [Face; 2],
    weights: [i128; 2],
}

impl Observation {
    fn new(trace: LocalVelocityTrace, component: VelocityComponent, index: usize) -> Self {
        let axis = component as usize;
        let numerator = i128::from(trace.fractions[axis]);
        Self {
            index,
            faces: Face::PAIRS[axis],
            weights: [numerator - SCALE, numerator],
        }
    }

    fn weight(&self, index: usize, face: Face) -> i128 {
        if index == self.index {
            let [lower, upper] = self.faces;
            if face == lower {
                return self.weights[0];
            }
            if face == upper {
                return self.weights[1];
            }
        }
        0
    }

    fn shared_current(&self, from: usize, face: Face, to: usize) -> i128 {
        -self.weight(from, face) + self.weight(to, face.opposite())
    }

    // Evaluate q(c) over D² and add its row coefficients over D to the dual load.
    fn evaluate(
        &self,
        domain: &Domain,
        primal: &[i64],
        mut dual_residual: Option<&mut [i128]>,
    ) -> i128 {
        let index = self.index;
        let center = i128::from(primal[index]);
        let mut value = 0;
        for (face, weight) in self.faces.into_iter().zip(self.weights) {
            let connection = domain.face_connection(index, face);
            value += weight * primal_face_numerator(&connection, face, center, primal);
            if let Some(load) = dual_residual.as_deref_mut() {
                match connection {
                    FaceConnection::Shared(neighbor) => {
                        load[index] -= weight;
                        load[neighbor] += weight;
                    }
                    FaceConnection::Outlet => load[index] -= OUTLET_WEIGHT * weight,
                    FaceConnection::Inlet | FaceConnection::Sealed => {}
                }
            }
        }
        value
    }
}

fn filled<T: Clone>(count: usize, value: T) -> Result<Vec<T>, LocalVelocityError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| LocalVelocityError::ScratchAllocation)?;
    result.resize(count, value);
    Ok(result)
}

fn routed_energies(
    domain: &Domain,
    mut primal: Vec<i128>,
    mut dual: Vec<i128>,
) -> Result<(Option<u128>, Option<u128>), LocalVelocityError> {
    let GroundedTree { parent, order } = GroundedTree::build(domain)?;
    let ground = domain.grid.cell_count();
    let mut primal_energy = Some(0);
    let mut dual_energy = Some(0);
    // Each subtree sum is its current towards the parent. The difference
    // between that current and the incoming child currents is the node load.
    for index in order.into_iter().rev() {
        let parent = parent[index];
        let outlet_edge = parent == ground;
        if !outlet_edge {
            primal[parent] += primal[index];
            dual[parent] += dual[index];
        }
        primal_energy = add_energy(primal_energy, primal[index], outlet_edge);
        dual_energy = add_energy(dual_energy, dual[index], outlet_edge);
    }
    Ok((primal_energy, dual_energy))
}

// The outlet-rooted forest forms one tree after appending ground. Every
// active cell reaches this tree by the invariant maintained by `Domain`.
struct GroundedTree {
    parent: Vec<usize>,
    order: Vec<usize>,
}

impl GroundedTree {
    fn build(domain: &Domain) -> Result<Self, LocalVelocityError> {
        let ground = domain.grid.cell_count();
        let mut parent = filled(ground, usize::MAX)?;
        let mut order = Vec::new();
        order
            .try_reserve_exact(ground)
            .map_err(|_| LocalVelocityError::ScratchAllocation)?;
        for (index, &stencil) in domain.stencils.iter().enumerate() {
            if stencil & OUTLET != 0 {
                parent[index] = ground;
                order.push(index);
            }
        }
        let mut next = 0;
        while next < order.len() {
            let index = order[next];
            next += 1;
            for face in Face::ALL {
                if let FaceConnection::Shared(neighbor) = domain.face_connection(index, face)
                    && parent[neighbor] == usize::MAX
                {
                    parent[neighbor] = index;
                    order.push(neighbor);
                }
            }
        }
        Ok(Self { parent, order })
    }
}

fn add_energy(total: Option<u128>, current: i128, outlet_edge: bool) -> Option<u128> {
    let total = total?;
    if current == 0 {
        return Some(total);
    }
    let magnitude = u64::try_from(current.unsigned_abs()).ok()?;
    total.checked_add(current_energy_twice(magnitude, outlet_edge)?)
}
