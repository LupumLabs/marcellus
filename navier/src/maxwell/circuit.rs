use super::error::{finite, zeros};
use super::{CurrentState, Error, FaceState, Field, Power, Stage};
use alloc::vec::Vec;

/// Positive Cartesian normal, directed from a face's tail to its head.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axis {
    /// Positive x normal.
    X,
    /// Positive y normal.
    Y,
    /// Positive z normal.
    Z,
}
impl Axis {
    fn cross(self, b: [f64; 3]) -> [f64; 3] {
        match self {
            Self::X => [0.0, -b[2], b[1]],
            Self::Y => [b[2], 0.0, -b[0]],
            Self::Z => [-b[1], b[0], 0.0],
        }
    }
}

/// Endpoint of an oriented current-carrying face.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Node {
    /// Cell in the supplied volume and potential arrays.
    Cell(usize),
    /// Prescribed-potential electrode in its separate potential array.
    Electrode(usize),
}

/// Orthogonal dual segment with a caller-supplied scalar material law.
///
/// Distances and areas are metres and square metres, conductivity is S/m.
/// `axis` points tail to head, including across a periodic seam. The caller
/// supplies the geometry and lists each physical face once. Parallel electrical
/// paths are permitted.
#[derive(Debug, Clone, Copy)]
pub struct Face {
    /// Tail of positive current.
    pub tail: Node,
    /// Head of positive current.
    pub head: Node,
    /// Positive Cartesian face normal.
    pub axis: Axis,
    /// Potential sampling distance, in metres.
    pub distance: f64,
    /// Physical face area, in square metres.
    pub area: f64,
    /// Positive scalar conductivity on this face, in S/m.
    pub conductivity: f64,
}

/// Caller-selected storage bounds. Work is linear in cells, electrodes and faces.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// Maximum cell count.
    pub cells: usize,
    /// Maximum electrode count.
    pub electrodes: usize,
    /// Maximum face count.
    pub faces: usize,
}

/// Ordered fields supplied by the caller.
///
/// Velocity and imposed induction are one full vector per face. The normal
/// current on each face contributes the component along that face's axis.
/// A shared offset on cell and electrode potentials preserves currents in
/// real arithmetic.
#[derive(Debug, Clone, Copy)]
pub struct Inputs<'a> {
    /// Cell potentials, in volts.
    pub cell_potential: &'a [f64],
    /// Prescribed electrode potentials, in volts.
    pub electrode_potential: &'a [f64],
    /// Collocated face velocity vectors, in m/s.
    pub velocity: &'a [[f64; 3]],
    /// Collocated imposed magnetic induction vectors, in teslas.
    pub magnetic_induction: &'a [[f64; 3]],
}

/// Immutable admitted geometry; missing exterior faces mean zero normal current.
#[derive(Debug)]
pub struct Circuit {
    volumes: Vec<f64>,
    electrodes: usize,
    faces: Vec<Face>,
    conductance: Vec<f64>,
}
impl Circuit {
    /// Admit the entire circuit without mutating caller-owned fields.
    ///
    /// Every represented face is conducting. An insulating face is omitted.
    /// Conductance `sigma * area / distance` and dual volume `area * distance`
    /// must both be positive and finite with the displayed evaluation order.
    pub fn new(
        volumes: Vec<f64>,
        electrodes: usize,
        faces: Vec<Face>,
        limits: Limits,
    ) -> Result<Self, Error> {
        if volumes.is_empty()
            || volumes.len() > limits.cells
            || electrodes > limits.electrodes
            || faces.len() > limits.faces
        {
            return Err(Error::Capacity);
        }
        for (cell, &volume) in volumes.iter().enumerate() {
            if !positive(volume) || !positive(1.0 / volume) {
                return Err(Error::Volume { cell });
            }
        }
        let mut conductance = zeros(faces.len(), 0.0)?;
        for (i, face) in faces.iter().enumerate() {
            let valid = |node| match node {
                Node::Cell(c) => c < volumes.len(),
                Node::Electrode(e) => e < electrodes,
            };
            if !valid(face.tail)
                || !valid(face.head)
                || face.tail == face.head
                || matches!(
                    (face.tail, face.head),
                    (Node::Electrode(_), Node::Electrode(_))
                )
            {
                return Err(Error::Topology { face: i });
            }
            let g = face.conductivity * face.area / face.distance;
            if ![
                face.distance,
                face.area,
                face.conductivity,
                g,
                face.area * face.distance,
            ]
            .into_iter()
            .all(positive)
            {
                return Err(Error::Material { face: i });
            }
            conductance[i] = g;
        }
        Ok(Self {
            volumes,
            electrodes,
            faces,
            conductance,
        })
    }

    /// Cell volumes, in cubic metres, in the immutable cell order.
    pub fn volumes(&self) -> &[f64] {
        &self.volumes
    }
    /// Face geometry in the immutable face-field order.
    pub fn faces(&self) -> &[Face] {
        &self.faces
    }
    /// Number of prescribed-potential electrodes.
    pub fn electrode_count(&self) -> usize {
        self.electrodes
    }

    /// Evaluate currents, forces and power using the supplied fields.
    ///
    /// All inputs and results must be finite. IEEE-754 cancellation and output
    /// underflow can occur. The result contains measured floating-point
    /// diagnostics from a complete evaluation.
    pub fn evaluate(&self, input: Inputs<'_>) -> Result<CurrentState<'_>, Error> {
        scalars(
            input.cell_potential,
            self.volumes.len(),
            Field::CellPotential,
        )?;
        scalars(
            input.electrode_potential,
            self.electrodes,
            Field::ElectrodePotential,
        )?;
        vectors(input.velocity, self.faces.len(), Field::Velocity)?;
        vectors(
            input.magnetic_induction,
            self.faces.len(),
            Field::MagneticInduction,
        )?;
        let mut rates = zeros(self.volumes.len(), 0.0)?;
        let mut supply = zeros(self.electrodes, 0.0)?;
        let mut states = Vec::new();
        states
            .try_reserve_exact(self.faces.len())
            .map_err(|_| Error::Allocation)?;
        let mut power = Power::default();
        let potential = |node| match node {
            Node::Cell(c) => input.cell_potential[c],
            Node::Electrode(e) => input.electrode_potential[e],
        };
        for (i, face) in self.faces.iter().enumerate() {
            let u = input.velocity[i];
            let b = input.magnetic_induction[i];
            let n_cross_b = face.axis.cross(b);
            // (u cross B) dot n = -u dot (n cross B).
            let motion = finite(-dot(u, n_cross_b) * face.distance, Stage::Current, i)?;
            let electric = finite(
                potential(face.tail) - potential(face.head),
                Stage::Current,
                i,
            )?;
            let voltage = finite(electric + motion, Stage::Current, i)?;
            let current = finite(self.conductance[i] * voltage, Stage::Current, i)?;
            let density = finite(current / face.area, Stage::Current, i)?;
            let integrated_current = finite(current * face.distance, Stage::ForceAndPower, i)?;
            let mut force = [0.0; 3];
            for k in 0..3 {
                force[k] = finite(integrated_current * n_cross_b[k], Stage::ForceAndPower, i)?;
            }
            let ohmic = finite(current * voltage, Stage::ForceAndPower, i)?;
            let electrical = finite(current * electric, Stage::ForceAndPower, i)?;
            let mechanical = finite(dot(u, force), Stage::ForceAndPower, i)?;
            power.ohmic = finite(power.ohmic + ohmic, Stage::PowerSum, i)?;
            power.electrical = finite(power.electrical + electrical, Stage::PowerSum, i)?;
            power.mechanical = finite(power.mechanical + mechanical, Stage::PowerSum, i)?;
            for (node, sign) in [(face.tail, -1.0), (face.head, 1.0)] {
                match node {
                    Node::Cell(c) => {
                        rates[c] = finite(rates[c] + sign * current, Stage::Continuity, c)?
                    }
                    Node::Electrode(e) => {
                        supply[e] = finite(supply[e] - sign * current, Stage::Continuity, e)?
                    }
                }
            }
            states.push(FaceState {
                current,
                density,
                force,
                ohmic,
                electrical,
                mechanical,
            });
        }
        let mut density_rates = zeros(rates.len(), 0.0)?;
        for c in 0..rates.len() {
            density_rates[c] = finite(rates[c] / self.volumes[c], Stage::Continuity, c)?;
        }
        // Admit the diagnostic subtraction too, even when each total is finite.
        finite(
            power.electrical - power.mechanical - power.ohmic,
            Stage::PowerSum,
            0,
        )?;
        Ok(CurrentState {
            circuit: self,
            faces: states,
            rates,
            density_rates,
            supply,
            power,
        })
    }
}
fn positive(x: f64) -> bool {
    x.is_finite() && x > 0.0
}
fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
fn scalars(values: &[f64], expected: usize, field: Field) -> Result<(), Error> {
    if values.len() != expected {
        return Err(Error::Shape {
            field,
            expected,
            actual: values.len(),
        });
    }
    for (index, x) in values.iter().enumerate() {
        if !x.is_finite() {
            return Err(Error::Nonfinite { field, index });
        }
    }
    Ok(())
}
fn vectors(values: &[[f64; 3]], expected: usize, field: Field) -> Result<(), Error> {
    if values.len() != expected {
        return Err(Error::Shape {
            field,
            expected,
            actual: values.len(),
        });
    }
    for (index, x) in values.iter().enumerate() {
        if x.iter().any(|c| !c.is_finite()) {
            return Err(Error::Nonfinite { field, index });
        }
    }
    Ok(())
}
