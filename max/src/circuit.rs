use crate::error::{finite, zeros};
use crate::sum::ExactSum;
use crate::{CurrentState, Error, FaceState, Field, Power, Stage};

/// Cartesian component, positive from tail to head on a circuit face.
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

/// Orthogonal dual segment with a caller-supplied scalar conductivity.
///
/// Distances and areas are metres and square metres, conductivity is S/m.
/// `axis` points tail to head, including across a periodic seam. Each physical
/// face must occur once. The caller supplies the physical embedding and face
/// list. [`Circuit::new`] checks endpoint incidence and permits parallel paths.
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

impl Face {
    pub(crate) fn motional_voltage_and_cross(
        &self,
        velocity: [f64; 3],
        magnetic_induction: [f64; 3],
    ) -> (f64, [f64; 3]) {
        let n_cross_b = self.axis.cross(magnetic_induction);
        // (u cross B) dot n = -u dot (n cross B).
        let motion = -dot(velocity, n_cross_b) * self.distance;
        (motion, n_cross_b)
    }
}

/// Caller-selected bounds on the circuit's cell, electrode, and face counts.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// Maximum cell count.
    pub cells: usize,
    /// Maximum electrode count.
    pub electrodes: usize,
    /// Maximum face count.
    pub faces: usize,
}

/// Supplied fields for [`Circuit::evaluate`], in the circuit's fixed orders.
///
/// Supply one finite voltage per cell and electrode and one full, finite
/// velocity and imposed induction vector per face. A face carries the normal
/// current component along its [`Axis`]. Other components come from faces on
/// the other axes.
#[derive(Debug, Clone, Copy)]
pub struct Inputs<'a> {
    /// Cell potentials, in volts, indexed by [`Node::Cell`].
    pub cell_potential: &'a [f64],
    /// Prescribed electrode potentials, in volts, indexed by [`Node::Electrode`].
    pub electrode_potential: &'a [f64],
    /// Collocated Cartesian velocity vectors in face order, in m/s.
    pub velocity: &'a [[f64; 3]],
    /// Collocated imposed magnetic induction vectors in face order, in teslas.
    pub magnetic_induction: &'a [[f64; 3]],
}

/// Immutable geometry for an admitted orthogonal finite-volume current network.
#[derive(Debug)]
pub struct Circuit {
    pub(crate) volumes: Vec<f64>,
    electrodes: usize,
    faces: Vec<Face>,
    pub(crate) conductance: Vec<f64>,
}

struct FaceCurrent {
    electric: f64,
    voltage: f64,
    current: f64,
    n_cross_b: [f64; 3],
}

impl Circuit {
    /// Validate and take ownership of volumes and faces in their supplied order.
    ///
    /// `volumes` is nonempty, in cubic metres. A face joins two distinct cells
    /// or a cell and an electrode. Omit insulating faces to prescribe zero
    /// normal current. Supply each periodic seam once in its positive orientation.
    ///
    /// # Errors
    ///
    /// Returns [`Error`] for counts outside [`Limits`], invalid endpoints,
    /// invalid geometry or material values, or allocation failure. Cell volumes,
    /// their reciprocals, and the computed conductance `sigma * area / distance`
    /// and dual volume `area * distance` must all be positive and finite.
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
    /// Stored positive conductances in siemens, in [`Self::faces`] order.
    ///
    /// The slice exposes the exact binary64 words used by the circuit.
    pub fn conductances(&self) -> &[f64] {
        &self.conductance
    }
    /// Number of prescribed-potential electrodes.
    pub fn electrode_count(&self) -> usize {
        self.electrodes
    }

    /// Evaluate face currents, force, and power at the supplied potentials.
    ///
    /// Positive current flows from tail to head. The result owns its readouts and
    /// borrows this circuit. The face law and power products use binary64.
    /// Charge rates, electrode supplies, and power totals sum those contributions
    /// exactly before rounding. The signed balance combines exact channel totals
    /// before rounding. Work and storage scale with cells, electrodes, and faces.
    /// Use [`Self::solve_potential`] to compute potentials for steady continuity.
    ///
    /// # Errors
    ///
    /// Returns [`Error`] for incorrect input lengths, nonfinite inputs or
    /// arithmetic, or allocation failure. Each physical subtotal in face order
    /// must round finite. The signed balance must round finite after cancellation.
    pub fn evaluate(&self, input: Inputs<'_>) -> Result<CurrentState<'_>, Error> {
        self.evaluate_with_sums(input).map(|(state, _, _)| state)
    }

    /// Keep the exact electrode supplies and face electrical channel for the solve.
    pub(crate) fn evaluate_with_sums(
        &self,
        input: Inputs<'_>,
    ) -> Result<(CurrentState<'_>, Vec<ExactSum>, ExactSum), Error> {
        self.validate_inputs(input)?;
        let mut rate_sums = ExactSum::zeros(self.volumes.len())?;
        let mut supply_sums = ExactSum::zeros(self.electrodes)?;
        let mut states = Vec::new();
        states
            .try_reserve_exact(self.faces.len())
            .map_err(|_| Error::Allocation)?;
        let mut ohmic_sum = ExactSum::default();
        let mut electrical_sum = ExactSum::default();
        let mut mechanical_sum = ExactSum::default();
        self.accumulate_currents(
            input,
            &mut rate_sums,
            Some(&mut supply_sums),
            ExactSum::add,
            |i, face, driving| {
                let FaceCurrent {
                    electric,
                    voltage,
                    current,
                    n_cross_b,
                } = driving;
                let density = finite(current / face.area, Stage::Current, i)?;
                let integrated_current = finite(current * face.distance, Stage::ForceAndPower, i)?;
                let mut force = [0.0; 3];
                for k in 0..3 {
                    force[k] = finite(integrated_current * n_cross_b[k], Stage::ForceAndPower, i)?;
                }
                let ohmic = finite(current * voltage, Stage::ForceAndPower, i)?;
                let electrical = finite(current * electric, Stage::ForceAndPower, i)?;
                let mechanical = finite(dot(input.velocity[i], force), Stage::ForceAndPower, i)?;
                for (sum, contribution) in [
                    (&mut ohmic_sum, ohmic),
                    (&mut electrical_sum, electrical),
                    (&mut mechanical_sum, mechanical),
                ] {
                    sum.add_at(contribution, Stage::PowerSum, i)?;
                }
                states.push(FaceState {
                    current,
                    density,
                    force,
                    ohmic,
                    electrical,
                    mechanical,
                });
                Ok(())
            },
        )?;
        let mut rates = zeros(rate_sums.len(), 0.0)?;
        let mut rate_rounded_toward_zero = zeros(rate_sums.len(), false)?;
        let mut density_rates = zeros(rate_sums.len(), 0.0)?;
        for (c, sum) in rate_sums.into_iter().enumerate() {
            let rate = sum.total().ok_or(Error::Arithmetic {
                stage: Stage::Continuity,
                index: c,
            })?;
            rates[c] = rate;
            rate_rounded_toward_zero[c] = sum.exceeds(rate.abs());
            density_rates[c] = finite(rate / self.volumes[c], Stage::Continuity, c)?;
        }
        let mut supply = zeros(supply_sums.len(), 0.0)?;
        for (e, sum) in supply_sums.iter().enumerate() {
            supply[e] = sum.total().ok_or(Error::Arithmetic {
                stage: Stage::Continuity,
                index: e,
            })?;
        }
        let total_error = || Error::Arithmetic {
            stage: Stage::PowerSum,
            index: 0,
        };
        let power = Power {
            ohmic: ohmic_sum.total().ok_or_else(total_error)?,
            electrical: electrical_sum.total().ok_or_else(total_error)?,
            mechanical: mechanical_sum.total().ok_or_else(total_error)?,
            balance: ExactSum::combine(&[
                (&electrical_sum, false),
                (&mechanical_sum, true),
                (&ohmic_sum, true),
            ])?,
        };
        Ok((
            CurrentState {
                circuit: self,
                faces: states,
                rates,
                rate_rounded_toward_zero,
                density_rates,
                supply,
                power,
            },
            supply_sums,
            electrical_sum,
        ))
    }

    /// Accumulate exact trial face inflows so the solver can add the ideal ports.
    pub(crate) fn accumulate_trial_face_inflows(
        &self,
        input: Inputs<'_>,
        rates: &mut [ExactSum],
    ) -> Result<(), Error> {
        debug_assert_eq!(rates.len(), self.volumes.len());
        for rate in rates.iter_mut() {
            rate.clear();
        }
        self.accumulate_currents(
            input,
            rates,
            None,
            ExactSum::add_for_total,
            |_, _, _| Ok(()),
        )
    }

    fn validate_inputs(&self, input: Inputs<'_>) -> Result<(), Error> {
        scalars(
            input.cell_potential,
            self.volumes.len(),
            Field::CellPotential,
        )?;
        self.validate_fields(
            input.electrode_potential,
            input.velocity,
            input.magnetic_induction,
        )
    }

    pub(crate) fn validate_fields(
        &self,
        electrode_potential: &[f64],
        velocity: &[[f64; 3]],
        magnetic_induction: &[[f64; 3]],
    ) -> Result<(), Error> {
        scalars(
            electrode_potential,
            self.electrodes,
            Field::ElectrodePotential,
        )?;
        vectors(velocity, self.faces.len(), Field::Velocity)?;
        vectors(
            magnetic_induction,
            self.faces.len(),
            Field::MagneticInduction,
        )
    }

    fn accumulate_currents(
        &self,
        input: Inputs<'_>,
        rates: &mut [ExactSum],
        mut supply: Option<&mut [ExactSum]>,
        add_cell_inflow: impl Fn(&mut ExactSum, f64, usize) -> Result<(), Error>,
        mut account_face: impl FnMut(usize, &Face, FaceCurrent) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let potential = |node| match node {
            Node::Cell(c) => input.cell_potential[c],
            Node::Electrode(e) => input.electrode_potential[e],
        };
        for (i, face) in self.faces.iter().enumerate() {
            let (motion, n_cross_b) =
                face.motional_voltage_and_cross(input.velocity[i], input.magnetic_induction[i]);
            let motion = finite(motion, Stage::Current, i)?;
            let electric = finite(
                potential(face.tail) - potential(face.head),
                Stage::Current,
                i,
            )?;
            let voltage = finite(electric + motion, Stage::Current, i)?;
            let current = finite(self.conductance[i] * voltage, Stage::Current, i)?;
            account_face(
                i,
                face,
                FaceCurrent {
                    electric,
                    voltage,
                    current,
                    n_cross_b,
                },
            )?;
            for (node, sign) in [(face.tail, -1.0), (face.head, 1.0)] {
                match node {
                    Node::Cell(c) => add_cell_inflow(&mut rates[c], sign * current, c)?,
                    Node::Electrode(e) => {
                        if let Some(supply) = supply.as_deref_mut() {
                            supply[e].add(-sign * current, e)?;
                        }
                    }
                }
            }
        }
        Ok(())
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

#[cfg(feature = "cert")]
impl Circuit {
    /// Bind the represented conductance words, load, and unit responses to this circuit.
    ///
    /// Preparation scans every old cell row for the base replay and each response
    /// (distinct original faces in arbitrary order) using one temporary row per cell;
    /// subsequent coupled checks reuse these responses for the same load and face set.
    #[allow(clippy::question_mark)] // Keep the allocation ordering in the extraction.
    pub fn prepare_resistance_patch<'a>(
        &'a self,
        load: crate::cert::circuit::ResistanceReplayLoad<'a>,
        units: crate::cert::circuit::ResistanceUnitResponses<'a>,
    ) -> Result<
        crate::cert::circuit::PreparedResistancePatch<'a>,
        crate::cert::circuit::ResistancePatchError,
    > {
        let cells = self.volumes.len();
        match crate::resistance_patch::preflight(
            self.faces.len(),
            cells,
            self.electrodes,
            load,
            units,
        ) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        let mut rows = match zeros(cells, 0_i128) {
            Ok(rows) => rows,
            Err(_) => return Err(crate::cert::circuit::ResistancePatchError::Allocation),
        };
        crate::resistance_patch::admit_original(self, load, units, &mut rows)
    }
}

impl Axis {
    /// Cartesian order of components in a vector.
    pub const ALL: [Self; 3] = [Self::X, Self::Y, Self::Z];

    /// Position of this component in a three-element vector.
    pub const fn index(self) -> usize {
        match self {
            Self::X => 0,
            Self::Y => 1,
            Self::Z => 2,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Axis;

    #[test]
    fn axis_cross_preserves_binary64_lanes_and_signs() {
        const SIGN: u64 = 1 << 63;
        let edge = [1, SIGN, 0].map(f64::from_bits);
        let finite = [-2.0, 3.0, -5.0];
        for (axis, edge_words, finite_result) in [
            (Axis::X, [0, SIGN, SIGN], [0.0, 5.0, 3.0]),
            (Axis::Y, [0, 0, SIGN | 1], [-5.0, 0.0, 2.0]),
            (Axis::Z, [0, 1, 0], [-3.0, -2.0, 0.0]),
        ] {
            assert_eq!(axis.cross(edge).map(f64::to_bits), edge_words, "{axis:?}");
            assert_eq!(
                axis.cross(finite).map(f64::to_bits),
                finite_result.map(f64::to_bits),
                "{axis:?}"
            );
        }
    }
}
