use crate::{Circuit, CurrentState, Error, Face, Node, error::zeros, sum::ExactSum};

use super::HeatCertificateError;

struct Incidences {
    offsets: Vec<usize>,
    faces: Vec<usize>,
}

impl Incidences {
    fn new(circuit: &Circuit) -> Result<Self, HeatCertificateError> {
        let cells = circuit.volumes().len();
        let offset_count = cells
            .checked_add(1)
            .ok_or(HeatCertificateError::Allocation)?;
        let mut offsets =
            zeros(offset_count, 0_usize).map_err(|_| HeatCertificateError::Allocation)?;
        for face in circuit.faces() {
            for node in [face.tail, face.head] {
                if let Node::Cell(cell) = node {
                    offsets[cell + 1] = offsets[cell + 1]
                        .checked_add(1)
                        .ok_or(HeatCertificateError::Allocation)?;
                }
            }
        }
        for cell in 0..cells {
            offsets[cell + 1] = offsets[cell + 1]
                .checked_add(offsets[cell])
                .ok_or(HeatCertificateError::Allocation)?;
        }
        let mut faces = zeros(offsets[cells], 0).map_err(|_| HeatCertificateError::Allocation)?;
        let mut next = zeros(cells, 0).map_err(|_| HeatCertificateError::Allocation)?;
        next.copy_from_slice(&offsets[..cells]);
        for (index, face) in circuit.faces().iter().enumerate() {
            for node in [face.tail, face.head] {
                if let Node::Cell(cell) = node {
                    faces[next[cell]] = index;
                    next[cell] += 1;
                }
            }
        }
        Ok(Self { offsets, faces })
    }

    fn at(&self, cell: usize) -> &[usize] {
        &self.faces[self.offsets[cell]..self.offsets[cell + 1]]
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    Unseen,
    FloatingRoot,
    Face(usize),
}

struct Forest {
    parent: Vec<Parent>,
    order: Vec<usize>,
    floating_start: usize,
}

impl Forest {
    fn new(circuit: &Circuit, incidences: &Incidences) -> Result<Self, HeatCertificateError> {
        let cells = circuit.volumes().len();
        let mut parent =
            zeros(cells, Parent::Unseen).map_err(|_| HeatCertificateError::Allocation)?;
        let mut order = Vec::new();
        order
            .try_reserve_exact(cells)
            .map_err(|_| HeatCertificateError::Allocation)?;

        // Seed all electrode incidences first. Face order breaks ties without
        // collapsing physical faces or the prescribed electrode voltages.
        for (index, face) in circuit.faces().iter().enumerate() {
            match (face.tail, face.head) {
                (Node::Cell(cell), Node::Electrode(_)) | (Node::Electrode(_), Node::Cell(cell))
                    if parent[cell] == Parent::Unseen =>
                {
                    parent[cell] = Parent::Face(index);
                    order.push(cell);
                }
                _ => {}
            }
        }

        let mut forest = Self {
            parent,
            order,
            floating_start: 0,
        };
        let mut visited = 0;
        forest.grow(circuit, incidences, &mut visited);
        forest.floating_start = forest.order.len();
        for cell in 0..cells {
            if forest.parent[cell] == Parent::Unseen {
                forest.parent[cell] = Parent::FloatingRoot;
                forest.order.push(cell);
                forest.grow(circuit, incidences, &mut visited);
            }
        }
        Ok(forest)
    }

    fn grow(&mut self, circuit: &Circuit, incidences: &Incidences, visited: &mut usize) {
        while *visited < self.order.len() {
            let cell = self.order[*visited];
            *visited += 1;
            for &index in incidences.at(cell) {
                if let Node::Cell(next) = other_endpoint(&circuit.faces()[index], cell)
                    && self.parent[next] == Parent::Unseen
                {
                    self.parent[next] = Parent::Face(index);
                    self.order.push(next);
                }
            }
        }
    }

    fn uses(&self, index: usize, face: &Face) -> bool {
        [face.tail, face.head].into_iter().any(
            |node| matches!(node, Node::Cell(cell) if self.parent[cell] == Parent::Face(index)),
        )
    }

    fn check_compatibility(&self, ports: &[f64]) -> Result<(), HeatCertificateError> {
        // Each floating traversal finishes before the next root is added.
        let components = self.order[self.floating_start..]
            .chunk_by(|_, &next| self.parent[next] != Parent::FloatingRoot);
        let mut total = ExactSum::default();
        for cells in components {
            let root = cells[0];
            total.clear();
            for &cell in cells {
                add_word(&mut total, ports[cell], root)?;
            }
            if total.exceeds(0.0) {
                return Err(HeatCertificateError::IncompatiblePorts { cell: root });
            }
        }
        Ok(())
    }
}

fn other_endpoint(face: &Face, cell: usize) -> Node {
    if face.tail == Node::Cell(cell) {
        face.head
    } else {
        debug_assert_eq!(face.head, Node::Cell(cell));
        face.tail
    }
}

fn incident_cell(face: &Face) -> usize {
    match (face.tail, face.head) {
        (Node::Cell(cell), _) | (_, Node::Cell(cell)) => cell,
        _ => unreachable!("admitted face has a cell endpoint"),
    }
}

fn add_word(sum: &mut ExactSum, word: f64, cell: usize) -> Result<(), HeatCertificateError> {
    match sum.add_for_total(word, cell) {
        Ok(()) => Ok(()),
        Err(Error::Allocation) => Err(HeatCertificateError::Allocation),
        Err(_) => Err(HeatCertificateError::WitnessRange { cell }),
    }
}

fn words(sum: &ExactSum, cell: usize) -> Result<impl Iterator<Item = f64>, HeatCertificateError> {
    if sum.total().is_none() {
        return Err(HeatCertificateError::WitnessRange { cell });
    }
    Ok(sum.words())
}

pub(super) fn witness<'a>(
    currents: &'a CurrentState<'_>,
) -> Result<CheckedWitness<'a>, HeatCertificateError> {
    let circuit = currents.circuit();
    let incidences = Incidences::new(circuit)?;
    let forest = Forest::new(circuit, &incidences)?;
    let sums = build_witness(circuit, &forest, None, Some(currents))?;
    Ok(CheckedWitness {
        circuit,
        ports: None,
        sums,
    })
}

pub(super) struct CheckedWitness<'a> {
    circuit: &'a Circuit,
    ports: Option<&'a [f64]>,
    sums: Vec<ExactSum>,
}

impl<'a> CheckedWitness<'a> {
    pub(super) fn circuit(&self) -> &'a Circuit {
        self.circuit
    }

    pub(super) fn ports(&self) -> Option<&'a [f64]> {
        self.ports
    }

    pub(super) fn sums(&self) -> &[ExactSum] {
        &self.sums
    }
}

pub(super) struct PortForest<'a> {
    forest: Forest,
    currents: &'a CurrentState<'a>,
    ports: &'a [f64],
}

impl<'a> PortForest<'a> {
    pub(super) fn new(
        currents: &'a CurrentState<'a>,
        ports: &'a [f64],
    ) -> Result<Self, HeatCertificateError> {
        let circuit = currents.circuit();
        let incidences = Incidences::new(circuit)?;
        let forest = Forest::new(circuit, &incidences)?;
        // Decide exact target existence before trying to represent any tree current.
        forest.check_compatibility(ports)?;
        Ok(Self {
            forest,
            currents,
            ports,
        })
    }

    pub(super) fn seeded_witness(&self) -> Result<CheckedWitness<'a>, HeatCertificateError> {
        let circuit = self.currents.circuit();
        let ports = Some(self.ports);
        let sums = build_witness(circuit, &self.forest, ports, Some(self.currents))?;
        Ok(CheckedWitness {
            circuit,
            ports,
            sums,
        })
    }

    pub(super) fn port_only(self) -> Result<CheckedWitness<'a>, HeatCertificateError> {
        let circuit = self.currents.circuit();
        let ports = Some(self.ports);
        let sums = build_witness(circuit, &self.forest, ports, None)?;
        Ok(CheckedWitness {
            circuit,
            ports,
            sums,
        })
    }
}

fn build_witness(
    circuit: &Circuit,
    forest: &Forest,
    ports: Option<&[f64]>,
    seeds: Option<&CurrentState<'_>>,
) -> Result<Vec<ExactSum>, HeatCertificateError> {
    let candidate = witness_candidate(circuit, forest, ports, seeds);
    accept_witness(circuit.faces(), ports, candidate)
}

fn witness_candidate(
    circuit: &Circuit,
    forest: &Forest,
    ports: Option<&[f64]>,
    seeds: Option<&CurrentState<'_>>,
) -> Result<(Vec<ExactSum>, Vec<ExactSum>), HeatCertificateError> {
    let mut witness =
        ExactSum::zeros(circuit.faces().len()).map_err(|_| HeatCertificateError::Allocation)?;
    let mut needs =
        ExactSum::zeros(circuit.volumes().len()).map_err(|_| HeatCertificateError::Allocation)?;
    if let Some(ports) = ports {
        for (cell, &port) in ports.iter().enumerate() {
            add_word(&mut needs[cell], port, cell)?;
        }
    }
    if let Some(currents) = seeds {
        for (index, (face, state)) in circuit.faces().iter().zip(currents.faces()).enumerate() {
            if forest.uses(index, face) {
                continue;
            }
            let current = state.current();
            add_word(&mut witness[index], current, incident_cell(face))?;
            if let Node::Cell(tail) = face.tail {
                add_word(&mut needs[tail], -current, tail)?;
            }
            if let Node::Cell(head) = face.head {
                add_word(&mut needs[head], current, head)?;
            }
        }
    }

    for &cell in forest.order.iter().rev() {
        let need = std::mem::take(&mut needs[cell]);
        match forest.parent[cell] {
            Parent::Face(index) => {
                let face = &circuit.faces()[index];
                let sign = if face.tail == Node::Cell(cell) {
                    1.0
                } else {
                    -1.0
                };
                let parent = other_endpoint(face, cell);
                for word in words(&need, cell)? {
                    add_word(&mut witness[index], sign * word, cell)?;
                    if let Node::Cell(parent) = parent {
                        add_word(&mut needs[parent], word, parent)?;
                    }
                }
            }
            Parent::FloatingRoot => {
                if need.exceeds(0.0) {
                    return Err(HeatCertificateError::WitnessImbalance { cell });
                }
            }
            Parent::Unseen => unreachable!("visitation order contains only discovered cells"),
        }
    }
    Ok((witness, needs))
}

fn accept_witness(
    faces: &[Face],
    ports: Option<&[f64]>,
    candidate: Result<(Vec<ExactSum>, Vec<ExactSum>), HeatCertificateError>,
) -> Result<Vec<ExactSum>, HeatCertificateError> {
    let (witness, mut needs) = candidate?;
    check_witness(faces, &witness, ports, &mut needs)?;
    Ok(witness)
}

fn check_witness(
    faces: &[Face],
    witness: &[ExactSum],
    ports: Option<&[f64]>,
    outflow: &mut [ExactSum],
) -> Result<(), HeatCertificateError> {
    // Rebuild the original cell equations from the circuit and the witness.
    // This pass is independent of the graph built for traversal.
    clear_outflow(outflow);
    if let Some(ports) = ports {
        subtract_ports(ports, outflow)?;
    }
    scatter_faces(faces, witness, outflow)?;
    if let Some(cell) = first_imbalance(outflow) {
        return Err(HeatCertificateError::WitnessImbalance { cell });
    }
    Ok(())
}

fn clear_outflow(outflow: &mut [ExactSum]) {
    let mut cell = 0;
    while cell < outflow.len() {
        outflow[cell].clear();
        cell += 1;
    }
}

fn subtract_ports(ports: &[f64], outflow: &mut [ExactSum]) -> Result<(), HeatCertificateError> {
    let mut cell = 0;
    let mut status = Ok(());
    while cell < ports.len() && status.is_ok() {
        status = add_word(&mut outflow[cell], -ports[cell], cell);
        cell += 1;
    }
    status
}

fn scatter_faces(
    faces: &[Face],
    witness: &[ExactSum],
    outflow: &mut [ExactSum],
) -> Result<(), HeatCertificateError> {
    let mut index = 0;
    let mut status = Ok(());
    while index < faces.len() && status.is_ok() {
        status = scatter_face(&faces[index], &witness[index], outflow);
        index += 1;
    }
    status
}

fn scatter_face(
    face: &Face,
    witness: &ExactSum,
    outflow: &mut [ExactSum],
) -> Result<(), HeatCertificateError> {
    let cell = incident_cell(face);
    if witness.total().is_none() {
        return Err(HeatCertificateError::WitnessRange { cell });
    }
    let mut expansion = witness.words();
    let mut word = expansion.next();
    let mut status = Ok(());
    while let Some(value) = word {
        status = scatter_word(face, value, outflow);
        word = if status.is_ok() {
            expansion.next()
        } else {
            None
        };
    }
    status
}

fn scatter_word(
    face: &Face,
    word: f64,
    outflow: &mut [ExactSum],
) -> Result<(), HeatCertificateError> {
    add_at_endpoint(face.tail, word, outflow)?;
    add_at_endpoint(face.head, -word, outflow)
}

fn add_at_endpoint(
    node: Node,
    word: f64,
    outflow: &mut [ExactSum],
) -> Result<(), HeatCertificateError> {
    match node {
        Node::Cell(cell) => add_word(&mut outflow[cell], word, cell),
        Node::Electrode(_) => Ok(()),
    }
}

fn first_imbalance(outflow: &[ExactSum]) -> Option<usize> {
    let mut cell = 0;
    while cell < outflow.len() && !outflow[cell].exceeds(0.0) {
        cell += 1;
    }
    if cell < outflow.len() {
        Some(cell)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Axis, Inputs, Limits};

    fn circuit(cells: usize, electrodes: usize, edges: &[(Node, Node)]) -> Circuit {
        Circuit::new(
            vec![1.0; cells],
            electrodes,
            edges
                .iter()
                .map(|&(tail, head)| Face {
                    tail,
                    head,
                    axis: Axis::X,
                    distance: 1.0,
                    area: 1.0,
                    conductivity: 1.0,
                })
                .collect(),
            Limits {
                cells,
                electrodes,
                faces: edges.len(),
            },
        )
        .unwrap()
    }

    fn currents<'a>(circuit: &'a Circuit, values: &[f64], electrodes: &[f64]) -> CurrentState<'a> {
        let potential = |node| match node {
            Node::Cell(_) => 0.0,
            Node::Electrode(e) => electrodes[e],
        };
        let velocity: Vec<_> = circuit
            .faces()
            .iter()
            .zip(values)
            .map(|(face, &current)| {
                [
                    0.0,
                    current - (potential(face.tail) - potential(face.head)),
                    0.0,
                ]
            })
            .collect();
        let state = circuit
            .evaluate(Inputs {
                cell_potential: &vec![0.0; circuit.volumes().len()],
                electrode_potential: electrodes,
                velocity: &velocity,
                magnetic_induction: &vec![[0.0, 0.0, 1.0]; values.len()],
            })
            .unwrap();
        assert!(
            state
                .faces()
                .iter()
                .zip(values)
                .all(|(face, &value)| face.current() == value)
        );
        state
    }

    #[test]
    fn anchored_forest_preserves_parallel_and_terminal_edges_in_face_order() {
        use Node::{Cell as C, Electrode as E};
        let circuit = circuit(
            4,
            2,
            &[
                (E(0), C(0)),
                (C(1), E(1)),
                (C(0), C(1)),
                (C(2), C(0)),
                (C(0), C(2)),
                (C(2), C(1)),
                (C(1), E(0)),
                (E(1), C(0)),
            ],
        );
        let current = currents(
            &circuit,
            &[91.0, 92.0, 5.0, 93.0, 7.0, 2.0, 3.0, 11.0],
            &[2.0, -3.0],
        );
        let feasible = witness(&current).unwrap();
        let expected = [-4.0, 4.0, 5.0, 5.0, 7.0, 2.0, 3.0, 11.0];
        for (sum, expected) in feasible.sums().iter().zip(expected) {
            assert_eq!(sum.words().collect::<Vec<_>>(), [expected]);
        }
    }

    #[test]
    fn floating_forest_cancels_three_word_tree_currents_at_the_gauge() {
        use Node::Cell as C;
        let circuit = circuit(
            4,
            0,
            &[
                (C(0), C(1)),
                (C(2), C(0)),
                (C(1), C(2)),
                (C(1), C(2)),
                (C(1), C(2)),
            ],
        );
        let large = 2.0_f64.powi(400);
        let small = 2.0_f64.powi(-400);
        let current = currents(&circuit, &[0.0, 0.0, large, 1.0, small], &[]);
        let mut feasible = witness(&current).unwrap().sums;
        for sum in &feasible[..2] {
            assert_eq!(sum.total(), Some(large));
            assert_eq!(sum.words().collect::<Vec<_>>(), [large, 1.0, small]);
        }
        let mut outflow = ExactSum::zeros(circuit.volumes().len()).unwrap();

        // Corruption of just the seam fails first at the floating gauge.
        feasible[1].clear();
        add_word(&mut feasible[1], large, 0).unwrap();
        assert!(matches!(
            check_witness(circuit.faces(), &feasible, None, &mut outflow),
            Err(HeatCertificateError::WitnessImbalance { cell: 0 })
        ));

        // Rounding both tree currents preserves the gauge equation and both
        // public rounded currents. An independent scan still rejects another row.
        feasible[0].clear();
        add_word(&mut feasible[0], large, 1).unwrap();
        assert!(matches!(
            check_witness(circuit.faces(), &feasible, None, &mut outflow),
            Err(HeatCertificateError::WitnessImbalance { cell: 1 })
        ));
    }

    #[test]
    fn witness_rescan_cancels_an_overflowing_prefix_before_checking_cells() {
        let circuit = circuit(2, 0, &[(Node::Cell(0), Node::Cell(1)); 5]);
        let maximum = f64::MAX;
        let minimum = f64::from_bits(1);
        for unit in [minimum, -minimum] {
            let ports = [unit, -unit];
            let mut witness = ExactSum::zeros(5).unwrap();
            for (face, word) in witness
                .iter_mut()
                .zip([maximum, maximum, -maximum, -maximum, unit])
            {
                add_word(face, word, 0).unwrap();
            }
            let mut outflow = ExactSum::zeros(2).unwrap();
            check_witness(circuit.faces(), &witness, Some(&ports), &mut outflow).unwrap();
            assert!(outflow.iter().all(|row| !row.exceeds(0.0)));

            witness[4].clear();
            assert_eq!(
                check_witness(circuit.faces(), &witness, Some(&ports), &mut outflow),
                Err(HeatCertificateError::WitnessImbalance { cell: 0 })
            );
            assert_eq!(outflow[0].total(), Some(-unit));
            assert_eq!(outflow[1].total(), Some(unit));
        }
    }

    #[test]
    fn checker_refuses_a_nonfinite_word_expansion_before_reading_it() {
        let circuit = circuit(1, 1, &[(Node::Cell(0), Node::Electrode(0))]);
        let mut outflow = [ExactSum::default()];
        let mut too_large = ExactSum::default();
        add_word(&mut too_large, f64::MAX, 0).unwrap();
        add_word(&mut too_large, f64::MAX, 0).unwrap();
        assert!(matches!(
            check_witness(circuit.faces(), &[too_large], None, &mut outflow),
            Err(HeatCertificateError::WitnessRange { cell: 0 })
        ));
    }

    #[test]
    fn witness_range_refusal_precedes_the_first_row_imbalance() {
        let circuit = circuit(
            2,
            1,
            &[
                (Node::Cell(0), Node::Electrode(0)),
                (Node::Electrode(0), Node::Cell(1)),
            ],
        );
        let mut outflow = ExactSum::zeros(2).unwrap();
        let mut witness = ExactSum::zeros(2).unwrap();
        add_word(&mut witness[0], 1.0, 0).unwrap();
        add_word(&mut witness[1], f64::MAX, 1).unwrap();
        add_word(&mut witness[1], f64::MAX, 1).unwrap();

        assert_eq!(
            check_witness(circuit.faces(), &witness, None, &mut outflow),
            Err(HeatCertificateError::WitnessRange { cell: 1 })
        );
        assert_eq!(outflow[0].total(), Some(1.0));
        assert_eq!(outflow[1].total(), Some(0.0));
    }

    #[test]
    fn checker_reports_zero_outflow_that_disagrees_with_the_port() {
        let circuit = circuit(2, 0, &[(Node::Cell(0), Node::Cell(1))]);
        let witness = [ExactSum::default()];
        let mut outflow = ExactSum::zeros(2).unwrap();
        let error =
            check_witness(circuit.faces(), &witness, Some(&[1.0, -1.0]), &mut outflow).unwrap_err();
        assert_eq!(error, HeatCertificateError::WitnessImbalance { cell: 0 });
        assert_eq!(
            error.to_string(),
            "witness outflow differs from prescribed inflow at cell 0"
        );
    }

    #[test]
    fn isolated_cell_changes_witness_scratch_for_the_same_faces() {
        let single = circuit(1, 1, &[(Node::Electrode(0), Node::Cell(0))]);
        let extended = Circuit::new(
            vec![1.0; 2],
            1,
            single.faces().to_vec(),
            Limits {
                cells: 2,
                electrodes: 1,
                faces: 1,
            },
        )
        .unwrap();

        for (circuit, rows) in [(&single, 1), (&extended, 2)] {
            let currents = currents(circuit, &[0.0], &[0.0]);
            let incidences = Incidences::new(circuit).unwrap();
            let forest = Forest::new(circuit, &incidences).unwrap();
            let (witness, scratch) =
                witness_candidate(circuit, &forest, None, Some(&currents)).unwrap();
            assert_eq!(scratch.len(), rows);
            assert_eq!(
                accept_witness(circuit.faces(), None, Ok((witness, scratch)))
                    .unwrap()
                    .len(),
                1,
            );
        }
    }
}
