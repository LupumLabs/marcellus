use crate::{Face, Node};

use super::{
    ExactResistanceValue, PreparedResistancePatch, ResistanceEdit, ResistancePatchError,
    ResistancePatchWitness, ResistanceReplayLoad, ResistanceUnitResponses, conductance,
};

const MAX_UNITS: usize = 64;

fn node_in_bounds(node: Node, cells: usize, electrodes: usize) -> bool {
    match node {
        Node::Cell(cell) => cell < cells,
        Node::Electrode(electrode) => electrode < electrodes,
    }
}

fn check_faces(
    faces: &[Face],
    original_conductance: &[f64],
    cells: usize,
    electrodes: usize,
    load: ResistanceReplayLoad<'_>,
) -> Result<(), ResistancePatchError> {
    let mut face = 0;
    while face < faces.len() {
        if !node_in_bounds(faces[face].tail, cells, electrodes)
            || !node_in_bounds(faces[face].head, cells, electrodes)
        {
            return Err(ResistancePatchError::Topology { face });
        }
        if !conductance::matches(
            original_conductance[face].to_bits(),
            load.conductance_numerators[face],
            load.conductance_fraction_bits,
        ) {
            return Err(ResistancePatchError::Conductance { face });
        }
        face += 1;
    }
    Ok(())
}

fn conductance_denominator(load: ResistanceReplayLoad<'_>) -> i128 {
    1_i128 << load.conductance_fraction_bits
}

fn base_potential_at(load: ResistanceReplayLoad<'_>, node: Node) -> i128 {
    match node {
        Node::Cell(cell) => load.base_potential[cell] as i128,
        Node::Electrode(electrode) => load.electrode_potential[electrode] as i128,
    }
}

fn unit_potential_at(
    units: ResistanceUnitResponses<'_>,
    cells: usize,
    slot: usize,
    node: Node,
) -> i128 {
    match node {
        Node::Cell(cell) => units.potential_deltas[slot * cells + cell] as i128,
        Node::Electrode(_) => 0,
    }
}

fn base_current_numerator(faces: &[Face], load: ResistanceReplayLoad<'_>, face: usize) -> i128 {
    let tail = base_potential_at(load, faces[face].tail);
    let head = base_potential_at(load, faces[face].head);
    (load.conductance_numerators[face] as i128)
        * (tail - head + load.motional_voltage[face] as i128)
}

fn unit_current_numerator(
    faces: &[Face],
    load: ResistanceReplayLoad<'_>,
    units: ResistanceUnitResponses<'_>,
    slot: usize,
    face: usize,
) -> i128 {
    let cells = load.base_potential.len();
    let tail = unit_potential_at(units, cells, slot, faces[face].tail);
    let head = unit_potential_at(units, cells, slot, faces[face].head);
    let excitation = if face == units.face_ids[slot] {
        load.voltage_denominator as i128
    } else {
        0
    };
    (load.conductance_numerators[face] as i128) * (tail - head + excitation)
}

fn reset_rows(scratch: &mut [i128]) {
    let mut cell = 0;
    while cell < scratch.len() {
        scratch[cell] = 0;
        cell += 1;
    }
}

fn scatter_face(scratch: &mut [i128], face: &Face, current: i128) {
    // Each row totals represented outflow, which balances the port inflow.
    if let Node::Cell(cell) = face.tail {
        scratch[cell] += current;
    }
    if let Node::Cell(cell) = face.head {
        scratch[cell] -= current;
    }
}

fn scatter_rows(
    faces: &[Face],
    load: ResistanceReplayLoad<'_>,
    units: ResistanceUnitResponses<'_>,
    unit: Option<usize>,
    scratch: &mut [i128],
) {
    // A face numerator has magnitude below 2^56. Even two endpoint
    // contributions per face fit in i128 for any supported slice length.
    let mut face = 0;
    while face < faces.len() {
        let current = match unit {
            Some(slot) => unit_current_numerator(faces, load, units, slot, face),
            None => base_current_numerator(faces, load, face),
        };
        scatter_face(scratch, &faces[face], current);
        face += 1;
    }
}

fn first_bad_row(
    load: ResistanceReplayLoad<'_>,
    unit: Option<usize>,
    scratch: &[i128],
) -> Option<usize> {
    let mut cell = 0;
    while cell < scratch.len() {
        let expected = match unit {
            Some(_) => 0,
            None => load.port_inflow[cell] as i128,
        };
        if scratch[cell] != expected {
            return Some(cell);
        }
        cell += 1;
    }
    None
}

fn check_rows(
    faces: &[Face],
    load: ResistanceReplayLoad<'_>,
    units: ResistanceUnitResponses<'_>,
    unit: Option<usize>,
    scratch: &mut [i128],
) -> Option<usize> {
    reset_rows(scratch);
    scatter_rows(faces, load, units, unit, scratch);
    first_bad_row(load, unit, scratch)
}

fn duplicate_unit_face(face_ids: &[usize], slot: usize, face: usize) -> bool {
    let mut prior = 0;
    while prior < slot {
        if face_ids[prior] == face {
            return true;
        }
        prior += 1;
    }
    false
}

fn check_units(
    faces: &[Face],
    load: ResistanceReplayLoad<'_>,
    units: ResistanceUnitResponses<'_>,
    scratch: &mut [i128],
) -> Result<(), ResistancePatchError> {
    let mut slot = 0;
    while slot < units.face_ids.len() {
        let face = units.face_ids[slot];
        if face >= faces.len() {
            return Err(ResistancePatchError::UnitFace { slot });
        }
        // Prior faces are distinct and in bounds, so this scan costs at most
        // one face pass even for an invalid collection of responses.
        if duplicate_unit_face(units.face_ids, slot, face) {
            return Err(ResistancePatchError::DuplicateUnitFace { slot });
        }
        if let Some(cell) = check_rows(faces, load, units, Some(slot), scratch) {
            return Err(ResistancePatchError::UnitRow { slot, cell });
        }
        slot += 1;
    }
    Ok(())
}

#[allow(clippy::manual_checked_ops, clippy::manual_is_multiple_of)] // Extract the quotient and remainder.
fn units_cover_cells(units: ResistanceUnitResponses<'_>, cells: usize) -> bool {
    let rows = units.face_ids.len();
    let words = units.potential_deltas.len();
    if rows == 0 {
        words == 0
    } else {
        words / rows == cells && words % rows == 0
    }
}

pub(crate) fn preflight(
    faces: usize,
    cells: usize,
    electrodes: usize,
    load: ResistanceReplayLoad<'_>,
    units: ResistanceUnitResponses<'_>,
) -> Result<(), ResistancePatchError> {
    if load.base_potential.len() != cells
        || load.electrode_potential.len() != electrodes
        || load.motional_voltage.len() != faces
        || load.port_inflow.len() != cells
        || load.conductance_numerators.len() != faces
    {
        return Err(ResistancePatchError::LoadShape);
    }
    if load.voltage_denominator == 0 || load.conductance_fraction_bits > 31 {
        return Err(ResistancePatchError::LoadScale);
    }
    if units.face_ids.len() > MAX_UNITS {
        return Err(ResistancePatchError::UnitCount);
    }
    if !units_cover_cells(units, cells) {
        return Err(ResistancePatchError::UnitShape);
    }
    Ok(())
}

#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
pub(super) fn admit<'a>(
    faces: &'a [Face],
    original_conductance: &[f64],
    cells: usize,
    electrodes: usize,
    load: ResistanceReplayLoad<'a>,
    units: ResistanceUnitResponses<'a>,
    scratch: &mut [i128],
) -> Result<PreparedResistancePatch<'a>, ResistancePatchError> {
    if original_conductance.len() != faces.len() || scratch.len() != cells {
        return Err(ResistancePatchError::LoadShape);
    }
    match preflight(faces.len(), cells, electrodes, load, units) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    match check_faces(faces, original_conductance, cells, electrodes, load) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    if let Some(cell) = check_rows(faces, load, units, None, scratch) {
        return Err(ResistancePatchError::BaseRow { cell });
    }
    match check_units(faces, load, units, scratch) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    Ok(PreparedResistancePatch { faces, load, units })
}

fn check_edits(
    prepared: PreparedResistancePatch<'_>,
    edits: &[ResistanceEdit],
    conductance_denominator: i128,
    resistance_denominator: i128,
) -> Result<(), ResistancePatchError> {
    let mut slot = 0;
    while slot < edits.len() {
        let edit = edits[slot];
        if edit.face != prepared.units.face_ids[slot] {
            return Err(ResistancePatchError::EditFace { slot });
        }
        let conductance = prepared.load.conductance_numerators[edit.face] as i128;
        if conductance_denominator * resistance_denominator
            + (edit.resistance_delta as i128) * conductance
            <= 0
        {
            return Err(ResistancePatchError::NonpositiveResistance { slot });
        }
        slot += 1;
    }
    Ok(())
}

fn current_correction_term(
    prepared: PreparedResistancePatch<'_>,
    edit: ResistanceEdit,
    slot: usize,
    face: usize,
) -> i128 {
    let response =
        unit_current_numerator(prepared.faces, prepared.load, prepared.units, slot, face);
    (edit.resistance_delta as i128) * (edit.current as i128) * response
}

fn current_correction(
    prepared: PreparedResistancePatch<'_>,
    edits: &[ResistanceEdit],
    face: usize,
) -> i128 {
    let mut total = 0;
    let mut column = 0;
    while column < edits.len() {
        total += current_correction_term(prepared, edits[column], column, face);
        column += 1;
    }
    total
}

fn coupled_row_matches(
    prepared: PreparedResistancePatch<'_>,
    witness: ResistancePatchWitness<'_>,
    slot: usize,
) -> bool {
    let edit = witness.edits[slot];
    let conductance = conductance_denominator(prepared.load);
    let voltage = prepared.load.voltage_denominator as i128;
    let resistance = witness.resistance_denominator as i128;
    let current = witness.current_denominator as i128;
    // The initial term is below 2^126 in magnitude. The correction
    // has at most 64 terms below 2^118 in magnitude.
    let lhs = (edit.current as i128) * resistance * conductance * voltage
        + current_correction(prepared, witness.edits, edit.face);
    let rhs =
        base_current_numerator(prepared.faces, prepared.load, edit.face) * resistance * current;
    lhs == rhs
}

fn check_equations(
    prepared: PreparedResistancePatch<'_>,
    witness: ResistancePatchWitness<'_>,
) -> Result<(), ResistancePatchError> {
    let mut slot = 0;
    while slot < witness.edits.len() {
        if !coupled_row_matches(prepared, witness, slot) {
            return Err(ResistancePatchError::Coupling { slot });
        }
        slot += 1;
    }
    Ok(())
}

#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
pub(super) fn verify(
    prepared: PreparedResistancePatch<'_>,
    witness: ResistancePatchWitness<'_>,
) -> Result<(), ResistancePatchError> {
    let edits = witness.edits;
    if edits.len() != prepared.units.face_ids.len() {
        return Err(ResistancePatchError::WitnessShape);
    }
    if witness.resistance_denominator == 0 || witness.current_denominator == 0 {
        return Err(ResistancePatchError::WitnessScale);
    }
    match check_edits(
        prepared,
        edits,
        conductance_denominator(prepared.load),
        witness.resistance_denominator as i128,
    ) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    check_equations(prepared, witness)
}

pub(super) fn current(
    prepared: PreparedResistancePatch<'_>,
    witness: ResistancePatchWitness<'_>,
    face: usize,
) -> ExactResistanceValue {
    let conductance = conductance_denominator(prepared.load) as u128;
    let voltage = prepared.load.voltage_denominator as u128;
    let resistance = witness.resistance_denominator as i128;
    let current = witness.current_denominator as i128;
    let numerator =
        base_current_numerator(prepared.faces, prepared.load, face) * resistance * current
            - current_correction(prepared, witness.edits, face);
    ExactResistanceValue {
        numerator,
        denominator: conductance * voltage * (resistance as u128) * (current as u128),
    }
}

fn potential_correction_term(
    prepared: PreparedResistancePatch<'_>,
    edit: ResistanceEdit,
    slot: usize,
    cell: usize,
) -> i128 {
    (edit.resistance_delta as i128)
        * (edit.current as i128)
        * unit_potential_at(
            prepared.units,
            prepared.load.base_potential.len(),
            slot,
            Node::Cell(cell),
        )
}

pub(super) fn potential(
    prepared: PreparedResistancePatch<'_>,
    witness: ResistancePatchWitness<'_>,
    cell: usize,
) -> ExactResistanceValue {
    let voltage = prepared.load.voltage_denominator as u128;
    let resistance = witness.resistance_denominator as i128;
    let current = witness.current_denominator as i128;
    let mut numerator = (prepared.load.base_potential[cell] as i128) * resistance * current;
    let mut slot = 0;
    while slot < witness.edits.len() {
        numerator -= potential_correction_term(prepared, witness.edits[slot], slot, cell);
        slot += 1;
    }
    ExactResistanceValue {
        numerator,
        denominator: voltage * (resistance as u128) * (current as u128),
    }
}
