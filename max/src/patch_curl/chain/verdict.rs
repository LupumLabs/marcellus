use super::super::{Block, MAX_DIMENSION, Matrix, Rational};
use super::kernel::{balanced_column, checked_dot, energy_from};
use super::{ChainPatch, Seam, Topology};

pub(super) struct TargetWords<'a> {
    pub(super) numerators: &'a [i64],
    pub(super) denominator: u64,
}

pub(super) enum PrimalFailure {
    Arithmetic,
    TraceMismatch(usize, usize),
    WorkMismatch(usize),
    ExceedsBudget,
}

pub(super) enum AdjointFailure {
    Arithmetic,
    PatchEquilibrium(usize, usize),
    DoesNotExclude,
}

// Patch and seam edges are sorted and unique.
fn edge_index(edges: &[usize], edge: usize) -> Option<usize> {
    let mut left = 0;
    let mut right = edges.len();
    while left < right {
        let middle = left + (right - left) / 2;
        let candidate = edges[middle];
        if candidate < edge {
            left = middle + 1;
        } else if edge < candidate {
            right = middle;
        } else {
            return Some(middle);
        }
    }
    None
}

fn row_action(m: &Matrix, row: usize, x: &[Rational]) -> Option<Rational> {
    debug_assert!(x.len() == m.columns);
    checked_dot(m.row(row), 0, 1, x)
}

fn column_action(m: &Matrix, column: usize, x: &[Rational]) -> Option<Rational> {
    debug_assert!(x.len() == m.rows);
    checked_dot(m.entries(), column, m.columns, x)
}

fn block_at<'a>(patches: &'a [ChainPatch], charts: &'a [Block], patch: usize) -> &'a Block {
    // A checked chart slice contains one block per patch, and there is always a patch.
    if charts.is_empty() {
        &patches[patch].patch.block
    } else {
        &charts[patch]
    }
}

fn total_energy(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
) -> Option<Rational> {
    let mut total = Rational::ZERO;
    let mut p = 0;
    while p < fields.len() {
        let block = block_at(patches, charts, p);
        let Some(next) = energy_from(total, block.curl_gram.entries(), &fields[p]) else {
            return None;
        };
        total = next;
        p += 1;
    }
    Some(total)
}

fn trace_at(
    block: &Block,
    field: &[Rational],
    trace_edges: &[usize],
    edge: usize,
) -> Option<Rational> {
    let Some(row) = edge_index(trace_edges, edge) else {
        panic!("seam is in patch trace");
    };
    row_action(&block.trace, row, field)
}

fn trace_seam(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    seam: &Seam,
    seam_index: usize,
) -> Option<PrimalFailure> {
    let [left, right] = seam.ends;
    let edges: &[usize] = &seam.edges;
    let mut i = 0;
    while i < edges.len() {
        let edge = edges[i];
        let Some(a) = trace_at(
            block_at(patches, charts, left),
            &fields[left],
            &patches[left].trace_edges,
            edge,
        ) else {
            return Some(PrimalFailure::Arithmetic);
        };
        let Some(b) = trace_at(
            block_at(patches, charts, right),
            &fields[right],
            &patches[right].trace_edges,
            edge,
        ) else {
            return Some(PrimalFailure::Arithmetic);
        };
        if !a.same(b) {
            return Some(PrimalFailure::TraceMismatch(seam_index, edge));
        }
        i += 1;
    }
    None
}

fn trace_stage(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    seams: &[Seam],
) -> Option<PrimalFailure> {
    let mut seam = 0;
    while seam < seams.len() {
        if let Some(failure) = trace_seam(fields, patches, charts, &seams[seam], seam) {
            return Some(failure);
        }
        seam += 1;
    }
    None
}

fn work_row(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    row: usize,
) -> Option<Rational> {
    let mut total = Rational::ZERO;
    let mut p = 0;
    while p < fields.len() {
        let block = block_at(patches, charts, p);
        let Some(work) = row_action(&block.work, row, &fields[p]) else {
            return None;
        };
        let Some(next) = total.add(work) else {
            return None;
        };
        total = next;
        p += 1;
    }
    Some(total)
}

fn work_stage(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    target: &[i64],
    denominator: u64,
) -> Option<PrimalFailure> {
    let mut row = 0;
    while row < target.len() {
        let Some(total) = work_row(fields, patches, charts, row) else {
            return Some(PrimalFailure::Arithmetic);
        };
        if !total.same(Rational::from_word(target[row], denominator)) {
            return Some(PrimalFailure::WorkMismatch(row));
        }
        row += 1;
    }
    None
}

fn primal_tail(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    budget: Rational,
) -> Option<PrimalFailure> {
    let Some(energy) = total_energy(fields, patches, charts) else {
        return Some(PrimalFailure::Arithmetic);
    };
    match energy.at_most(budget) {
        Some(true) => None,
        Some(false) => Some(PrimalFailure::ExceedsBudget),
        None => Some(PrimalFailure::Arithmetic),
    }
}

pub(super) fn primal_failure(
    fields: &[Vec<Rational>],
    topology: &Topology,
    charts: &[Block],
    target: TargetWords<'_>,
    budget: Rational,
) -> Option<PrimalFailure> {
    let patches: &[ChainPatch] = &topology.patches;
    if let Some(failure) = trace_stage(fields, patches, charts, &topology.seams) {
        return Some(failure);
    }
    if let Some(failure) = work_stage(
        fields,
        patches,
        charts,
        target.numerators,
        target.denominator,
    ) {
        return Some(failure);
    }
    primal_tail(fields, patches, charts, budget)
}

fn reaction_at(seams: &[Seam], seam: usize, edge: usize, reactions: &[Vec<Rational>]) -> Rational {
    if seam < seams.len()
        && let Some(index) = edge_index(&seams[seam].edges, edge)
    {
        let values: &[Rational] = &reactions[seam];
        return values[index];
    }
    Rational::ZERO
}

// Start from the first listed reaction, or zero, and add the rest in order.
fn reaction_sum(
    seams: &[Seam],
    incident: &[usize],
    edge: usize,
    reactions: &[Vec<Rational>],
) -> Option<Rational> {
    if incident.is_empty() {
        return Some(Rational::ZERO);
    }
    let mut total = reaction_at(seams, incident[0], edge, reactions);
    let mut i = 1;
    while i < incident.len() {
        let reaction = reaction_at(seams, incident[i], edge, reactions);
        let Some(next) = total.add(reaction) else {
            return None;
        };
        total = next;
        i += 1;
    }
    Some(total)
}

fn force_vector(
    trace_edges: &[usize],
    seams: &[Seam],
    lower_seams: &[usize],
    higher_seams: &[usize],
    reactions: &[Vec<Rational>],
) -> Option<[Rational; MAX_DIMENSION]> {
    // The trace is a subset of the patch frame, so it fits this bound.
    let mut force = [Rational::ZERO; MAX_DIMENSION];
    let mut i = 0;
    while i < trace_edges.len() {
        let edge = trace_edges[i];
        let Some(lower) = reaction_sum(seams, lower_seams, edge, reactions) else {
            return None;
        };
        let Some(higher) = reaction_sum(seams, higher_seams, edge, reactions) else {
            return None;
        };
        let Some(signed) = lower.sub(higher) else {
            return None;
        };
        force[i] = signed;
        i += 1;
    }
    Some(force)
}

fn column_check(
    block: &Block,
    field: &[Rational],
    y: &[Rational],
    force: &[Rational],
    column: usize,
) -> Option<bool> {
    let Some(action) = row_action(&block.curl_gram, column, field) else {
        return None;
    };
    let Some(work) = column_action(&block.work, column, y) else {
        return None;
    };
    let Some(reaction) = column_action(&block.trace, column, force) else {
        return None;
    };
    balanced_column(action, work, reaction)
}

fn equilibrium(
    block: &Block,
    field: &[Rational],
    patch: usize,
    y: &[Rational],
    force: &[Rational],
) -> Option<AdjointFailure> {
    let mut column = 0;
    while column < field.len() {
        match column_check(block, field, y, force, column) {
            None => return Some(AdjointFailure::Arithmetic),
            Some(false) => return Some(AdjointFailure::PatchEquilibrium(patch, column)),
            Some(true) => (),
        }
        column += 1;
    }
    None
}

fn patch_equilibrium(
    block: &Block,
    field: &[Rational],
    patch: usize,
    topology: &Topology,
    y: &[Rational],
    reactions: &[Vec<Rational>],
) -> Option<AdjointFailure> {
    let trace_edges: &[usize] = &topology.patches[patch].trace_edges;
    let lower =
        &topology.lower_seams[topology.lower_offsets[patch]..topology.lower_offsets[patch + 1]];
    let higher =
        &topology.higher_seams[topology.higher_offsets[patch]..topology.higher_offsets[patch + 1]];
    let Some(force) = force_vector(trace_edges, &topology.seams, lower, higher, reactions) else {
        return Some(AdjointFailure::Arithmetic);
    };
    equilibrium(block, field, patch, y, &force[..trace_edges.len()])
}

fn adjoint_stage(
    fields: &[Vec<Rational>],
    topology: &Topology,
    charts: &[Block],
    y: &[Rational],
    reactions: &[Vec<Rational>],
) -> Option<AdjointFailure> {
    let mut patch = 0;
    while patch < fields.len() {
        let block = block_at(&topology.patches, charts, patch);
        if let Some(failure) =
            patch_equilibrium(block, &fields[patch], patch, topology, y, reactions)
        {
            return Some(failure);
        }
        patch += 1;
    }
    None
}

fn adjoint_tail(
    fields: &[Vec<Rational>],
    patches: &[ChainPatch],
    charts: &[Block],
    target: &[i64],
    denominator: u64,
    y: &[Rational],
    budget: Rational,
) -> Option<AdjointFailure> {
    let Some(energy) = total_energy(fields, patches, charts) else {
        return Some(AdjointFailure::Arithmetic);
    };
    let mut moments = [Rational::ZERO; MAX_DIMENSION];
    let mut row = 0;
    while row < target.len() {
        moments[row] = Rational::from_word(target[row], denominator);
        row += 1;
    }
    let Some(pairing) = checked_dot(&moments[..y.len()], 0, 1, y) else {
        return Some(AdjointFailure::Arithmetic);
    };
    let Some(threshold) = budget.mul(energy) else {
        return Some(AdjointFailure::Arithmetic);
    };
    match pairing.strict_point(threshold) {
        Some(true) => None,
        Some(false) => Some(AdjointFailure::DoesNotExclude),
        None => Some(AdjointFailure::Arithmetic),
    }
}

pub(super) fn adjoint_failure(
    fields: &[Vec<Rational>],
    topology: &Topology,
    charts: &[Block],
    target: TargetWords<'_>,
    y: &[Rational],
    reactions: &[Vec<Rational>],
    budget: Rational,
) -> Option<AdjointFailure> {
    if let Some(failure) = adjoint_stage(fields, topology, charts, y, reactions) {
        return Some(failure);
    }
    adjoint_tail(
        fields,
        &topology.patches,
        charts,
        target.numerators,
        target.denominator,
        y,
        budget,
    )
}
