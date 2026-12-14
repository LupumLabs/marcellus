use super::{
    GradientDefectBlock, GradientDefectResidual, GradientDefectRows, GradientDefectWeight,
};

pub(super) struct Candidate<'a> {
    pub(super) edge_numerators: &'a [i64],
    pub(super) edge_denominator: u32,
    pub(super) forward: GradientDefectResidual<'a>,
    pub(super) reverse: GradientDefectResidual<'a>,
    pub(super) weight_denominator: u32,
}

pub(super) enum Verdict {
    ResidualMismatch(GradientDefectBlock, usize),
    WeightMismatch(GradientDefectBlock, usize),
    NonzeroNormalColumn(usize),
    Minimum(u128, u128),
}

fn dot(coefficients: &[i32], start: usize, stride: usize, weights: &[i64]) -> i128 {
    // The validated traversal has at most 64 terms of magnitude at most 2^94.
    let mut total = 0;
    let mut i = 0;
    while i < weights.len() {
        let coefficient = coefficients[start + i * stride];
        total += coefficient as i128 * weights[i] as i128;
        i += 1;
    }
    total
}

fn first_residual_mismatch(
    columns: usize,
    coefficients: &[i32],
    rhs: &[i32],
    edge_numerators: &[i64],
    edge_denominator: u32,
    numerators: &[i32],
) -> Option<usize> {
    let mut row = 0;
    while row < rhs.len() {
        let lhs = dot(coefficients, row * columns, 1, edge_numerators);
        let residual = lhs - rhs[row] as i128 * edge_denominator as i128;
        if residual != numerators[row] as i128 {
            return Some(row);
        }
        row += 1;
    }
    None
}

fn first_weight_mismatch(
    weights: &[GradientDefectWeight],
    numerators: &[i32],
    weighted_numerators: &[i64],
    weight_denominator: u32,
) -> Option<usize> {
    let mut row = 0;
    while row < weights.len() {
        let weight = &weights[row];
        // The products have magnitudes strictly below 2^127.
        let expected =
            weight.numerator as i128 * numerators[row] as i128 * weight_denominator as i128;
        let claimed = weight.denominator as i128 * weighted_numerators[row] as i128;
        if expected != claimed {
            return Some(row);
        }
        row += 1;
    }
    None
}

fn first_nonzero_normal_column(
    columns: usize,
    forward_coefficients: &[i32],
    reverse_coefficients: &[i32],
    forward_weighted_numerators: &[i64],
    reverse_weighted_numerators: &[i64],
) -> Option<usize> {
    let mut column = 0;
    while column < columns {
        let forward = dot(
            forward_coefficients,
            column,
            columns,
            forward_weighted_numerators,
        );
        let reverse = dot(
            reverse_coefficients,
            column,
            columns,
            reverse_weighted_numerators,
        );
        if forward + reverse != 0 {
            return Some(column);
        }
        column += 1;
    }
    None
}

pub(super) fn verify(
    columns: usize,
    forward: &GradientDefectRows<'_>,
    reverse: &GradientDefectRows<'_>,
    candidate: &Candidate<'_>,
) -> Verdict {
    if let Some(row) = first_residual_mismatch(
        columns,
        forward.coefficients,
        forward.rhs,
        candidate.edge_numerators,
        candidate.edge_denominator,
        candidate.forward.numerators,
    ) {
        return Verdict::ResidualMismatch(GradientDefectBlock::Forward, row);
    }
    if let Some(row) = first_residual_mismatch(
        columns,
        reverse.coefficients,
        reverse.rhs,
        candidate.edge_numerators,
        candidate.edge_denominator,
        candidate.reverse.numerators,
    ) {
        return Verdict::ResidualMismatch(GradientDefectBlock::Reverse, row);
    }
    if let Some(row) = first_weight_mismatch(
        forward.weights,
        candidate.forward.numerators,
        candidate.forward.weighted_numerators,
        candidate.weight_denominator,
    ) {
        return Verdict::WeightMismatch(GradientDefectBlock::Forward, row);
    }
    if let Some(row) = first_weight_mismatch(
        reverse.weights,
        candidate.reverse.numerators,
        candidate.reverse.weighted_numerators,
        candidate.weight_denominator,
    ) {
        return Verdict::WeightMismatch(GradientDefectBlock::Reverse, row);
    }
    if let Some(column) = first_nonzero_normal_column(
        columns,
        forward.coefficients,
        reverse.coefficients,
        candidate.forward.weighted_numerators,
        candidate.reverse.weighted_numerators,
    ) {
        return Verdict::NonzeroNormalColumn(column);
    }

    // Verified positive weights ensure each r * z is nonnegative. The sum
    // has at most 128 products of magnitude at most 2^94.
    let forward_score = dot(
        candidate.forward.numerators,
        0,
        1,
        candidate.forward.weighted_numerators,
    );
    let reverse_score = dot(
        candidate.reverse.numerators,
        0,
        1,
        candidate.reverse.weighted_numerators,
    );
    let numerator = (forward_score + reverse_score) as u128;
    let edge_denominator = candidate.edge_denominator as u128;
    let denominator = edge_denominator * edge_denominator * candidate.weight_denominator as u128;
    Verdict::Minimum(numerator, denominator)
}
