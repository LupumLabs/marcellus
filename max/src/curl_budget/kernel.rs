use crate::{strided::dot, work_curl::WorkCurlRows, work_curl::kernel::first_primal_mismatch};

#[derive(Clone, Copy, Debug)]
pub(super) struct Metric<'a> {
    pub(super) coefficients: &'a [i32],
    pub(super) weights: &'a [u32],
    pub(super) denominator: u32,
}

pub(super) struct Threshold {
    pub(super) numerator: u32,
    pub(super) denominator: u32,
}

pub(super) struct Primal<'a> {
    pub(super) edge_numerators: &'a [i64],
    pub(super) denominator: u32,
    pub(super) curl_numerators: &'a [i32],
}

pub(super) struct Adjoint<'a> {
    pub(super) lift: &'a [i64],
    pub(super) curl_image: &'a [i32],
    pub(super) work_multipliers: &'a [i64],
}

pub(super) enum BudgetPrimalFailure {
    Work(usize),
    Curl(usize),
    ComparisonOutOfRange,
    OverBudget,
}

pub(super) enum BudgetAdjointFailure {
    Curl(usize),
    Unbalanced(usize),
    ZeroEnergy,
    ComparisonOutOfRange,
    DoesNotExclude,
}

fn metric_dot(
    coefficients: &[i32],
    start: usize,
    stride: usize,
    weights: &[u32],
    image: &[i32],
) -> i128 {
    // Each summand has magnitude below 2^94. Each prefix has at most 64 terms.
    let mut total = 0;
    let mut i = 0;
    while i < image.len() {
        total += coefficients[start + i * stride] as i128 * weights[i] as i128 * image[i] as i128;
        i += 1;
    }
    total
}

fn first_image_mismatch(
    columns: usize,
    coefficients: &[i32],
    numerators: &[i64],
    image: &[i32],
) -> Option<usize> {
    first_primal_mismatch(columns, coefficients, image, numerators, 1)
}

fn first_unbalanced_column(
    columns: usize,
    work_coefficients: &[i32],
    curl_coefficients: &[i32],
    weights: &[u32],
    image: &[i32],
    multipliers: &[i64],
) -> Option<usize> {
    let mut column = 0;
    while column < columns {
        let lhs = metric_dot(curl_coefficients, column, columns, weights, image);
        let rhs = dot(work_coefficients, column, columns, multipliers);
        if lhs != rhs {
            return Some(column);
        }
        column += 1;
    }
    None
}

fn scaled_product(left: i128, right: i128, scale: u32) -> Option<i128> {
    // A zero budget numerator must yield zero even for large witness factors.
    if let Some(partial) = left.checked_mul(scale as i128) {
        partial.checked_mul(right)
    } else {
        None
    }
}

pub(super) fn primal_failure(
    columns: usize,
    work: &WorkCurlRows<'_>,
    metric: &Metric<'_>,
    witness: &Primal<'_>,
    budget: Threshold,
) -> Option<BudgetPrimalFailure> {
    if let Some(row) = first_primal_mismatch(
        columns,
        work.coefficients,
        work.rhs,
        witness.edge_numerators,
        witness.denominator as u64,
    ) {
        return Some(BudgetPrimalFailure::Work(row));
    }
    if let Some(row) = first_image_mismatch(
        columns,
        metric.coefficients,
        witness.edge_numerators,
        witness.curl_numerators,
    ) {
        return Some(BudgetPrimalFailure::Curl(row));
    }
    let image = witness.curl_numerators;
    let energy = metric_dot(image, 0, 1, metric.weights, image);
    let denominator = witness.denominator as i128;
    let lhs = scaled_product(energy, 1, budget.denominator);
    let rhs = scaled_product(
        denominator * denominator,
        metric.denominator as i128,
        budget.numerator,
    );
    match (lhs, rhs) {
        (Some(lhs), Some(rhs)) if lhs <= rhs => None,
        (Some(_), Some(_)) => Some(BudgetPrimalFailure::OverBudget),
        _ => Some(BudgetPrimalFailure::ComparisonOutOfRange),
    }
}

pub(super) fn adjoint_failure(
    columns: usize,
    work: &WorkCurlRows<'_>,
    metric: &Metric<'_>,
    witness: &Adjoint<'_>,
    budget: Threshold,
) -> Option<BudgetAdjointFailure> {
    let image = witness.curl_image;
    if let Some(row) = first_image_mismatch(columns, metric.coefficients, witness.lift, image) {
        return Some(BudgetAdjointFailure::Curl(row));
    }
    if let Some(column) = first_unbalanced_column(
        columns,
        work.coefficients,
        metric.coefficients,
        metric.weights,
        image,
        witness.work_multipliers,
    ) {
        return Some(BudgetAdjointFailure::Unbalanced(column));
    }
    let energy = metric_dot(image, 0, 1, metric.weights, image);
    if energy == 0 {
        return Some(BudgetAdjointFailure::ZeroEnergy);
    }
    let pairing = dot(work.rhs, 0, 1, witness.work_multipliers);
    let lhs = scaled_product(pairing, pairing, budget.denominator);
    let rhs = scaled_product(energy, metric.denominator as i128, budget.numerator);
    match (lhs, rhs) {
        (Some(lhs), Some(rhs)) if rhs < lhs => None,
        (Some(_), Some(_)) => Some(BudgetAdjointFailure::DoesNotExclude),
        _ => Some(BudgetAdjointFailure::ComparisonOutOfRange),
    }
}
