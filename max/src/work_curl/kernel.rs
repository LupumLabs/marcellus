use super::WorkCurlRows;

pub(super) enum PrimalFailure {
    Work(usize),
    Curl(usize),
}

pub(super) enum DualFailure {
    NonzeroColumn(usize),
    ZeroPairing,
}

pub(crate) fn dot(coefficients: &[i32], start: usize, stride: usize, weights: &[i64]) -> i128 {
    // Callers supply a validated traversal with at most 64 terms. Each
    // product has magnitude at most 2^94, so each prefix fits in i128.
    let mut total = 0;
    let mut i = 0;
    while i < weights.len() {
        let coefficient = coefficients[start + i * stride];
        total += coefficient as i128 * weights[i] as i128;
        i += 1;
    }
    total
}

pub(crate) fn first_primal_mismatch(
    columns: usize,
    coefficients: &[i32],
    rhs: &[i32],
    numerators: &[i64],
    denominator: u64,
) -> Option<usize> {
    let mut row = 0;
    while row < rhs.len() {
        let lhs = dot(coefficients, row * columns, 1, numerators);
        if lhs != rhs[row] as i128 * denominator as i128 {
            return Some(row);
        }
        row += 1;
    }
    None
}

pub(super) fn primal_failure(
    columns: usize,
    work: &WorkCurlRows<'_>,
    curl: &WorkCurlRows<'_>,
    numerators: &[i64],
    denominator: u64,
) -> Option<PrimalFailure> {
    if let Some(row) = first_primal_mismatch(
        columns,
        work.coefficients,
        work.rhs,
        numerators,
        denominator,
    ) {
        return Some(PrimalFailure::Work(row));
    }
    if let Some(row) = first_primal_mismatch(
        columns,
        curl.coefficients,
        curl.rhs,
        numerators,
        denominator,
    ) {
        return Some(PrimalFailure::Curl(row));
    }
    None
}

fn first_dual_nonzero_column(
    columns: usize,
    work_coefficients: &[i32],
    curl_coefficients: &[i32],
    work_weights: &[i64],
    curl_weights: &[i64],
) -> Option<usize> {
    let mut column = 0;
    while column < columns {
        let work_sum = dot(work_coefficients, column, columns, work_weights);
        let curl_sum = dot(curl_coefficients, column, columns, curl_weights);
        // Two 64-term sums have magnitude at most 2^101 together.
        if work_sum + curl_sum != 0 {
            return Some(column);
        }
        column += 1;
    }
    None
}

pub(super) fn dual_failure(
    columns: usize,
    work: &WorkCurlRows<'_>,
    curl: &WorkCurlRows<'_>,
    work_weights: &[i64],
    curl_weights: &[i64],
) -> Option<DualFailure> {
    if let Some(column) = first_dual_nonzero_column(
        columns,
        work.coefficients,
        curl.coefficients,
        work_weights,
        curl_weights,
    ) {
        return Some(DualFailure::NonzeroColumn(column));
    }
    let work_pairing = dot(work.rhs, 0, 1, work_weights);
    let curl_pairing = dot(curl.rhs, 0, 1, curl_weights);
    if work_pairing + curl_pairing == 0 {
        return Some(DualFailure::ZeroPairing);
    }
    None
}
