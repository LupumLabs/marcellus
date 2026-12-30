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
