use crate::work_curl::kernel::dot;

pub(super) fn first_mismatch(
    columns: usize,
    gram: &[i32],
    gram_denominator: u32,
    source: &[i64],
    source_denominator: u32,
    moments: &[i64],
    moment_denominator: u32,
) -> Option<usize> {
    let scale = gram_denominator as u64 * source_denominator as u64;
    let mut row = 0;
    while row < moments.len() {
        let expected = dot(gram, row * columns, 1, source);
        // The claimed product has magnitude below 2^127. Overflow on the
        // other side therefore certifies a mismatch.
        let claimed = moments[row] as i128 * scale as i128;
        match expected.checked_mul(moment_denominator as i128) {
            Some(value) if value == claimed => {}
            _ => return Some(row),
        }
        row += 1;
    }
    None
}

pub(super) fn evaluate(
    tests: &[i32],
    test_denominator: u32,
    moments: &[i64],
    moment_denominator: u32,
) -> (i128, u64) {
    (
        dot(tests, 0, 1, moments),
        test_denominator as u64 * moment_denominator as u64,
    )
}
