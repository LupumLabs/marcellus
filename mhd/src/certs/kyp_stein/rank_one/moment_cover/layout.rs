//! Packed upper triangles, in row order. The two factors are unordered
//! only after evaluating the ordered tensor contraction.

fn slot(n: usize, i: usize, j: usize) -> usize {
    let (lo, hi) = if i <= j { (i, j) } else { (j, i) };
    assert!(hi < n);
    lo * (2 * n - lo - 1) / 2 + hi
}

pub(super) fn factor(i: usize, j: usize) -> usize {
    slot(4, i, j)
}

pub(super) fn coordinate(i: usize, j: usize) -> usize {
    slot(8, i, j)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unordered_pairs_have_distinct_row_major_slots() {
        for (n, index) in [(4, factor as fn(usize, usize) -> usize), (8, coordinate)] {
            let mut next = 0;
            for i in 0..n {
                for j in i..n {
                    assert_eq!(index(i, j), next);
                    assert_eq!(index(j, i), next);
                    next += 1;
                }
            }
        }
    }
}
