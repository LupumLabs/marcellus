/// Extends a doubled-resistance path bound by one tree edge.
pub(super) fn extend_path_bound(parent_bound: u64, subtree_size: u64, ground: bool) -> Option<u64> {
    if ground {
        return parent_bound.checked_add(subtree_size);
    }
    match subtree_size.checked_mul(2) {
        Some(contribution) => parent_bound.checked_add(contribution),
        None => None,
    }
}

/// Adds the square of an exact residual magnitude to the norm numerator.
pub(super) fn accumulate_residual_square(sum: u128, magnitude: u128) -> Option<u128> {
    match magnitude.checked_mul(magnitude) {
        Some(square) => sum.checked_add(square),
        None => None,
    }
}

/// Converts a squared residual norm numerator into a doubled energy bound.
pub(super) fn scale_residual_norm(bound: u64, squared_norm: u128) -> Option<u128> {
    squared_norm.checked_mul(u128::from(bound))
}
