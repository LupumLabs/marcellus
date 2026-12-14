/// The center digit and the seven terms on the right of an original row.
#[derive(Clone, Copy)]
pub(super) struct RowColumn {
    pub center: u64,
    pub inlet: u64,
    pub x_min: u64,
    pub x_max: u64,
    pub y_min: u64,
    pub y_max: u64,
    pub z_min: u64,
    pub z_max: u64,
}

const RADIX: u128 = 1 << 64;

// The maximum carry with a u8 diagonal is 255 on the left and 7 on the
// right. Even at those bounds the intermediate sums fit in u128.
fn compare_column(
    diagonal: u8,
    column: RowColumn,
    left_carry: u128,
    right_carry: u128,
) -> (bool, u128, u128) {
    let left = u128::from(diagonal) * u128::from(column.center) + left_carry;
    let right = u128::from(column.inlet)
        + u128::from(column.x_min)
        + u128::from(column.x_max)
        + u128::from(column.y_min)
        + u128::from(column.y_max)
        + u128::from(column.z_min)
        + u128::from(column.z_max)
        + right_carry;
    (left % RADIX == right % RADIX, left / RADIX, right / RADIX)
}

// Include the high carries to compare the full products and sums, even if
// either side exceeds the capacity of an input numerator.
pub(super) fn row_is_balanced(
    diagonal: u8,
    low: RowColumn,
    mid_low: RowColumn,
    mid_high: RowColumn,
    high: RowColumn,
) -> bool {
    let (low_equal, left, right) = compare_column(diagonal, low, 0, 0);
    let (mid_low_equal, left, right) = compare_column(diagonal, mid_low, left, right);
    let (mid_high_equal, left, right) = compare_column(diagonal, mid_high, left, right);
    let (high_equal, left, right) = compare_column(diagonal, high, left, right);
    low_equal && mid_low_equal && mid_high_equal && high_equal && left == right
}
