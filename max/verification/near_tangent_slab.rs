//! Exact rows and certificate replay for the near-tangent curved slab profile.
#![forbid(unsafe_code)]

const GRID: i64 = 128;
const LOWER_TICK: i64 = 2;
const UPPER_TICK: i64 = 3;
const DELTA_NUMERATOR: i64 = 3;
const DELTA_DENOMINATOR: i64 = 1_048_576;
const GRID_CUBE: i64 = GRID * GRID * GRID;
const GRID_FOURTH: i64 = GRID_CUBE * GRID;
const GRID_SIXTH: i64 = GRID_CUBE * GRID_CUBE;
const GRID_SEVENTH: i64 = GRID_SIXTH * GRID;
const ROW_DENOMINATOR: i64 = 336 * GRID_SEVENTH;

// These divisions are exact at the fixed profile. Form the scaled
// coefficients before multiplying by endpoint powers or offset numerators.
const A_CONSTANT: i64 = 7 * (ROW_DENOMINATOR / 4);
const A_LINEAR: i64 = ROW_DENOMINATOR / GRID;
const A_SHIFT: i64 = DELTA_NUMERATOR * (ROW_DENOMINATOR / (GRID * DELTA_DENOMINATOR));
const A_FOURTH: i64 = ROW_DENOMINATOR / (8 * GRID_FOURTH);
const B_CONSTANT: i64 =
    (DELTA_DENOMINATOR + DELTA_NUMERATOR) * (ROW_DENOMINATOR / (2 * DELTA_DENOMINATOR));
const B_CUBIC: i64 = ROW_DENOMINATOR / (3 * DELTA_DENOMINATOR * GRID_CUBE);
const B_FOURTH: i64 = ROW_DENOMINATOR / (4 * DELTA_DENOMINATOR * GRID_FOURTH);
const B_SIXTH: i64 = ROW_DENOMINATOR / (12 * GRID_SIXTH);
const B_SEVENTH: i64 = ROW_DENOMINATOR / (14 * GRID_SEVENTH);

type GridBracket = (i64, i64, i64);
type ScaledRow = (i64, i64, i64);

/// Returns the omitted bracket as `(grid, lower_tick, upper_tick)` and the
/// exterior row as `(denominator, a_numerator, b_numerator)`.
pub fn emit_row() -> (GridBracket, ScaledRow) {
    let lower = LOWER_TICK;
    let upper = UPPER_TICK;
    let lower_square = lower * lower;
    let upper_square = upper * upper;
    let lower_cube = lower_square * lower;
    let upper_cube = upper_square * upper;
    let lower_fourth = lower_square * lower_square;
    let upper_fourth = upper_square * upper_square;

    let a_numerator = A_CONSTANT + A_LINEAR * (lower - upper) - A_SHIFT * (lower + upper)
        + A_FOURTH * (lower_fourth + upper_fourth);

    // The signed primitives for the x^2 + x^3 density contribute degrees
    // three and four from the constant widths and six and seven from x^3/2.
    let lower_base = B_CUBIC * lower_cube + B_FOURTH * lower_fourth;
    let upper_base = B_CUBIC * upper_cube + B_FOURTH * upper_fourth;
    let sixth_sum = lower_cube * lower_cube + upper_cube * upper_cube;
    let seventh_sum = lower_cube * lower_fourth + upper_cube * upper_fourth;
    let moment = B_CONSTANT + (DELTA_DENOMINATOR - DELTA_NUMERATOR) * lower_base
        - (DELTA_DENOMINATOR + DELTA_NUMERATOR) * upper_base
        + B_SIXTH * sixth_sum
        + B_SEVENTH * seventh_sum;
    // The scaled moment is even, so the physical factor -3/2 is exact.
    let b_numerator = -3 * moment / 2;

    (
        (GRID, lower, upper),
        (ROW_DENOMINATOR, a_numerator, b_numerator),
    )
}

/// Returns the grid bracket, the cut as `(numerator, denominator)`, and the
/// midpoint row as `(denominator, a_numerator, b_numerator)`.
pub fn emit_midpoint_row() -> (GridBracket, (i64, i64), ScaledRow) {
    let lower = LOWER_TICK;
    let upper = UPPER_TICK;
    let cut_numerator = lower + upper;
    let cut_denominator = 2 * GRID;
    let numerator_square = cut_numerator * cut_numerator;
    let numerator_cube = numerator_square * cut_numerator;
    let numerator_fourth = numerator_square * numerator_square;
    let grid_square = cut_denominator * cut_denominator;
    let grid_cube = grid_square * cut_denominator;
    let grid_fourth = grid_square * grid_square;
    let grid_sixth = grid_cube * grid_cube;
    let grid_seventh = grid_sixth * cut_denominator;

    // The formal width uses 1 + gap before c and 1 - gap after c. Its
    // integral is 7/4 - 2*delta*c + c^4/4 for c = (lower + upper)/(2*GRID).
    // The fixed scale is divisible by every term denominator below. Divide
    // first so the scaled terms and their sums fit in i64.
    let denominator = 16 * ROW_DENOMINATOR;
    let shift_scale = denominator / (DELTA_DENOMINATOR * cut_denominator);
    let a_numerator = 7 * (denominator / 4) - 2 * DELTA_NUMERATOR * shift_scale * cut_numerator
        + (denominator / (4 * grid_fourth)) * numerator_fourth;

    // The x^2 + x^3 moment is (1 + delta)/2 - 2*delta*(c^3/3 + c^4/4)
    // + c^6/6 + c^7/7, before the physical factor -3/2.
    let cubic_scale = denominator / (3 * DELTA_DENOMINATOR * grid_cube);
    let fourth_scale = denominator / (4 * DELTA_DENOMINATOR * grid_fourth);
    let moment = (DELTA_DENOMINATOR + DELTA_NUMERATOR) * (denominator / (2 * DELTA_DENOMINATOR))
        - 2 * DELTA_NUMERATOR * (cubic_scale * numerator_cube + fourth_scale * numerator_fourth)
        + (denominator / (6 * grid_sixth)) * (numerator_cube * numerator_cube)
        + (denominator / (7 * grid_seventh)) * (numerator_cube * numerator_fourth);
    // The scaled moment is even at c = 5/256, so the division is exact.
    let b_numerator = -3 * (moment / 2);

    (
        (GRID, lower, upper),
        (cut_numerator, cut_denominator),
        (denominator, a_numerator, b_numerator),
    )
}

type WideScaledRow = (i128, i128, i128);

/// Returns the grid bracket, cut `(numerator, denominator)`, and the row
/// `(denominator, a_numerator, b_numerator)` for the field `(a, 0, b * t_X)`.
pub fn emit_height_dependent_midpoint_row() -> (GridBracket, (i64, i64), WideScaledRow) {
    let cut_numerator = LOWER_TICK + UPPER_TICK;
    let cut_denominator = 2 * GRID;
    let numerator = cut_numerator as i128;
    let grid = cut_denominator as i128;
    let delta_numerator = DELTA_NUMERATOR as i128;
    let delta_denominator = DELTA_DENOMINATOR as i128;

    let numerator_square = numerator * numerator;
    let numerator_cube = numerator_square * numerator;
    let numerator_fourth = numerator_square * numerator_square;
    let numerator_sixth = numerator_cube * numerator_cube;
    let numerator_ninth = numerator_sixth * numerator_cube;
    let grid_square = grid * grid;
    let grid_cube = grid_square * grid;
    let grid_fourth = grid_square * grid_square;
    let grid_sixth = grid_cube * grid_cube;
    let grid_ninth = grid_sixth * grid_cube;

    // The width integral is 7/4 - 2*delta*c + c^4/4. The fixed scale
    // 24*256^9 is divisible by each term denominator, including those for b.
    let denominator = 24 * grid_ninth;
    let shift_scale = denominator / (delta_denominator * grid);
    let a_numerator = 7 * (denominator / 4) - 2 * delta_numerator * shift_scale * numerator
        + (denominator / (4 * grid_fourth)) * numerator_fourth;

    // The formal t_X moment on (-gap, 1] before c and (0, 1-gap] after c gives
    // -3/8 - delta/4 + delta*(1+delta)*c^3/2 - (1+2*delta)*c^6/8 + c^9/24
    // after including the physical factor -3*x^2/2 and integrating in x.
    let cubic_scale = denominator / (2 * delta_denominator * delta_denominator * grid_cube);
    let sixth_scale = denominator / (8 * delta_denominator * grid_sixth);
    let b_numerator = -3 * (denominator / 8)
        - delta_numerator * (denominator / (4 * delta_denominator))
        + delta_numerator * (delta_denominator + delta_numerator) * cubic_scale * numerator_cube
        - (delta_denominator + 2 * delta_numerator) * sixth_scale * numerator_sixth
        + numerator_ninth;

    (
        (GRID, LOWER_TICK, UPPER_TICK),
        (cut_numerator, cut_denominator),
        (denominator, a_numerator, b_numerator),
    )
}

/// Returns the grid bracket, cut `(numerator, denominator)`, and the row
/// `(denominator, a_numerator, b_numerator)` for the field `(a, 0, b * t_X^2)`.
pub fn emit_quadratic_height_midpoint_row() -> (GridBracket, (i64, i64), WideScaledRow) {
    let cut_numerator = LOWER_TICK + UPPER_TICK;
    let cut_denominator = 2 * GRID;
    (
        (GRID, LOWER_TICK, UPPER_TICK),
        (cut_numerator, cut_denominator),
        quadratic_height_row(cut_numerator as u8),
    )
}

fn quadratic_height_row(cut: u8) -> WideScaledRow {
    let numerator = cut as i128;
    let grid = (2 * GRID) as i128;
    let delta_numerator = DELTA_NUMERATOR as i128;
    let delta_denominator = DELTA_DENOMINATOR as i128;

    let numerator_square = numerator * numerator;
    let numerator_cube = numerator_square * numerator;
    let numerator_fourth = numerator_square * numerator_square;
    let numerator_sixth = numerator_cube * numerator_cube;
    let numerator_ninth = numerator_sixth * numerator_cube;
    let numerator_twelfth = numerator_sixth * numerator_sixth;
    let grid_square = grid * grid;
    let grid_cube = grid_square * grid;
    let grid_fourth = grid_square * grid_square;
    let grid_sixth = grid_cube * grid_cube;
    let grid_ninth = grid_sixth * grid_cube;
    let grid_twelfth = grid_sixth * grid_sixth;

    // The width integral is 7/4 - 2*delta*c + c^4/4. Divide the fixed
    // scale 96*256^12 by each term denominator before multiplying.
    let denominator = 96 * grid_twelfth;
    let shift_scale = denominator / (delta_denominator * grid);
    let a_numerator = 7 * (denominator / 4) - 2 * delta_numerator * shift_scale * numerator
        + (denominator / (4 * grid_fourth)) * numerator_fourth;

    // The formal t_X^2 moment contributes -x^2*(1 + gap^3)/2 before c
    // and -x^2*(1-gap)^3/2 after c. The primitive differences give
    // -23/96 - delta*(1+delta)/4 + delta*(3+3*delta+2*delta^2)*c^3/6
    // - (1+2*delta+2*delta^2)*c^6/8 + (1+2*delta)*c^9/24 - c^12/96.
    let delta_numerator_square = delta_numerator * delta_numerator;
    let delta_denominator_square = delta_denominator * delta_denominator;
    let delta_product = delta_numerator * delta_denominator;
    let offset_scale = denominator / (4 * delta_denominator_square);
    let cubic_scale = denominator / (6 * delta_denominator_square * delta_denominator * grid_cube);
    let sixth_scale = denominator / (8 * delta_denominator_square * grid_sixth);
    let ninth_scale = denominator / (24 * delta_denominator * grid_ninth);
    let cubic_coefficient = delta_numerator
        * (3 * delta_denominator_square + 3 * delta_product + 2 * delta_numerator_square);
    let sixth_coefficient =
        delta_denominator_square + 2 * delta_product + 2 * delta_numerator_square;
    let b_numerator = -23 * grid_twelfth
        - delta_numerator * (delta_denominator + delta_numerator) * offset_scale
        + cubic_scale * cubic_coefficient * numerator_cube
        - sixth_scale * sixth_coefficient * numerator_sixth
        + ninth_scale * (delta_denominator + 2 * delta_numerator) * numerator_ninth
        - numerator_twelfth;

    (denominator, a_numerator, b_numerator)
}

/// Vertical shear `(x, y, t) -> (x, y, t + h(x))` on the reference cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlabHeight {
    /// Constant numerator in `h(x) = x^2 + (cubic * x^3 + offset) / 2^20`.
    pub offset: i32,
    /// Cubic numerator in the same height polynomial.
    pub cubic: i32,
}

/// Half-open base intervals `(-256, cut]` and `(cut, 256]` on the `1/256` grid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlabPartition {
    /// Lower tick for the branch with current floor and field ceiling.
    pub left_lower: i16,
    /// Upper tick for the branch with current floor and field ceiling.
    pub left_upper: i16,
    /// Lower tick for the branch with field floor and current ceiling.
    pub right_lower: i16,
    /// Upper tick for the branch with field floor and current ceiling.
    pub right_upper: i16,
}

/// Stored action row with one common scale for both columns.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QuadraticStoredRow {
    /// Assigned branch cut in units of `1/256`.
    pub cut: u8,
    /// Canonical denominator `96 * 256^12` shared by the coefficients.
    pub denominator: i128,
    /// Scaled coefficient for the constant field mode.
    pub a: i128,
    /// Scaled coefficient for the quadratic reference-height field mode.
    pub b: i128,
}

/// Evidence enclosing the physical crossing, with ticks in units of `1/1024`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CrossingBracket {
    /// Lower tick, where the field floor lies strictly below the current floor.
    pub lower: u16,
    /// Upper tick, where the field floor lies strictly above the current floor.
    pub upper: u16,
}

/// Evidence rejected by the quadratic-height replay.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayError {
    /// Expected `(offset, cubic)` of `(0, 0)` for current and `(-3, 524288)` for field.
    WrongCharts,
    /// The assigned branches do not cover the base in order at the stored cut.
    InvalidPartition,
    /// The bracket misses the cut, fails to straddle the crossing strictly, or
    /// has an upper tick greater than 512.
    InvalidBracket,
    /// At least one row word differs from the exact scaled branch integrals.
    RowMismatch,
}

/// A normalized work debit, in units of `1 / 2^41`, and its budget decision.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkAssessment {
    /// The checked debit is at most the requested budget.
    Certified(u64),
    /// The computed outward bound exceeds the requested budget.
    Insufficient(u64),
}

/// Replays a stored quadratic-height row and compares the checked debit to a
/// budget in units of `1 / 2^41`.
///
/// The bracket must contain the cut with endpoints included. The gap must be
/// strictly negative at its lower tick and strictly positive at its upper
/// tick, which must be at most 512.
pub fn replay_quadratic_height(
    current: SlabHeight,
    field: SlabHeight,
    partition: SlabPartition,
    row: QuadraticStoredRow,
    bracket: CrossingBracket,
    budget: u64,
) -> Result<WorkAssessment, ReplayError> {
    if current.offset != 0 || current.cubic != 0 || field.offset != -3 || field.cubic != 524_288 {
        return Err(ReplayError::WrongCharts);
    }

    let cut_tick = row.cut as i16;
    if partition.left_lower != -256
        || partition.left_upper != cut_tick
        || partition.right_lower != cut_tick
        || partition.right_upper != 256
    {
        return Err(ReplayError::InvalidPartition);
    }

    let cut = 4 * (row.cut as u64);
    let lower = bracket.lower as u64;
    let upper = bracket.upper as u64;
    if lower > cut || cut > upper || upper > 512 {
        return Err(ReplayError::InvalidBracket);
    }
    // On this grid the sign of the height gap is the sign of tick^3 - 6144.
    if lower * lower * lower >= 6144 || upper * upper * upper <= 6144 {
        return Err(ReplayError::InvalidBracket);
    }

    let (denominator, a, b) = quadratic_height_row(row.cut);
    if row.denominator != denominator || row.a != a || row.b != b {
        return Err(ReplayError::RowMismatch);
    }

    let left_distance = cut - lower;
    let right_distance = upper - cut;
    let radius = if left_distance < right_distance {
        right_distance
    } else {
        left_distance
    };
    // The slope bound is (3/2)*(upper/1024)^2 and the cut is within radius/1024
    // of the crossing. The product with the squared distance has scale 2^41.
    let debit = 3 * upper * upper * radius * radius;
    if debit <= budget {
        Ok(WorkAssessment::Certified(debit))
    } else {
        Ok(WorkAssessment::Insufficient(debit))
    }
}
