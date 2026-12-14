//! Canonical Fourier pairs and the incoming-velocity factor in the memory test.

pub(crate) const ADDED_VELOCITY_WAVES: [[i32; 2]; 2] = [[1, 4], [2, 4]];

pub(crate) fn added_velocity_wave(nx: i32, ny: i32) -> bool {
    !keep_velocity_pair(nx, ny, true, true)
}

pub(crate) fn keep_velocity_pair(nx: i32, ny: i32, reset_first: bool, reset_second: bool) -> bool {
    let [[first_x, first_y], [second_x, second_y]] = ADDED_VELOCITY_WAVES;
    !((reset_first && nx == first_x && ny == first_y)
        || (reset_second && nx == second_x && ny == second_y))
}

// Row sums of the inverse tableau in the duration-scaled weak equations.
pub(crate) fn initial_velocity_factor(final_stage: bool) -> i64 {
    if final_stage { -2 } else { 2 }
}
