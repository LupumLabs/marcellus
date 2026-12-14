/// Decide the sign from the corrected numerator and doubled current Gram.
/// The result is -1 or 1 for a strict sign, 2 for exact zero, and 0 for
/// an unresolved interval. None denotes invalid diagonals or integer range.
#[allow(clippy::question_mark)] // Keep the source capture independent of Try.
pub(crate) fn checked_sign(
    corrected: i128,
    cross: i128,
    primal_energy: i128,
    dual_energy: i128,
) -> Option<i8> {
    if primal_energy < 0 || dual_energy < 0 {
        return None;
    }
    let Some(twice_centre) = corrected.checked_mul(4) else {
        return None;
    };
    let Some(centre) = twice_centre.checked_add(cross) else {
        return None;
    };
    let sign = if centre > 0 {
        1
    } else if centre < 0 {
        -1
    } else {
        2
    };
    if primal_energy == 0 || dual_energy == 0 {
        return Some(sign);
    }
    let (Some(centre_squared), Some(radius_squared)) = (
        centre.checked_mul(centre),
        primal_energy.checked_mul(dual_energy),
    ) else {
        return None;
    };
    Some(if centre_squared > radius_squared {
        sign
    } else {
        0
    })
}
