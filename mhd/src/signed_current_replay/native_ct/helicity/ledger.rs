//! Checked receipt arithmetic shared by replay and extraction.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Failure {
    Arithmetic,
    Exchange,
    History,
}

pub(super) fn exact_flux_component(flux: i16, curl: i64, guide: i64) -> bool {
    flux as i128 == curl as i128 + guide as i128
}

pub(super) fn wedge_term(edge_sum: i64, face_sum: i64) -> i128 {
    (edge_sum as i128) * (face_sum as i128)
}

pub(super) fn anchored(helicity_eighths: i128, history_sixteenths: i128) -> Option<i128> {
    helicity_eighths.checked_add(history_sixteenths)
}

#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
pub(super) fn faraday_component(
    before: i16,
    after: i16,
    curl_emf_numerator: i128,
    emf_denominator: i128,
    duration_numerator: u16,
    duration_denominator: u16,
) -> Option<bool> {
    let Some(denominator) = emf_denominator.checked_mul(duration_denominator as i128) else {
        return None;
    };
    let Some(increment) = (after as i128 - before as i128).checked_mul(denominator) else {
        return None;
    };
    let Some(circulation) = curl_emf_numerator.checked_mul(duration_numerator as i128) else {
        return None;
    };
    let Some(residual) = increment.checked_add(circulation) else {
        return None;
    };
    Some(residual == 0)
}

#[allow(clippy::too_many_arguments)] // The operands retain their independent receipt units.
pub(super) fn midpoint_delta(
    before_h8: i128,
    after_h8: i128,
    before_s16: i128,
    after_s16: i128,
    guide_wedge8: i128,
    emf_denominator: i128,
    duration_numerator: u16,
    duration_denominator: u16,
) -> Result<i128, Failure> {
    let Some(delta) = after_h8.checked_sub(before_h8) else {
        return Err(Failure::Arithmetic);
    };
    let Some(denominator) = emf_denominator.checked_mul(duration_denominator as i128) else {
        return Err(Failure::Arithmetic);
    };
    let Some(endpoint) = delta.checked_mul(denominator) else {
        return Err(Failure::Arithmetic);
    };
    let Some(exchange) = guide_wedge8.checked_mul(2 * duration_numerator as i128) else {
        return Err(Failure::Arithmetic);
    };
    if endpoint != exchange {
        return Err(Failure::Exchange);
    }
    let Some(history) = before_s16.checked_sub(delta) else {
        return Err(Failure::Arithmetic);
    };
    if history != after_s16 {
        return Err(Failure::History);
    }
    Ok(delta)
}

pub(super) fn remap_delta(
    fine_h8: i128,
    coarse_h8: i128,
    fine_s16: i128,
    coarse_s16: i128,
) -> Result<i128, Failure> {
    if fine_s16 != coarse_s16 {
        return Err(Failure::History);
    }
    let Some(delta) = coarse_h8.checked_sub(fine_h8) else {
        return Err(Failure::Arithmetic);
    };
    Ok(delta)
}
