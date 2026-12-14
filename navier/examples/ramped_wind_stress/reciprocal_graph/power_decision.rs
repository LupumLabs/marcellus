//! Two bounds on the same signed kinetic-power defect, in pW/m².

pub(crate) const POWER_TOLERANCE_PW_M2: i64 = 150_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PowerDecision {
    WithinByRms,
    WithinBySignedWork,
    Exceeds,
    Inconclusive,
}

pub(crate) fn classify(
    lower_pw_m2: i64,
    upper_pw_m2: i64,
    rms_cap_pw_m2: i64,
    tolerance_pw_m2: i64,
) -> Option<PowerDecision> {
    if lower_pw_m2 > upper_pw_m2 || rms_cap_pw_m2 < 0 || tolerance_pw_m2 < 0 {
        return None;
    }
    if lower_pw_m2 > rms_cap_pw_m2 || upper_pw_m2 < -rms_cap_pw_m2 {
        return None;
    }
    let decision = if rms_cap_pw_m2 <= tolerance_pw_m2 {
        PowerDecision::WithinByRms
    } else if lower_pw_m2 >= -tolerance_pw_m2 && upper_pw_m2 <= tolerance_pw_m2 {
        PowerDecision::WithinBySignedWork
    } else if lower_pw_m2 > tolerance_pw_m2 || upper_pw_m2 < -tolerance_pw_m2 {
        PowerDecision::Exceeds
    } else {
        PowerDecision::Inconclusive
    };
    Some(decision)
}
