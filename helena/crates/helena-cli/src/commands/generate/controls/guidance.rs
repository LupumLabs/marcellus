use helena::diffusion::GuidanceSchedule;
use helena::{Error, GuidanceScale, Result};

pub(super) fn resolve_guidance_scale(
    flag: Option<f32>,
    default: GuidanceScale,
) -> Result<GuidanceScale> {
    match flag {
        Some(value) => GuidanceScale::new(value).map_err(|_| {
            Error::validation(format!(
                "guidance_scale must be a non-negative finite number, got {value}"
            ))
        }),
        None => Ok(default),
    }
}

pub(in crate::commands::generate) fn guidance_label(schedule: &GuidanceSchedule) -> String {
    match schedule {
        GuidanceSchedule::Constant => "constant".to_owned(),
        GuidanceSchedule::Monotone => "monotone".to_owned(),
        GuidanceSchedule::Interval(band) => format!("interval:{},{}", band.lo(), band.hi()),
        _ => format!("{schedule:?}"),
    }
}
