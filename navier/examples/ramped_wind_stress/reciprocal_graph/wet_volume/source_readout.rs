//! Two endpoint enclosures for the same uncertain incoming water state.

use super::{
    ArmReport, TraceInterval, invalid,
    kinetic_power::upper_decimal,
    readout::{write_height, write_nonnegative_interval},
};
use std::io::{self, Write};

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let families = arms.each_ref().map(|arm| {
        arm.handoff
            .as_ref()?
            .successor
            .moving
            .as_ref()?
            .family
            .as_deref()
    });
    let families = match families {
        [None, None] => return Ok(()),
        [Some(candidate), Some(hold)] => [candidate, hold],
        _ => {
            return Err(invalid(
                "source-family comparison requires two matched arms",
            ));
        }
    };
    writeln!(writer)?;
    writeln!(
        writer,
        "For every incoming state in the B4 endpoint ball, both B5 solves use that state. The frozen control holds its incoming surface throughout the cell."
    )?;
    writeln!(
        writer,
        "wet_source_input,arm,b4_endpoint_energy_radius_upper,incoming_height_displacement_upper_m,incoming_depth_lower_m,incoming_relative_mass_change_upper"
    )?;
    writeln!(
        writer,
        "wet_source_certificate,arm,branch,ball_radius,extra_center_defect_upper,extra_residual_over_ball_upper,extra_derivative_gain_upper,relative_defect_upper,contraction_upper,uniform_root_radius_upper,nominal_to_family_root_shift_upper,uniform_endpoint_velocity_radius_upper,uniform_endpoint_height_radius_upper,endpoint_velocity_shift_upper,endpoint_height_shift_upper,center_gain_q48,variation_gain_q48,relative_defect_q48"
    )?;
    writeln!(
        writer,
        "wet_source_endpoint,arm,branch,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm"
    )?;
    writeln!(
        writer,
        "wet_source_frozen_ball,arm,candidate_distance_from_original_center_upper,nominal_contraction_upper,nominal_defect_upper,stage_one_depth_lower_m,stage_two_depth_lower_m"
    )?;
    writeln!(
        writer,
        "wet_source_delta,arm,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,nominal_wet_speed_difference_rms_lo_m_s,nominal_wet_speed_difference_rms_hi_m_s,source_wet_speed_difference_rms_lo_m_s,source_wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv"
    )?;
    for (arm, report) in arms.iter().zip(families) {
        let arm = arm.arm;
        let lower_depth = TraceInterval::rational(&report.depth_lower)?
            .lower
            .next_down();
        writeln!(
            writer,
            "wet_source_input,{arm},{:.17e},{:.17e},{lower_depth:.17e},{:.17e}",
            upper_decimal(&report.source_radius)?,
            upper_decimal(&report.height_displacement)?,
            upper_decimal(&report.mass_change)?,
        )?;
        let frozen = &report.frozen;
        let [one, two] = &frozen.depth_lower;
        writeln!(
            writer,
            "wet_source_frozen_ball,{arm},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e}",
            upper_decimal(&frozen.candidate_distance_upper)?,
            upper_decimal(&frozen.nominal_contraction)?,
            upper_decimal(&frozen.nominal_defect)?,
            TraceInterval::rational(one)?.lower.next_down(),
            TraceInterval::rational(two)?.lower.next_down(),
        )?;
        for (branch, bound, height) in [
            ("moving", &report.moving, report.moving_height),
            ("frozen", &report.frozen.family, report.frozen_height),
        ] {
            write!(
                writer,
                "wet_source_certificate,{arm},{branch},{}",
                bound.ball_radius
            )?;
            for value in [
                &bound.source_defect,
                &bound.source_residual,
                &bound.derivative_variation,
                &bound.relative_defect,
                &bound.contraction,
                &bound.root_radius,
                &bound.root_shift,
                &bound.endpoint_velocity_radius,
                &bound.endpoint_height_radius,
                &bound.endpoint_velocity_shift,
                &bound.endpoint_height_shift,
            ] {
                write!(writer, ",{:.17e}", upper_decimal(value)?)?;
            }
            let [center, variation, defect] = bound.admission_words;
            writeln!(writer, ",{center},{variation},{defect}")?;
            write!(writer, "wet_source_endpoint,{arm},{branch}")?;
            write_height(writer, height)?;
            writeln!(writer)?;
        }
        write!(writer, "wet_source_delta,{arm}")?;
        write_height(writer, report.delta.height)?;
        for field in [
            &report.delta.speed,
            &report.source_domain_speed,
            &report.delta.curl,
        ] {
            write_nonnegative_interval(writer, field)?;
        }
        writeln!(writer)?;
    }
    Ok(())
}
