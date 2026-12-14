//! Moving and incoming-chart solutions on the same B5 wind cell.

use super::{
    ArmReport, Clock, TraceInterval, invalid,
    kinetic_power::upper_decimal,
    readout::{write_height, write_nonnegative_interval},
};
use std::io::{self, Write};

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let reports = arms.each_ref().map(|arm| {
        arm.handoff
            .as_ref()
            .and_then(|handoff| handoff.successor.moving.as_ref())
    });
    let reports = match reports {
        [None, None] => return Ok(()),
        [Some(candidate), Some(hold)] => [candidate, hold],
        _ => return Err(invalid("moving wet stages require two matched arms")),
    };
    writeln!(writer)?;
    writeln!(
        writer,
        "Each B5 stage uses its own unknown surface. The control freezes the incoming chart under the same wind and stored B4 state."
    )?;
    writeln!(
        writer,
        "moving_wet_system,arm,start_s,stage_one_s,stage_two_s,duration_s,poloidal_order,transverse_order,velocity_rows_per_stage,height_pairs,candidate_iterations"
    )?;
    writeln!(
        writer,
        "moving_wet_stage,arm,stage,ball_wet_depth_lower_m,candidate_displacement_from_incoming_upper_m,root_displacement_from_incoming_upper_m"
    )?;
    writeln!(
        writer,
        "moving_wet_residual,arm,candidate,combined_lo,combined_hi,stage_one_momentum_lo,stage_one_momentum_hi,stage_one_kinematic_lo,stage_one_kinematic_hi,stage_two_momentum_lo,stage_two_momentum_hi,stage_two_kinematic_lo,stage_two_kinematic_hi"
    )?;
    writeln!(
        writer,
        "moving_wet_certificate,arm,ball_radius,center_gain_upper,variation_gain_upper,relative_defect_upper,center_defect_upper,preconditioner_norm_upper,contraction_upper,root_distance_upper,endpoint_velocity_radius_upper,endpoint_height_radius_upper,center_gain_q48,variation_gain_q48,relative_defect_q48"
    )?;
    writeln!(
        writer,
        "moving_wet_endpoint,arm,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm"
    )?;
    writeln!(
        writer,
        "moving_wet_delta,arm,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,incoming_wet_speed_difference_rms_lo_m_s,incoming_wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv"
    )?;
    for report in reports {
        let arm = report.arm;
        let [p, t] = report.order;
        let Clock {
            start,
            duration,
            stages: [one, two],
        } = report.clock;
        writeln!(
            writer,
            "moving_wet_system,{arm},{start:.17e},{one:.17e},{two:.17e},{duration:.17e},{p},{t},{},{},{}",
            report.velocity_rows, report.height_pairs, report.iterations
        )?;
        let bounds = &report.certificate;
        for (s, (depth, displacement)) in bounds
            .depth_lower
            .iter()
            .zip(&report.stage_displacement_upper)
            .enumerate()
        {
            writeln!(
                writer,
                "moving_wet_stage,{arm},{},{:.17e},{:.17e},{:.17e}",
                s + 1,
                TraceInterval::rational(depth)?.lower.next_down(),
                upper_decimal(displacement)?,
                upper_decimal(&(displacement + &bounds.height_sup_gains[s] * &bounds.root_radius))?
            )?;
        }
        for (name, residual) in [
            ("moving", &report.moving_residual),
            ("frozen_on_moving", &report.frozen_on_moving_residual),
        ] {
            write!(writer, "moving_wet_residual,{arm},{name}")?;
            write_nonnegative_interval(writer, &residual.combined)?;
            for entry in residual.stages.iter().flatten() {
                write_nonnegative_interval(writer, entry)?;
            }
            writeln!(writer)?;
        }
        write!(writer, "moving_wet_certificate,{arm}")?;
        // Keeping this radius exact preserves the sign of the self-map margin.
        write!(writer, ",{}", bounds.ball_radius)?;
        for bound in [
            &bounds.center_gain,
            &bounds.variation_gain,
            &bounds.relative_defect,
            &bounds.defect,
            &bounds.inverse_gain,
            &bounds.contraction,
            &bounds.root_radius,
            &bounds.endpoint_velocity_radius,
            &bounds.endpoint_height_radius,
        ] {
            write!(writer, ",{:.17e}", upper_decimal(bound)?)?;
        }
        let [center, variation, defect] = bounds.admission_words;
        writeln!(writer, ",{center},{variation},{defect}")?;
        write!(writer, "moving_wet_endpoint,{arm}")?;
        write_height(writer, report.endpoint_height)?;
        writeln!(writer)?;
        write!(writer, "moving_wet_delta,{arm}")?;
        write_height(writer, report.endpoint_delta.height)?;
        write_nonnegative_interval(writer, &report.endpoint_delta.speed)?;
        write_nonnegative_interval(writer, &report.endpoint_delta.curl)?;
        writeln!(writer)?;
    }
    Ok(())
}
