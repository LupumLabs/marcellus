//! Certified continuation of the B5 moving root through the remaining ramp.

use super::{
    ArmReport, Clock, TraceInterval, invalid,
    kinetic_power::upper_decimal,
    moving::TailMethod,
    readout::{write_height, write_nonnegative_interval},
};
use std::io::{self, Write};

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let tails = arms.each_ref().map(|arm| {
        let successor = &arm.handoff.as_ref()?.successor;
        let moving = successor.moving.as_ref()?;
        Some((moving, moving.tail.as_deref()?, successor.velocity_pairs))
    });
    let tails = match tails {
        [None, None] => return Ok(()),
        [Some(candidate), Some(hold)] => [candidate, hold],
        _ => return Err(invalid("wet ramp tail requires two matched arms")),
    };

    writeln!(writer)?;
    writeln!(
        writer,
        "Both B6 solves start from the B5 moving posterior. Each branch carries its own B6 posterior into B7. The reset starts B7 at its original receipt source."
    )?;
    writeln!(
        writer,
        "wet_ramp_tail_step,arm,cell,trajectory,certificate,start_s,stage_one_s,end_s,duration_s,poloidal_order,transverse_order,velocity_pairs,velocity_rows_per_stage,height_pairs,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,middepth_curl_rms_lo_s_inv,middepth_curl_rms_hi_s_inv"
    )?;
    writeln!(
        writer,
        "wet_ramp_tail_certificate,arm,cell,trajectory,certificate,source_energy_radius_upper,ball_radius,contraction_upper,endpoint_energy_radius_upper,endpoint_relative_mass_lower,center_gain_q48,variation_gain_q48,relative_defect_q48"
    )?;
    writeln!(
        writer,
        "wet_ramp_tail_reset_input,arm,height_distance_square_j_m2,carried_energy_radius_square_j_m2,separated"
    )?;
    writeln!(
        writer,
        "wet_ramp_tail_delta,arm,comparison,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv"
    )?;

    for (report, tail, velocity_pairs) in tails {
        let arm = report.arm;
        let [poloidal, transverse] = report.order;
        for (cell, trajectory, step) in [
            ("B5", "shared", &tail.shared),
            ("B6", "moving", &tail.moving[0]),
            ("B6", "refresh_frozen", &tail.frozen[0]),
            ("B7", "moving", &tail.moving[1]),
            ("B7", "refresh_frozen", &tail.frozen[1]),
            ("B7", "reset_receipt_source_then_move", &tail.reset),
        ] {
            let certificate = match step.method {
                TailMethod::MovingNewton => "moving_newton",
                TailMethod::FrozenPicard => "frozen_picard",
                TailMethod::FrozenNewton => "frozen_newton",
            };
            let Clock {
                start,
                duration,
                stages: [one, end],
            } = step.clock;
            write!(
                writer,
                "wet_ramp_tail_step,{arm},{cell},{trajectory},{certificate},{start:.17e},{one:.17e},{end:.17e},{duration:.17e},{poloidal},{transverse},{velocity_pairs},{},{}",
                report.velocity_rows, report.height_pairs
            )?;
            write_height(writer, step.height)?;
            write_nonnegative_interval(writer, &step.curl)?;
            writeln!(writer)?;

            let [center, variation, defect] = step.admission_words;
            let mass_lower = TraceInterval::rational(&step.outgoing_mass_lower)?
                .lower
                .next_down();
            writeln!(
                writer,
                "wet_ramp_tail_certificate,{arm},{cell},{trajectory},{certificate},{:.17e},{},{:.17e},{:.17e},{mass_lower:.17e},{center},{variation},{defect}",
                upper_decimal(&step.input_radius)?,
                step.ball_radius,
                upper_decimal(&step.contraction)?,
                upper_decimal(&step.outgoing_radius)?,
            )?;
        }

        let reset = &tail.reset_separation;
        writeln!(
            writer,
            "wet_ramp_tail_reset_input,{arm},{},{},{}",
            reset.height_distance_square,
            reset.carried_radius_square,
            reset.is_separated()
        )?;

        for (comparison, delta) in [
            ("moving_minus_refresh_frozen", &tail.moving_minus_frozen),
            ("continuation_minus_reset", &tail.moving_minus_reset),
        ] {
            write!(writer, "wet_ramp_tail_delta,{arm},{comparison}")?;
            write_height(writer, delta.height)?;
            write_nonnegative_interval(writer, &delta.curl)?;
            writeln!(writer)?;
        }
    }
    Ok(())
}
