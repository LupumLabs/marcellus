//! Enclosures for the local root of the two coupled wet stages.

use super::{
    super::{
        TraceInterval, invalid,
        power_decision::{POWER_TOLERANCE_PW_M2, classify},
    },
    ArmReport, I, Q,
    kinetic_power::{PICOWATTS_PER_WATT, STAGE_TIMES_S, decision_name, upper_decimal},
    readout::{write_height, write_nonnegative_interval},
};
use num_bigint::BigInt;
use std::io::{self, Write};

fn picowatts(value: Q, upper: bool) -> io::Result<i64> {
    let scaled = value * BigInt::from(PICOWATTS_PER_WATT);
    let integer = if upper { scaled.ceil() } else { scaled.floor() };
    i64::try_from(integer.to_integer()).map_err(|_| invalid("nonlinear power exceeds i64 pW/m²"))
}

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let trials = match arms.each_ref().map(|arm| arm.nonlinear.as_ref()) {
        [Some(candidate), Some(hold)] => [candidate, hold],
        [None, None] => return Ok(()),
        _ => {
            return Err(invalid(
                "nonlinear comparison requires both wet-volume arms",
            ));
        }
    };
    writeln!(writer)?;
    writeln!(
        writer,
        "Both nonlinear stages use their own Cartesian convection on the B4 graph frozen at 1/4 s. Each arm encloses the unique solution in its first replay ball."
    )?;
    writeln!(
        writer,
        "wet_nonlinear_ball,arm,iterations,first_residual_square_lo,first_residual_square_hi,first_defect_upper,ball_radius_lo,ball_radius_hi,contraction_upper,distance_square_upper,gain_q48,first_defect_over_radius_q48,distance_over_radius_q48,residual_square_lo,residual_square_hi,weighted_error_upper,endpoint_error_upper"
    )?;
    writeln!(
        writer,
        "wet_nonlinear_operator,arm,relative_mass_lower,box_top_upper_depth_units,gradient_gain_upper,velocity_evaluation_gain_upper,bilinear_gain_upper,original_omitted_normal_gain_upper"
    )?;
    writeln!(
        writer,
        "wet_nonlinear_stage,arm,stage,stage_time_s,first_replay_speed_upper_m_s,first_replay_gradient_upper_s_inv,first_replay_jacobian_upper_s_inv,stage_energy_error_upper"
    )?;
    writeln!(
        writer,
        "wet_nonlinear_projection,arm,stage,stage_time_s,mask,defect_lo_pw_m2,defect_hi_pw_m2,rms_cap_pw_m2,root_perturbation_upper_pw_m2,tolerance_pw_m2,decision"
    )?;
    writeln!(
        writer,
        "wet_nonlinear_endpoint,arm,endpoint_time_s,comparison,point_delta_lo_fm,point_delta_hi_fm,square_delta_lo_fm,square_delta_hi_fm,wet_speed_difference_rms_lo_m_s,wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv"
    )?;
    for (arm, trial) in arms.iter().map(|arm| arm.arm).zip(trials) {
        write!(writer, "wet_nonlinear_ball,{arm},{}", trial.iterations)?;
        write_nonnegative_interval(writer, &trial.first_residual_square)?;
        write!(
            writer,
            ",{:.17e}",
            upper_decimal(&trial.first_defect_upper)?
        )?;
        write_nonnegative_interval(writer, &I::exact(&trial.ball_radius))?;
        for upper in [&trial.contraction_upper, &trial.membership_square_upper] {
            write!(writer, ",{:.17e}", upper_decimal(upper)?)?;
        }
        for word in trial.ball_words {
            write!(writer, ",{word}")?;
        }
        write_nonnegative_interval(writer, &trial.residual_square)?;
        writeln!(
            writer,
            ",{:.17e},{:.17e}",
            upper_decimal(&trial.energy_radius)?,
            upper_decimal(&trial.endpoint.energy_radius)?
        )?;

        let mass_lower = TraceInterval::rational(&trial.endpoint.relative_mass_lower)?
            .lower
            .next_down();
        write!(writer, "wet_nonlinear_operator,{arm},{mass_lower:.17e}")?;
        for upper in [
            &trial.box_top,
            &trial.gradient_upper,
            &trial.point_evaluation_upper,
            &trial.bilinear_upper,
            &trial.omitted_normal_gain_upper,
        ] {
            write!(writer, ",{:.17e}", upper_decimal(upper)?)?;
        }
        writeln!(writer)?;
        for (index, (time, stage)) in STAGE_TIMES_S.into_iter().zip(&trial.stages).enumerate() {
            let j = index + 1;
            write!(writer, "wet_nonlinear_stage,{arm},{j},{time}")?;
            for upper in [
                &stage.center_speed_upper,
                &stage.center_gradient_upper,
                &stage.center_jacobian_upper,
                &stage.mass_radius,
            ] {
                write!(writer, ",{:.17e}", upper_decimal(upper)?)?;
            }
            writeln!(writer)?;
            for (mask, power) in ["admitted", "original_three"]
                .into_iter()
                .zip(&stage.projections)
            {
                let lower = picowatts(power.defect_watts.lower(), false)?;
                let upper = picowatts(power.defect_watts.upper(), true)?;
                let cap = picowatts(power.rms_cap_watts.clone(), true)?;
                let inflation = picowatts(power.perturbation_watts.clone(), true)?;
                let decision = classify(lower, upper, cap, POWER_TOLERANCE_PW_M2)
                    .ok_or_else(|| invalid("nonlinear signed defect and RMS cap disagree"))?;
                writeln!(
                    writer,
                    "wet_nonlinear_projection,{arm},{j},{time},{mask},{lower},{upper},{cap},{inflation},{POWER_TOLERANCE_PW_M2},{}",
                    decision_name(decision)
                )?;
            }
        }
        for (name, paired) in ["wind_only", "convective_replay"]
            .into_iter()
            .zip(&trial.paired)
        {
            write!(
                writer,
                "wet_nonlinear_endpoint,{arm},{},{name}",
                STAGE_TIMES_S[1]
            )?;
            write_height(writer, paired.heights)?;
            write_nonnegative_interval(writer, &paired.speed)?;
            write_nonnegative_interval(writer, &paired.curl)?;
            writeln!(writer)?;
        }
    }
    Ok(())
}
