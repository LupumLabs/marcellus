//! Outward readouts of the stored-stage powers and the prescribed-load replay.

use super::{
    super::{
        TraceInterval, invalid,
        power_decision::{POWER_TOLERANCE_PW_M2, PowerDecision, classify},
    },
    ArmReport, I,
    convection::Replay,
    kinetic_surface::{ProjectionPower, SurfacePower},
    readout::{HeightIntervals, Physical, write_height, write_nonnegative_interval},
};
use crate::moving_graph_kinematics::spectrum::{ExactMean, FRACTIONAL_BITS};
use navier::free_surface::response::WAVES;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[cfg(test)]
#[path = "kinetic_power_tests.rs"]
mod tests;

pub(super) const PICOWATTS_PER_WATT: i64 = 1_000_000_000_000;
pub(super) const STAGE_TIMES_S: [&str; 2] = ["13/48", "5/16"];
const STATES: [&str; 2] = ["wind_only", "convective_replay"];

pub(super) struct KineticTrial {
    stages: [[StagePower; 2]; 2],
    admitted_pairs: usize,
    paired_heights: HeightIntervals,
    paired_speed: I,
    paired_curl: I,
    linear_residual_square_upper: Q,
    endpoint_energy_radius_upper: Q,
    nonlinear_residual_square: I,
}

impl KineticTrial {
    pub(super) fn new(
        original: [SurfacePower; 2],
        corrected: [SurfacePower; 2],
        admitted_pairs: usize,
        replay: Replay,
        physical: &Physical<'_>,
        curl_dual: &Q,
    ) -> io::Result<Self> {
        let stage_powers =
            |[first, second]: [SurfacePower; 2],
             power: &[ExactMean; 2],
             [first_acceleration, second_acceleration]: [I; 2]| {
                Ok::<_, io::Error>([
                    StagePower::new(first, &power[0], first_acceleration)?,
                    StagePower::new(second, &power[1], second_acceleration)?,
                ])
            };
        let stages = [
            stage_powers(
                original,
                &replay.original_power,
                replay.forced_acceleration_rms,
            )?,
            stage_powers(
                corrected,
                &replay.corrected_power,
                replay.corrected_acceleration_rms,
            )?,
        ];
        let radius = &replay.paired_energy_radius;
        let paired_speed = physical.speed(&replay.endpoint_velocity_change, radius);
        let paired_curl = physical.curl(&replay.endpoint_velocity_change, &(radius * curl_dual));
        Ok(Self {
            stages,
            admitted_pairs,
            paired_heights: replay.paired_heights,
            paired_speed,
            paired_curl,
            linear_residual_square_upper: replay.linear_residual_square_upper,
            endpoint_energy_radius_upper: replay.endpoint_energy_radius_upper,
            nonlinear_residual_square: replay.nonlinear_residual_square,
        })
    }
}

struct StagePower {
    normal_and_convection: [i64; 2],
    acceleration_rms: I,
    projections: [ProjectionReadout; 2],
}

impl StagePower {
    fn new(surface: SurfacePower, convection: &ExactMean, acceleration_rms: I) -> io::Result<Self> {
        if &surface.normal_flux != convection {
            return Err(invalid(
                "stored-stage convective power disagrees with the physical normal flux",
            ));
        }
        Ok(Self {
            normal_and_convection: signed_power(convection)?,
            acceleration_rms,
            projections: [
                ProjectionReadout::new(surface.admitted, convection)?,
                ProjectionReadout::new(surface.original, convection)?,
            ],
        })
    }

    fn write(
        &self,
        writer: &mut impl Write,
        arm: &str,
        stage: usize,
        time: &str,
        state: &str,
        admitted_pairs: usize,
    ) -> io::Result<()> {
        let [lower, upper] = self.normal_and_convection;
        write!(
            writer,
            "wet_kinetic_power_stage,{arm},{stage},{time},{state},{lower},{upper},{lower},{upper}"
        )?;
        write_nonnegative_interval(writer, &self.acceleration_rms)?;
        writeln!(writer)?;
        for ((mask, pairs), row) in [
            ("admitted", admitted_pairs),
            ("original_three", WAVES.len()),
        ]
        .into_iter()
        .zip(&self.projections)
        {
            let [moving_lo, moving_hi] = row.moving_boundary;
            let [defect_lo, defect_hi] = row.defect;
            let [energy_lo, energy_hi] = &row.omitted_energy_mean_square;
            let [normal_lo, normal_hi] = &row.omitted_normal_mean_square;
            let decision = decision_name(row.decision);
            writeln!(
                writer,
                "wet_kinetic_power_projection,{arm},{stage},{time},{state},{mask},{pairs},{moving_lo},{moving_hi},{defect_lo},{defect_hi},{},{POWER_TOLERANCE_PW_M2},{decision},{energy_lo},{energy_hi},{normal_lo},{normal_hi}",
                row.rms_cap
            )?;
        }
        Ok(())
    }
}

struct ProjectionReadout {
    moving_boundary: [i64; 2],
    defect: [i64; 2],
    rms_cap: i64,
    decision: PowerDecision,
    omitted_energy_mean_square: [BigInt; 2],
    omitted_normal_mean_square: [BigInt; 2],
}

impl ProjectionReadout {
    fn new(projection: ProjectionPower, convection: &ExactMean) -> io::Result<Self> {
        let mut defect = projection.moving_boundary_power.clone();
        defect.add_scaled(convection, &-Q::ONE);
        if defect != projection.omitted_signed_work.scaled(&-Q::ONE) {
            return Err(invalid(
                "kinetic defect disagrees with the omitted signed work",
            ));
        }
        let defect = signed_power(&defect)?;
        let rms_cap = rms_product_cap(&projection.defect_square_upper)?;
        let decision = classify(defect[0], defect[1], rms_cap, POWER_TOLERANCE_PW_M2)
            .ok_or_else(|| invalid("kinetic signed defect and RMS cap have disjoint bounds"))?;
        Ok(Self {
            moving_boundary: signed_power(&projection.moving_boundary_power)?,
            defect,
            rms_cap,
            decision,
            omitted_energy_mean_square: projection.omitted_energy_mean_square.outward_words(),
            omitted_normal_mean_square: projection.omitted_normal_mean_square.outward_words(),
        })
    }
}

fn ceil_q96(word: BigInt) -> BigInt {
    -((-word) >> FRACTIONAL_BITS)
}

fn signed_power(value: &ExactMean) -> io::Result<[i64; 2]> {
    let scale = Q::from_integer(PICOWATTS_PER_WATT.into());
    let [lower, upper] = value.clone().scaled(&scale).outward_words();
    // BigInt right shift is floor division, including for negative words.
    let [lower, upper] = [lower >> FRACTIONAL_BITS, ceil_q96(upper)]
        .map(|word| i64::try_from(word).map_err(|_| invalid("signed kinetic power exceeds i64")));
    Ok([lower?, upper?])
}

fn rms_product_cap(square: &ExactMean) -> io::Result<i64> {
    if square.sign() == Sign::Minus {
        return Err(invalid("squared kinetic defect cap is negative"));
    }
    let scale = Q::from_integer(BigInt::from(PICOWATTS_PER_WATT).pow(2));
    let [_, upper] = square.clone().scaled(&scale).outward_words();
    let square_upper = ceil_q96(upper);
    let floor = square_upper.sqrt();
    let upper = if &floor * &floor == square_upper {
        floor
    } else {
        floor + 1_u8
    };
    i64::try_from(upper).map_err(|_| invalid("kinetic RMS cap exceeds i64"))
}

pub(super) fn decision_name(decision: PowerDecision) -> &'static str {
    match decision {
        PowerDecision::WithinByRms => "within_by_rms",
        PowerDecision::WithinBySignedWork => "within_by_signed_work",
        PowerDecision::Exceeds => "exceeds",
        PowerDecision::Inconclusive => "inconclusive",
    }
}

pub(super) fn upper_decimal(value: &Q) -> io::Result<f64> {
    let upper = TraceInterval::rational(value)?.upper;
    Ok(if upper == 0.0 { 0.0 } else { upper.next_up() })
}

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let trials = match arms.each_ref().map(|arm| arm.kinetic.as_ref()) {
        [Some(candidate), Some(hold)] => [candidate, hold],
        [None, None] => return Ok(()),
        _ => return Err(invalid("kinetic power requires both wet-volume arms")),
    };
    writeln!(writer)?;
    writeln!(
        writer,
        "Both states use the B4 graph frozen at 1/4 s. At each stored stage the defect is moving-boundary power minus convection. The replay advances with prescribed convection from the wind-only stages and evaluates convection on the replay stages for the nonlinear residual."
    )?;
    writeln!(
        writer,
        "wet_kinetic_power_stage,arm,stage,stage_time_s,state,normal_flux_lo_pw_m2,normal_flux_hi_pw_m2,convection_lo_pw_m2,convection_hi_pw_m2,advective_acceleration_rms_lo_m_s2,advective_acceleration_rms_hi_m_s2"
    )?;
    writeln!(
        writer,
        "wet_kinetic_power_projection,arm,stage,stage_time_s,state,mask,height_pairs,moving_boundary_lo_pw_m2,moving_boundary_hi_pw_m2,defect_lo_pw_m2,defect_hi_pw_m2,rms_cap_pw_m2,tolerance_pw_m2,decision,omitted_energy_mean_square_lo_q96_j2_m6_inv,omitted_energy_mean_square_hi_q96_j2_m6_inv,omitted_normal_mean_square_lo_q96_m2_s2_inv,omitted_normal_mean_square_hi_q96_m2_s2_inv"
    )?;
    writeln!(
        writer,
        "wet_kinetic_power_replay,arm,endpoint_stage,endpoint_time_s,point_delta_lo_fm,point_delta_hi_fm,square_delta_lo_fm,square_delta_hi_fm,wet_speed_difference_rms_lo_m_s,wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv,linear_residual_square_upper_j_m2_inv,endpoint_energy_radius_upper_sqrt_j_m2_inv,nonlinear_residual_square_lo_j_m2_inv,nonlinear_residual_square_hi_j_m2_inv"
    )?;
    for (arm, trial) in arms.iter().zip(trials) {
        for (index, time) in STAGE_TIMES_S.into_iter().enumerate() {
            for (state, stages) in STATES.into_iter().zip(&trial.stages) {
                stages[index].write(
                    writer,
                    arm.arm,
                    index + 1,
                    time,
                    state,
                    trial.admitted_pairs,
                )?;
            }
        }
        write!(
            writer,
            "wet_kinetic_power_replay,{},2,{}",
            arm.arm, STAGE_TIMES_S[1]
        )?;
        write_height(writer, trial.paired_heights)?;
        write_nonnegative_interval(writer, &trial.paired_speed)?;
        write_nonnegative_interval(writer, &trial.paired_curl)?;
        let linear = upper_decimal(&trial.linear_residual_square_upper)?;
        let radius = upper_decimal(&trial.endpoint_energy_radius_upper)?;
        write!(writer, ",{linear:.17e},{radius:.17e}")?;
        write_nonnegative_interval(writer, &trial.nonlinear_residual_square)?;
        writeln!(writer)?;
    }
    Ok(())
}
