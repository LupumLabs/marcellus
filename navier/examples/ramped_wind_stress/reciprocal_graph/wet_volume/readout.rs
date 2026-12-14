use super::{
    super::{
        TraceInterval,
        assembly::Slab,
        certificate::Observation,
        curl::curl_rows,
        decision::{Decision, HEIGHT_TOLERANCE_FM, classify},
    },
    ArmReport, CASES, I, Ldl, Rows, invalid, map_matrix,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io::{self, Write};

use super::{interval::dot, row_audit::quadratic};

const STRAIN_RADIUS: i64 = 64;
pub(super) const STRAIN_BOUND: i64 = STRAIN_RADIUS * STRAIN_RADIUS;

pub(super) type HeightIntervals = [[i64; 2]; 2];

pub(super) struct Measured {
    pub(super) heights: HeightIntervals,
    pub(super) speed: I,
    pub(super) curl: I,
    pub(super) viscous_dissipation: I,
}

pub(super) fn height_intervals([origin, square]: &[Observation; 2]) -> io::Result<HeightIntervals> {
    Ok([origin.femtometres()?, square.femtometres()?])
}

pub(super) struct Physical<'a> {
    mass: &'a Rows,
    mass_per_area: I,
    mass_root_lower: Q,
    strain: &'a Rows,
    curl: Rows,
}

impl<'a> Physical<'a> {
    pub(super) fn new(slab: &Slab, mass: &'a Rows, strain: &'a Rows) -> io::Result<Self> {
        // The zero-mean graph has wet volume H per unit projected area.
        let mass_per_area = I::exact(&slab.mass_per_area());
        if !mass_per_area.strictly_positive() {
            return Err(invalid(
                "wet volume has no positive mass per projected area",
            ));
        }
        let mass_root_lower = mass_per_area.sqrt_nonnegative().lower();
        Ok(Self {
            mass,
            mass_per_area,
            mass_root_lower,
            strain,
            curl: map_matrix(&curl_rows(slab, slab.velocity_waves()), I::exact),
        })
    }

    pub(super) fn speed(&self, v: &[I], radius: &Q) -> I {
        quadratic(self.mass, v)
            .divide_positive(&self.mass_per_area)
            .sqrt_nonnegative()
            .widen_nonnegative(&(radius / &self.mass_root_lower))
    }

    pub(super) fn viscous_dissipation(&self, v: &[I], radius: &Q) -> I {
        // K_w <= STRAIN_BOUND M_w controls the strain norm of the error.
        quadratic(self.strain, v)
            .sqrt_nonnegative()
            .widen_nonnegative(&(radius * BigInt::from(STRAIN_RADIUS)))
            .square()
    }

    pub(super) fn curl(&self, v: &[I], radius: &Q) -> I {
        // Both orthonormal phases for every Cartesian component on r = 1/2.
        self.curl
            .iter()
            .map(|row| dot(row, v).square())
            .fold(I::default(), |sum, value| sum.add(&value))
            .sqrt_nonnegative()
            .widen_nonnegative(radius)
    }

    pub(super) fn curl_dual_upper(&self, mass: &Ldl) -> Q {
        // The sum of squared mass-dual row norms bounds the readout norm.
        self.curl
            .iter()
            .map(|row| mass.dual_square(row))
            .fold(I::default(), |sum, value| sum.add(&value))
            .sqrt_nonnegative()
            .upper()
    }
}

pub(super) fn write_height(
    writer: &mut impl Write,
    [[p_lo, p_hi], [s_lo, s_hi]]: HeightIntervals,
) -> io::Result<()> {
    write!(writer, ",{p_lo},{p_hi},{s_lo},{s_hi}")
}

pub(super) fn write_nonnegative_interval(writer: &mut impl Write, value: &I) -> io::Result<()> {
    let lower = TraceInterval::rational(&value.lower())?.lower;
    let upper = TraceInterval::rational(&value.upper())?.upper;
    // Give the decimal serialization one additional ULP.
    let lower = lower.next_down().max(0.0);
    let upper = if upper == 0.0 { 0.0 } else { upper.next_up() };
    write!(writer, ",{lower:.17e},{upper:.17e}")
}

fn write_metrics(writer: &mut impl Write, measured: &Measured) -> io::Result<()> {
    for value in [
        &measured.speed,
        &measured.curl,
        &measured.viscous_dissipation,
    ] {
        write_nonnegative_interval(writer, value)?;
    }
    writeln!(writer)
}

fn decision([lower, upper]: [i64; 2]) -> io::Result<&'static str> {
    match classify(lower, upper, HEIGHT_TOLERANCE_FM) {
        Decision::WithinTolerance => Ok("within_tolerance"),
        Decision::ExceedsTolerance => Ok("exceeds_tolerance"),
        Decision::Inconclusive => Ok("inconclusive"),
        Decision::Invalid => Err(invalid("invalid wet-volume height interval")),
    }
}

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    writeln!(writer)?;
    writeln!(
        writer,
        "B4 volume comparison at 5/16 s. Elevation changes use the reference slab as baseline and a tolerance of {HEIGHT_TOLERANCE_FM} fm."
    )?;
    writeln!(
        writer,
        "wet_volume_system,arm,poloidal_order,transverse_order,velocity_stage_rows,height_rows,wet_depth_lower_m,cross_wave_mass_entries,cross_wave_strain_entries"
    )?;
    writeln!(
        writer,
        "wet_volume_endpoint,arm,volume,point_lo_fm,point_hi_fm,square_lo_fm,square_hi_fm,wet_speed_rms_lo_m_s,wet_speed_rms_hi_m_s,middepth_curl_rms_lo_s_inv,middepth_curl_rms_hi_s_inv,wet_viscous_dissipation_lo_w_m2,wet_viscous_dissipation_hi_w_m2"
    )?;
    writeln!(
        writer,
        "wet_volume_delta,arm,volume,point_delta_lo_fm,point_delta_hi_fm,square_delta_lo_fm,square_delta_hi_fm,point_decision,square_decision,wet_speed_difference_rms_lo_m_s,wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv,wet_viscous_dissipation_difference_field_lo_w_m2,wet_viscous_dissipation_difference_field_hi_w_m2"
    )?;
    writeln!(
        writer,
        "wet_volume_interaction,arm,point_delta_lo_fm,point_delta_hi_fm,square_delta_lo_fm,square_delta_hi_fm"
    )?;
    writeln!(
        writer,
        "wet_volume_certificate,arm,volume,residual_square_upper,endpoint_energy_radius_upper"
    )?;
    writeln!(
        writer,
        "wet_volume_pivots,arm,slab_mass_min_lower,wet_mass_min_lower,slab_strain_min_lower,wet_strain_min_lower,mass_comparison_min_lower,strain_comparison_min_lower"
    )?;
    for arm in arms {
        let [p, t] = arm.order;
        // The depth entry is a lower bound even when parsed as a decimal.
        writeln!(
            writer,
            "wet_volume_system,{},{p},{t},{},{},{:.17e},{},{}",
            arm.arm,
            arm.stage_rows,
            arm.height_rows,
            arm.wet_depth.next_down(),
            arm.cross_wave_mass_entries,
            arm.cross_wave_strain_entries
        )?;
        for ((name, _, _), endpoint) in CASES.into_iter().zip(&arm.endpoints) {
            write!(writer, "wet_volume_endpoint,{},{name}", arm.arm)?;
            write_height(writer, endpoint.heights)?;
            write_metrics(writer, endpoint)?;
        }
        for ((name, _, _), delta) in CASES.into_iter().skip(1).zip(&arm.deltas) {
            write!(writer, "wet_volume_delta,{},{name}", arm.arm)?;
            write_height(writer, delta.heights)?;
            write!(
                writer,
                ",{},{}",
                decision(delta.heights[0])?,
                decision(delta.heights[1])?
            )?;
            write_metrics(writer, delta)?;
        }
        write!(writer, "wet_volume_interaction,{}", arm.arm)?;
        write_height(writer, arm.interaction)?;
        writeln!(writer)?;
        for ((name, _, _), [residual, radius]) in CASES.into_iter().zip(&arm.radius_upper) {
            let residual = TraceInterval::rational(residual)?.upper.next_up();
            let radius = TraceInterval::rational(radius)?.upper.next_up();
            writeln!(
                writer,
                "wet_volume_certificate,{},{name},{residual:.17e},{radius:.17e}",
                arm.arm
            )?;
        }
        write!(writer, "wet_volume_pivots,{}", arm.arm)?;
        for pivot in &arm.pivot_lower {
            let lower = TraceInterval::rational(pivot)?.lower.next_down();
            write!(writer, ",{lower:.17e}")?;
        }
        writeln!(writer)?;
    }
    Ok(())
}
