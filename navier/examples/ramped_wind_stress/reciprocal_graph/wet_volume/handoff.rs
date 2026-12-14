//! Signed work on the affine path between the two stored height charts.

use super::{ArmReport, I, TraceInterval, invalid, successor, sweep};
use std::io::{self, Write};

pub(super) struct Handoff {
    pub(super) sweep: sweep::Sweep,
    pub(super) successor: successor::Successor,
}

fn write_interval(writer: &mut impl Write, value: &I) -> io::Result<()> {
    if value.is_zero() {
        return write!(writer, ",0,0");
    }
    let lower = TraceInterval::rational(&value.lower())?.lower.next_down();
    let upper = TraceInterval::rational(&value.upper())?.upper.next_up();
    write!(writer, ",{lower:.17e},{upper:.17e}")
}

pub(super) fn write(writer: &mut impl Write, arms: &[ArmReport; 2]) -> io::Result<()> {
    let handoffs = match arms.each_ref().map(|arm| arm.handoff.as_deref()) {
        [None, None] => return Ok(()),
        [Some(candidate), Some(hold)] => [candidate, hold],
        _ => return Err(invalid("wet chart handoff requires two matched arms")),
    };
    writeln!(writer)?;
    writeln!(
        writer,
        "The chart moves linearly from the incoming B4 graph to its stored nonlinear endpoint, with the endpoint Cartesian velocity held fixed along the path."
    )?;
    writeln!(
        writer,
        "wet_chart_sweep,arm,endpoint_s,grid_x,grid_y,path_depth_lower_m,mean_volume_change_lo_m,mean_volume_change_hi_m,swept_energy_lo_j_m2,swept_energy_hi_j_m2,radau_work_lo_j_m2,radau_work_hi_j_m2,radau_minus_swept_lo_j_m2,radau_minus_swept_hi_j_m2"
    )?;
    for (arm, handoff) in arms.iter().zip(handoffs) {
        let sweep = &handoff.sweep;
        let depth_lower = TraceInterval::rational(&sweep.path_depth_lower)?
            .lower
            .next_down();
        let [nx, ny] = sweep.grid;
        write!(
            writer,
            "wet_chart_sweep,{},5/16,{nx},{ny},{depth_lower:.17e}",
            arm.arm
        )?;
        for quantity in [
            &sweep.signed_volume,
            &sweep.swept,
            &sweep.radau,
            &sweep.excess,
        ] {
            write_interval(writer, quantity)?;
        }
        writeln!(writer)?;
    }
    successor::write(writer, handoffs.map(|handoff| &handoff.successor))
}
