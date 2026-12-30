//! Observations on periodic unit cubes with rho = mu = 1.

use crate::experiment::{Result, Series};
use mhd::{
    experiment::{CoupledTrajectory, DriftBounds},
    hall_ct::{
        HallCtBudget, HallCtGridLimits,
        coupled::{CoupledHallLimits, CoupledHallState, CoupledHallWorkspace, CoupledStepReceipt},
    },
    io::{VtiEncoding, write_coupled_hall_vti},
};
use std::{io::Write, num::NonZeroU32};

pub const GRID: HallCtGridLimits = HallCtGridLimits { max_sites: 16384 };
pub const COLUMNS: &str = "step,time_s,peak_cell_J_A_m2,max_abs_p_Pa,max_div_B_Wb,max_div_u_m3_s,kinetic_J,magnetic_J,viscous_J,ohmic_J,defect_J,pairing_J,velocity_residual_m_s,magnetic_residual_Wb,segment_defect_J,native_ct_work";

// Potentials and base fluxes stay below 32. This leaves ample headroom
// for every term of a discrete curl and the subsequent divergence.
pub fn dyadic(value: f64) -> f64 {
    const SCALE: f64 = (1_u64 << 40) as f64;
    (value * SCALE).round() / SCALE
}

fn shift(i: usize, axis: usize, [nx, ny, nz]: [usize; 3], forward: bool) -> usize {
    let stride = [1, nx, nx * ny][axis];
    let n = [nx, ny, nz][axis];
    let coordinate = i / stride % n;
    let next = (coordinate + if forward { 1 } else { n - 1 }) % n;
    i - coordinate * stride + next * stride
}

fn cell_field(state: &CoupledHallState) -> Vec<[f64; 3]> {
    let dims = state.model().extents();
    let b = state.flux();
    (0..b.len())
        .map(|i| std::array::from_fn(|a| 0.5 * (b[i][a] + b[shift(i, a, dims, true)][a])))
        .collect()
}

// On this grid the centered curl of the face averages equals the
// four-edge average of curl(B) in the VTI, up to roundoff.
fn peak_current(dims: [usize; 3], b: &[[f64; 3]]) -> f64 {
    let mut peak_sq = 0.0_f64;
    for i in 0..b.len() {
        let d =
            |a, k: usize| 0.5 * (b[shift(i, a, dims, true)][k] - b[shift(i, a, dims, false)][k]);
        let j = [d(1, 2) - d(2, 1), d(2, 0) - d(0, 2), d(0, 1) - d(1, 0)];
        peak_sq = peak_sq.max(j.iter().map(|v| v * v).sum());
    }
    peak_sq.sqrt()
}

// This replay checks integer tangent work identities on a quantized
// snapshot. Branch certification requires pure, unforced Hall induction.
#[cfg(feature = "cert")]
fn replay(state: &CoupledHallState) -> Result<&'static str> {
    use mhd::hall_ct::coupled::NativeCtQuantization;
    let q = NativeCtQuantization::from_state_with_axis_lengths(state, [1; 3], 16384)?;
    let binding = state.bind_native_ct_tangent(q, GRID.max_sites as u32)?;
    if !binding.is_exact_work_paired() {
        return Err(format!("NativeCt work mismatch at step {}", state.step()).into());
    }
    Ok("paired")
}

pub struct Sample<'a> {
    pub state: &'a CoupledHallState,
    pub field: Vec<[f64; 3]>,
    receipt: Option<CoupledStepReceipt>,
    drift: DriftBounds,
}

impl Sample<'_> {
    pub fn write(&self, out: &mut impl Write) -> Result<()> {
        let s = self.state;
        let j = peak_current(s.model().extents(), &self.field);
        let p = s.pressure().iter().map(|p| p.abs()).fold(0.0, f64::max);
        #[cfg(feature = "cert")]
        let work = replay(s)?;
        #[cfg(not(feature = "cert"))]
        let work = "disabled";
        write!(
            out,
            "{},{},{j},{p},{},{},",
            s.step(),
            s.time(),
            s.magnetic_divergence(),
            s.velocity_divergence()
        )?;
        if let Some(r) = self.receipt {
            let e = r.energy();
            write!(
                out,
                "{},{},{},{},{},{},{},{},",
                e.kinetic_after(),
                e.magnetic_after(),
                e.viscous_dissipation(),
                e.resistive_dissipation(),
                e.total_energy_defect(),
                e.work_pairing_defect(),
                r.max_velocity_residual(),
                r.max_magnetic_residual()
            )?;
        } else {
            write!(
                out,
                "{},{},0,0,0,0,0,0,",
                s.kinetic_energy()?,
                s.magnetic_energy()?
            )?;
        }
        writeln!(out, "{},{work}", self.drift.energy_balance())?;
        Ok(())
    }
}

pub fn evolve(
    mut state: CoupledHallState,
    dt: f64,
    steps: u32,
    mut series: Series,
    mut record: impl FnMut(&Sample<'_>) -> Result<()>,
) -> Result<()> {
    let mut limits = CoupledHallLimits::new(NonZeroU32::new(32).unwrap());
    limits.velocity_residual = 1e-11;
    limits.magnetic_residual = 1e-11;
    limits.velocity_divergence = 1e-10;
    limits.magnetic_divergence = 1e-10;
    limits.energy_balance = 1e-8;
    let mut ws = CoupledHallWorkspace::for_model(state.model())?;
    let mut trajectory = CoupledTrajectory::new(&mut state);
    for step in 0..=steps {
        let receipt = if step == 0 {
            None
        } else {
            let mut budget = HallCtBudget::new(100_000_000);
            Some(trajectory.advance(dt, limits, &mut ws, &mut budget)?)
        };
        let state = trajectory.state();
        record(&Sample {
            state,
            field: cell_field(state),
            receipt,
            drift: trajectory.bounds()?,
        })?;
        series.frame(state.time(), |path| {
            write_coupled_hall_vti(path, state, VtiEncoding::Base64Binary)
        })?;
    }
    Ok(())
}
