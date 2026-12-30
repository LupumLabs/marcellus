//! Periodic Hartmann damping with a grid-aligned and an oblique Fourier mode.
//! Run with an optional new directory to publish ParaView series.

#![allow(clippy::disallowed_methods)]

mod experiment;

use std::{
    f64::consts::{PI, TAU},
    io::{self, Write},
    path::Path,
};

use experiment::{Result, Series, output_directory};
use mhd::{
    TransverseTransfer::{self, Midpoint, OrientedQuadratic},
    case::{Hartmann, Reference, grid},
    experiment::{PeriodicSample, Run},
    interop::Axis3,
    io::{VtiEncoding, write_periodic_mhd_vti},
};

const L: f64 = 4.0;
const MODE: Hartmann = Hartmann {
    reference: Reference {
        length: L,
        speed: 1.0,
        density: 2.0,
    },
    hartmann: 8.0,
    interaction: 2.0,
    conductivity: 1.0,
    axis: Axis3::Y,
};
const DT: f64 = 1.0 / 64.0;
const OUTPUTS: u32 = 4;

struct Rates {
    viscous: f64,
    magnetic: f64,
    continuum: f64,
}

// u_z = cos(2πmx/L) cos(2πy/L). The current projection retains ky²/k².
// The squared transverse gain includes both the gather and its transpose.
fn rates(n: usize, m: usize, transfer: TransverseTransfer) -> Rates {
    let n = n as f64;
    let m = m as f64;
    let s = (PI * m / n).sin().powi(2);
    let ky = (PI / n).sin().powi(2);
    let gain = match transfer {
        Midpoint => 1.0 - s,
        OrientedQuadratic => 1.0 - 0.75 * s * s,
    };
    let drag = MODE.interaction * MODE.reference.speed / L;
    let nu = drag * L * L / MODE.hartmann.powi(2);
    Rates {
        viscous: nu * (2.0 * n / L).powi(2) * (s + ky),
        magnetic: drag * gain * ky / (s + ky),
        continuum: nu * (TAU / L).powi(2) * (m * m + 1.0) + drag / (m * m + 1.0),
    }
}

fn check(channel: &str, measured: f64, predicted: f64) -> Result<()> {
    if (measured - predicted).abs() <= 1e-9 * predicted.abs().max(1.0) {
        Ok(())
    } else {
        Err(format!("{channel} measured {measured}, predicted {predicted}").into())
    }
}

fn experiment(
    n: usize,
    m: usize,
    transfer: TransverseTransfer,
    root: Option<&Path>,
    out: &mut impl Write,
) -> Result<f64> {
    let case = MODE
        .build(grid([n, n, 4], [L; 3])?)?
        .with_transverse_transfer(transfer);
    let mut state = case.state_from_fn(
        |axis, p| {
            if axis != Axis3::Z {
                return 0.0;
            }
            let phase = |x| TAU * (x / L - 0.5 / n as f64);
            (m as f64 * phase(p[0])).cos() * phase(p[1]).cos()
        },
        0.0,
    )?;
    let initial = state.velocity().to_vec();
    let response = rates(n, m, transfer);
    let name = format!("{transfer:?}-n{n}-m{m}");
    let mut series = Series::new(root, &name)?;
    let mut run = Run::new(DT, 2 * OUTPUTS)?;
    let mut predicted = 1.0;
    let mut total_heat = 0.0;
    for frame in 1..=OUTPUTS {
        let target = f64::from(frame) * (2.0 * DT);
        while let Some(receipt) = run.step(state.time(), target, |dt| {
            state.advance(dt, case.limits(), &mut case.budget()?)
        })? {
            let row = PeriodicSample::from(&receipt);
            let dt = row.duration();
            predicted /= 1.0 + dt * (response.viscous + response.magnetic);
            let energy = row.energy();
            let amplitude = state.velocity()[2 * case.model().grid().cells()];
            for (value, basis) in state.velocity().iter().zip(&initial) {
                check("velocity", *value, predicted * basis)?;
            }
            check(
                "Ohmic loss",
                energy.ohmic_heat(),
                2.0 * dt * response.magnetic * energy.kinetic_after(),
            )?;
            check(
                "viscous loss",
                energy.viscous_dissipation(),
                2.0 * dt * response.viscous * energy.kinetic_after(),
            )?;
            total_heat += energy.ohmic_heat();
            let exact = (-response.continuum * row.endpoint_time()).exp();
            writeln!(
                out,
                "{transfer:?},{n},{m},{},{},{amplitude},{predicted},{exact},{},{},{},{},{},{},{},{}",
                row.step(),
                row.endpoint_time(),
                energy.kinetic_after(),
                energy.ohmic_heat(),
                energy.viscous_dissipation(),
                energy.temporal_dissipation(),
                energy.balance(),
                row.energy_balance_ceiling(),
                row.max_divergence(),
                row.max_current_residual_amperes()
            )?;
            if row.endpoint_time() == target {
                series.frame(target, |path| {
                    write_periodic_mhd_vti(
                        path,
                        case.model(),
                        state.velocity(),
                        state.pressure(),
                        Some(receipt.cell_ohmic_heat()),
                        VtiEncoding::Base64Binary,
                    )
                })?;
            }
        }
    }
    Ok(total_heat)
}

fn main() -> Result<()> {
    let root = output_directory()?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    sweep(&[4, 8, 16], root.as_deref(), &mut out)
}

fn sweep(sizes: &[usize], root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "transfer,n,m,step,time_s,amplitude,backward_euler,continuum,kinetic_J,ohmic_J,viscous_J,temporal_J,balance_J,ceiling_J,max_div_u_s_inv,max_current_residual_A"
    )?;
    for &n in sizes {
        experiment(n, 0, Midpoint, root, out)?;
        for transfer in [Midpoint, OrientedQuadratic] {
            experiment(n, 2, transfer, root, out)?;
        }
    }
    out.flush()?;
    Ok(())
}

#[test]
fn both_transfer_laws_predict_the_entire_installed_field_and_losses() {
    let mut out = io::sink();
    let zero = experiment(4, 2, Midpoint, None, &mut out).unwrap();
    let recovered = experiment(4, 2, OrientedQuadratic, None, &mut out).unwrap();
    assert_eq!(zero, 0.0);
    assert!(recovered > 0.0);
    let refined = experiment(8, 2, Midpoint, None, &mut out).unwrap();
    let quadratic = experiment(8, 2, OrientedQuadratic, None, &mut out).unwrap();
    assert!(quadratic > refined && refined > 0.0);
}

#[test]
fn uniform_damping_resolves_both_loss_channels_on_two_meshes() {
    let drag = MODE.interaction * MODE.reference.speed / L;
    let gain = 1.0 / (1.0 + DT * drag);
    let initial = MODE.reference.density * L.powi(3) / 2.0;
    for n in [4, 8] {
        let case = MODE.build(grid([n; 3], [L; 3]).unwrap()).unwrap();
        let mut state = case.uniform_state([0.0, 0.0, 1.0], 0.0).unwrap();
        let receipt = state
            .advance(DT, case.limits(), &mut case.budget().unwrap())
            .unwrap();
        for &z in &state.velocity()[2 * case.model().grid().cells()..] {
            check("uniform gain", z, gain).unwrap();
        }
        let ledger = receipt.energy();
        check(
            "endpoint kinetic",
            ledger.kinetic_after(),
            initial * gain.powi(2),
        )
        .unwrap();
        check(
            "heat",
            ledger.ohmic_heat(),
            2.0 * DT * drag * initial * gain.powi(2),
        )
        .unwrap();
        check(
            "step loss",
            ledger.temporal_dissipation(),
            initial * (1.0 - gain).powi(2),
        )
        .unwrap();
        check("viscosity", ledger.viscous_dissipation(), 0.0).unwrap();
    }
}

#[test]
fn shear_output_links_each_pair_of_receipts_to_one_field_snapshot() {
    let run = experiment::check::Sweep::capture(4, sweep);
    run.check_rows(
        3,
        24,
        &[
            "amplitude",
            "backward_euler",
            "continuum",
            "ohmic_J",
            "balance_J",
        ],
    );
    for (id, prefix) in [
        ("Midpoint-n4-m0", "Midpoint,4,0,"),
        ("Midpoint-n4-m2", "Midpoint,4,2,"),
        ("OrientedQuadratic-n4-m2", "OrientedQuadratic,4,2,"),
    ] {
        run.check_series(
            id,
            prefix,
            8,
            DT,
            &["velocity", "pressure", "ohmic_heat"],
            |row| ("velocity", 2, row.get("amplitude")),
        );
    }
}
