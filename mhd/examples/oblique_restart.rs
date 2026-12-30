//! Split a decaying oblique CT wave into free and driven restarts.
//! CSV on stdout. An optional new directory receives frames and checkpoints.

#![allow(clippy::disallowed_methods)]

mod experiment;

use std::{
    fs::File,
    io::{self, Write},
    num::NonZeroU32,
    path::Path,
    sync::Arc,
};

use experiment::{Result, Series, output_directory};
use mhd::{
    hall_ct::{
        HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtReceipt, HallCtSpec,
        HallCtState, HallCtWorkspace,
    },
    io::{
        VtiEncoding,
        checkpoint::{Frame, Limits, read_hall},
        write_hall_ct_vti,
    },
    simplicial_helicity::periodic_helicity,
};

const GRID: HallCtGridLimits = HallCtGridLimits { max_sites: 64 };
const RESTART: Limits = Limits::new(64, 2048);
const SOLVE: HallCtLimits = HallCtLimits {
    max_iterations: NonZeroU32::new(64).unwrap(),
    faraday_residual: 1e-14,
    divergence: 1e-12,
    energy_balance: 1e-12,
    relaxation: 1.0,
};
const ETA: f64 = 0.125;
// Each of the three unit-spaced axes contributes 4 sin²(π/4).
const RATE: f64 = ETA * 6.0;
const ENERGY: f64 = 3.0 / 8.0;
const HELICITY: f64 = -1.0 / 32.0;

fn phase(site: usize) -> usize {
    (site % 4 + site / 4 % 4 + site / 16) % 4
}

// One step along any axis advances this edge potential by a quarter cycle.
fn edge(q: usize) -> [f64; 3] {
    let x = [1.0, 0.0, -1.0, 0.0][q % 4];
    let y = [0.0, 1.0, 0.0, -1.0][q % 4];
    [x, y, -x - y].map(|a| a / 32.0)
}

fn flux(site: usize, amplitude: f64) -> [f64; 3] {
    let q = phase(site);
    let [x, y, z] = std::array::from_fn(|a| amplitude * (edge(q + 1)[a] - edge(q)[a]));
    [z - y, x - z, 1.0 + (y - x)]
}

struct Trajectory {
    state: HallCtState,
    workspace: HallCtWorkspace,
    budget: HallCtBudget,
}

impl Trajectory {
    fn new(state: HallCtState) -> Result<Self> {
        Ok(Self {
            workspace: HallCtWorkspace::for_model(state.model())?,
            state,
            budget: HallCtBudget::new(4_000_000),
        })
    }

    fn step(&mut self, dt: f64, external_emf: Option<&[[f64; 3]]>) -> Result<HallCtReceipt> {
        Ok(self.state.advance(
            dt,
            HallCtControl { external_emf },
            SOLVE,
            &mut self.workspace,
            &mut self.budget,
        )?)
    }

    fn bytes(&self) -> Result<Vec<u8>> {
        let mut data = Vec::new();
        Frame::hall(&self.state).write_to(&mut data)?;
        Ok(data)
    }
}

#[derive(Clone, Copy)]
enum Branch {
    Free,
    Held,
}

impl Branch {
    fn name(self) -> &'static str {
        match self {
            Self::Free => "free",
            Self::Held => "held",
        }
    }
}

struct Trace {
    branch: Branch,
    series: Series,
    rate: u32,
    gain: f64,
}

impl Trace {
    fn record(
        &mut self,
        state: &HallCtState,
        r: HallCtReceipt,
        out: &mut impl Write,
    ) -> Result<()> {
        let step = u32::try_from(r.step())?;
        let switch = self.rate / 4;
        let driven = matches!(self.branch, Branch::Held) && step > switch;
        let power = if driven { switch } else { step };
        let amplitude = self.gain.powi(power as i32);
        let midpoint = if driven {
            amplitude
        } else {
            self.gain.powi((power - 1) as i32) * (1.0 + self.gain) / 2.0
        };
        let loss = 2.0 * RATE * r.duration() * ENERGY * midpoint.powi(2);
        let work = if driven { loss } else { 0.0 };
        let h = periodic_helicity([4; 3], state.flux(), 1e-11)?;
        let target = HELICITY * amplitude.powi(2);
        let energy = r.magnetic_energy_after() - 32.0;
        check(
            "time",
            r.endpoint_time(),
            f64::from(step) / f64::from(self.rate),
        )?;
        check("fluctuation energy", energy, ENERGY * amplitude.powi(2))?;
        check("helicity", h.whitney(), target)?;
        check("ohmic loss", r.ohmic_dissipation(), loss)?;
        check("drive work", r.external_work(), work)?;
        for (i, row) in state.flux().iter().enumerate() {
            for (&value, expected) in row.iter().zip(flux(i, amplitude)) {
                check("face flux", value, expected)?;
            }
        }
        // Exact-in-time solution of the same grid ODE with the same fixed drive.
        let t = r.endpoint_time();
        let exact = if driven {
            amplitude + ((-RATE * 0.25).exp() - amplitude) * (-RATE * (t - 0.25)).exp()
        } else {
            (-RATE * t).exp()
        };
        writeln!(
            out,
            "{},{},{step},{t},{},{target},{},{},{energy},{},{},{},{},{}",
            self.branch.name(),
            self.rate,
            h.whitney(),
            HELICITY * exact.powi(2),
            h.max_correction(),
            r.ohmic_dissipation(),
            r.external_work(),
            r.energy_defect(),
            r.max_divergence(),
            r.max_faraday_residual()
        )?;
        if step.is_multiple_of(self.rate / 8) {
            self.series.frame(t, |path| {
                write_hall_ct_vti(path, state, VtiEncoding::Base64Binary)
            })?;
        }
        Ok(())
    }
}

fn check(name: &str, value: f64, expected: f64) -> Result<()> {
    if (value - expected).abs() <= 2e-11 {
        Ok(())
    } else {
        Err(format!("{name} measured {value}, predicted {expected}").into())
    }
}

fn trial(rate: u32, root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    let dt = 1.0 / f64::from(rate);
    let half = RATE * dt / 2.0;
    let gain = (1.0 - half) / (1.0 + half);
    let model = HallCtSpec::uniform([4; 3], [1.0; 3], 0.0, ETA, GRID)?.build(GRID)?;
    let initial = (0..64).map(|i| flux(i, 1.0)).collect();
    let mut live = Trajectory::new(HallCtState::new(Arc::clone(&model), initial, 0.0, 0.0)?)?;
    let trace = |branch: Branch| -> Result<Trace> {
        Ok(Trace {
            branch,
            series: Series::new(root, &format!("{}-{rate}", branch.name()))?,
            rate,
            gain,
        })
    };
    let mut free = trace(Branch::Free)?;
    let mut held = trace(Branch::Held)?;
    for _ in 0..rate / 4 {
        let r = live.step(dt, None)?;
        free.record(&live.state, r, out)?;
        held.record(&live.state, r, out)?;
    }

    let source = live.bytes()?;
    let file = root.map(|dir| dir.join(format!("switch-{rate}.mhd")));
    if let Some(path) = &file {
        Frame::hall(&live.state).save(path)?;
    }
    let restore = || -> Result<Trajectory> {
        let model = Arc::clone(&model);
        let state = match &file {
            Some(path) => read_hall(File::open(path)?, model, RESTART, SOLVE.divergence)?,
            None => read_hall(&source[..], model, RESTART, SOLVE.divergence)?,
        };
        let run = Trajectory::new(state)?;
        if run.bytes()? != source {
            return Err("checkpoint differs from the switch state".into());
        }
        Ok(run)
    };
    let mut resumed = restore()?;
    let mut forced = restore()?;
    // Faraday contributes -curl(E). Cancel diffusion at the predicted switch amplitude.
    let scale = -RATE * gain.powi((rate / 4) as i32);
    let emf: Vec<_> = (0..64).map(|i| edge(phase(i)).map(|a| scale * a)).collect();
    for _ in 0..rate / 4 {
        let reference = live.step(dt, None)?;
        let replay = resumed.step(dt, None)?;
        if reference != replay || live.bytes()? != resumed.bytes()? {
            return Err(format!("restart mismatch at step {}", reference.step()).into());
        }
        free.record(&resumed.state, replay, out)?;
        let r = forced.step(dt, Some(&emf))?;
        held.record(&forced.state, r, out)?;
    }
    Ok(())
}

fn sweep(rates: &[usize], root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "branch,steps_per_s,step,time_s,whitney_Wb2,midpoint_Wb2,semidiscrete_Wb2,correction_Wb,fluctuation_J,ohmic_J,external_J,defect_J,div_Wb,residual_Wb"
    )?;
    for &rate in rates {
        if !matches!(rate, 16 | 32 | 64) {
            return Err("unsupported sampling rate".into());
        }
        trial(rate as u32, root, out)?;
    }
    out.flush()?;
    Ok(())
}

fn main() -> Result<()> {
    let root = output_directory()?;
    sweep(
        &[16, 32, 64],
        root.as_deref(),
        &mut io::BufWriter::new(io::stdout().lock()),
    )
}

#[test]
fn oblique_initial_flux_carries_only_full_helicity() {
    use mhd::{interop::Axis3, simplicial_helicity::axial_helicity};
    let initial: Vec<_> = (0..64).map(|i| flux(i, 1.0)).collect();
    for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
        assert_eq!(axial_helicity([4; 3], &initial, axis).unwrap(), 0.0);
    }
    let h = periodic_helicity([4; 3], &initial, 0.0).unwrap();
    assert_eq!(h.whitney(), HELICITY);
    assert_eq!(h.max_correction(), 0.0);
}

#[test]
fn unforced_helicity_has_second_order_time_convergence_and_drive_replaces_losses() {
    let mut csv = Vec::new();
    sweep(&[16, 32, 64], None, &mut csv).unwrap();
    let csv = std::str::from_utf8(&csv).unwrap();
    let mut errors = Vec::new();
    let mut driven_rows = 0;
    for row in csv.lines().skip(1) {
        let f: Vec<_> = row.split(',').collect();
        let value = |i: usize| f[i].parse::<f64>().unwrap();
        assert!(value(9) > 0.0);
        if f[0] == "held" && value(3) > 0.25 {
            assert!((value(10) - value(9)).abs() <= 1e-12);
            assert!(value(10) > 0.0);
            // Integrate the constant source from the switch against free decay.
            let t = value(3);
            let hz = f[1].parse::<i32>().unwrap();
            let rate = f64::from(hz);
            let drive = ((8.0 * rate - 3.0) / (8.0 * rate + 3.0)).powi(hz / 4);
            let a = (-0.75 * t).exp() - drive * (-0.75 * (t - 0.25)).exp_m1();
            assert!((value(6) + a * a / 32.0).abs() < 1e-15);
            assert!(value(6) < value(5));
            driven_rows += 1;
        } else {
            assert_eq!(value(10), 0.0);
        }
        if f[0] == "free" && value(3) == 0.5 {
            errors.push((value(4) - value(6)).abs());
        }
    }
    assert_eq!(driven_rows, 28);
    assert_eq!(errors.len(), 3);
    for w in errors.windows(2) {
        assert!((3.99..4.01).contains(&(w[0] / w[1])));
    }
}

#[test]
fn disk_restarts_match_uninterrupted_state_and_publish_both_series() {
    let run = experiment::check::Sweep::capture(16, sweep);
    run.check_rows(3, 16, &["whitney_Wb2", "correction_Wb", "external_J"]);
    for branch in ["free", "held"] {
        run.check_series(
            &format!("{branch}-16"),
            &format!("{branch},16,"),
            8,
            1.0 / 16.0,
            &["magnetic_field", "current_density"],
            // At cell zero Bx = (−1 + 3) a / 2 and helicity = −32 a².
            |row| ("magnetic_field", 0, (-row.get("whitney_Wb2") / 32.0).sqrt()),
        );
    }
}
