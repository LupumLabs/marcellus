use navier_tunnel::{
    Domain, Face, Flow, Grid, Probe, ProbeConfig, ProbeObservation, ProbeTerminal, SolverOptions,
    solve,
};

mod policies;

use policies::{Controller, rollout};

const CONFIG: ProbeConfig = ProbeConfig {
    start_m: [0.0625, 0.125, 0.125],
    finish_x_m: 0.6875,
    target_y_m: 0.125,
    gate_half_width_m: 0.015625,
    max_lateral_velocity_m_s: 1.0,
    tick_s: 0.015625,
    horizon_s: 1.5,
};

fn fixture_flow(blocked: bool) -> Result<Flow, navier_tunnel::Error> {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 0.25)?;
    let mut solid = vec![false; grid.cell_count()];
    if blocked {
        solid[grid.index([1, 1, 0]).unwrap()] = true;
    }
    solve(Domain::new(grid, solid)?, 1.0, SolverOptions::default())
}

#[derive(Default)]
struct Summary {
    hits: usize,
    finishes: usize,
    walls: usize,
    solids: usize,
    exits: usize,
    timeouts: usize,
    sum_finish_error_m: f64,
    max_finish_error_m: f64,
    sum_effort_m: f64,
    sum_score: f64,
}

impl Summary {
    fn record(&mut self, observation: ProbeObservation) {
        let outcome = observation.outcome.expect("rollout must reach an outcome");
        match outcome.terminal {
            ProbeTerminal::Finished { gate_hit } => {
                self.finishes += 1;
                self.hits += usize::from(gate_hit);
                self.sum_finish_error_m += outcome.target_error_m;
                self.max_finish_error_m = self.max_finish_error_m.max(outcome.target_error_m);
            }
            ProbeTerminal::Wall { .. } => self.walls += 1,
            ProbeTerminal::Solid { .. } => self.solids += 1,
            ProbeTerminal::Exited { .. } => self.exits += 1,
            ProbeTerminal::TimedOut => self.timeouts += 1,
        }
        self.sum_effort_m += observation.effort_m;
        self.sum_score += outcome.score;
    }

    fn print(&self, fixture: &str, controller: Controller, starts: usize) {
        let mean_score = self.sum_score / starts as f64;
        let mean_effort_mm = 1_000.0 * self.sum_effort_m / starts as f64;
        let error_mm = if self.finishes == 0 {
            String::from("n/a")
        } else {
            let mean = 1_000.0 * self.sum_finish_error_m / self.finishes as f64;
            let max = 1_000.0 * self.max_finish_error_m;
            format!("{mean:.3}/{max:.3}")
        };
        println!(
            "{fixture:<13} {:<10} {:>4} {:>8} {:>5} {:>6} {:>5} {:>8} {error_mm:>17} \
             {mean_effort_mm:>11.3} {mean_score:>10.4}",
            controller.name(),
            self.hits,
            self.finishes,
            self.walls,
            self.solids,
            self.exits,
            self.timeouts,
        );
    }
}

fn check_contact(
    fixture: &str,
    flow: &Flow,
    command_m_s: f64,
    expected: ProbeTerminal,
) -> Result<(), navier_tunnel::ProbeError> {
    let mut probe = Probe::new(
        flow,
        ProbeConfig {
            start_m: [0.28125, 0.1875, 0.125],
            tick_s: 0.25,
            ..CONFIG
        },
    )?;
    let contact = probe.step(command_m_s)?;
    let outcome = contact
        .outcome
        .expect("the held command reaches a boundary");
    assert_eq!(outcome.terminal, expected);
    assert_eq!(outcome.score, 0.0);
    println!(
        "{fixture:<13} {command_m_s:+.1} m/s -> {:?} at {:.6} s, [{:.6}, {:.6}, {:.6}] m",
        outcome.terminal,
        contact.elapsed_s,
        contact.position_m[0],
        contact.position_m[1],
        contact.position_m[2],
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let fixtures = [
        ("empty", fixture_flow(false)?),
        ("blocked lane", fixture_flow(true)?),
    ];
    let starts_y_m: [f64; 8] = core::array::from_fn(|i| (2 * i + 1) as f64 / 32.0);
    println!(
        "Paired starts at x = {} m, z = {} m and y in {starts_y_m:?} m.",
        CONFIG.start_m[0], CONFIG.start_m[2],
    );
    println!(
        "Finish at x = {} m with gate y = {} ± {} m.",
        CONFIG.finish_x_m, CONFIG.target_y_m, CONFIG.gate_half_width_m,
    );
    println!(
        "Mean/max gate error among finishes. Effort and score averaged over all starts.\n\
         Fixture       Controller Hits Finishes Walls Solids Exits Timeouts    Error (mm)      Effort (mm)      Score"
    );
    for (fixture, flow) in &fixtures {
        for controller in Controller::ALL {
            let mut summary = Summary::default();
            for y in starts_y_m {
                let mut start_m = CONFIG.start_m;
                start_m[1] = y;
                let mut probe = Probe::new(flow, ProbeConfig { start_m, ..CONFIG })?;
                summary.record(rollout(&mut probe, controller)?);
            }
            summary.print(fixture, controller, starts_y_m.len());
        }
    }

    println!("\nContact checks with one held command of up to 0.25 s");
    check_contact(
        "empty",
        &fixtures[0].1,
        -1.0,
        ProbeTerminal::Wall { face: Face::YMin },
    )?;
    check_contact(
        "blocked lane",
        &fixtures[1].1,
        1.0,
        ProbeTerminal::Solid { cell: [1, 1, 0] },
    )?;
    Ok(())
}
