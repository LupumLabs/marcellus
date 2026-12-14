//! A bounded, normalized-area linear water response experiment.
use navier::free_surface::response::*;

#[path = "prescribed_surface_response/observation.rs"]
mod observation;

const CELLS: usize = 32;
const DURATION: f64 = 1.0 / 32.0;
const WORK: u64 = 100_000_000;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let arguments: Vec<_> = std::env::args_os().skip(1).take(7).collect();
    match observation::Command::parse(&arguments)? {
        observation::Command::Summary => summary(),
        observation::Command::Help => {
            println!("{}", observation::HELP);
            Ok(())
        }
        observation::Command::Export(plan) => {
            observation::export_file(&plan)?;
            Ok(())
        }
    }
}

fn experiment_operator() -> Result<Operator, Error> {
    let parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7])?;
    Operator::new(parameters, VerticalOrder::new(6, 6)?)
}

/// How the experiment's traction changes in time. Scene data, not physics:
/// both are the receipts' affine traction of one unchanged model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Schedule {
    /// On at `t = 0` from rest, off at `1/2` s: load words jump at both.
    Step,
    /// Join amplitudes `3 s^2 - 2 s^3` up over `[0, 1/8]` s and down over
    /// `[1/2, 5/8]` s, affine within each cell: continuous at every join.
    Ramp,
}

/// Cells of one ramp, and the join where the step and the down ramp start.
const RAMP_CELLS: usize = 4;
const SHUTOFF: usize = 16;

impl Schedule {
    /// Load amplitudes at the start and end of cell `index`.
    fn amplitudes(self, index: usize) -> [f64; 2] {
        match self {
            Self::Step => [f64::from(u8::from(index < SHUTOFF)); 2],
            Self::Ramp => [index, index + 1].map(ramp),
        }
    }
}

/// The ramp amplitude at join `join`; dyadic, so exact in binary64.
fn ramp(join: usize) -> f64 {
    let smooth = |steps: usize| {
        let s = steps.min(RAMP_CELLS) as f64 / RAMP_CELLS as f64;
        s * s * (3.0 - 2.0 * s)
    };
    if join <= SHUTOFF {
        smooth(join)
    } else {
        1.0 - smooth(join - SHUTOFF)
    }
}

fn loads(amplitude: f64) -> Loads {
    let mut loads = [Traction::ZERO; MODES];
    if amplitude != 0.0 {
        loads[0].normal = [0.01 * amplitude, 0.02 * amplitude];
        loads[0].shear[0] = [0.002 * amplitude, -0.001 * amplitude];
        loads[2].shear = [[-0.002 * amplitude, 0.0], [0.001 * amplitude, 0.0]];
    }
    loads
}

fn advance_cell<'o>(
    state: &mut State<'o>,
    index: usize,
    schedule: Schedule,
    budget: &mut Budget,
) -> Result<Receipt<'o>, Error> {
    let [start, end] = schedule.amplitudes(index);
    let cell = state
        .operator()
        .traction_cell(state.time(), DURATION, loads(start), loads(end))?;
    Ok(state
        .prepare(&cell, Method::RadauIIA, Limits::default(), budget)?
        .commit())
}

fn summary() -> Result<(), Box<dyn std::error::Error>> {
    let operator = experiment_operator()?;
    let mut state = operator.rest(0.0)?;
    let mut budget = Budget::new(WORK);
    println!(
        "time,height_cos,height_sin,kinetic_J_m2,potential_J_m2,normal_work_J_m2,longitudinal_work_J_m2,transverse_work_J_m2"
    );
    for i in 0..CELLS {
        let receipt = advance_cell(&mut state, i, Schedule::Step, &mut budget)?;
        let d = receipt.diagnostics();
        println!(
            "{:.6},{:.9e},{:.9e},{:.9e},{:.9e},{:.9e},{:.9e},{:.9e}",
            state.time(),
            state.values()[0].height[0],
            state.values()[0].height[1],
            d.endpoint_energy.kinetic,
            d.endpoint_energy.potential,
            d.stage_work.normal,
            d.stage_work.longitudinal,
            d.stage_work.transverse
        );
    }
    Ok(())
}
