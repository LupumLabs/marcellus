//! Run with `cargo run --release --example heat_certificate`.
//!
//! Two-electrode resistors give an exact reference for a heat-budget decision.
//! The timings describe this fixed diagonal electrical problem on one process.
//! Circuit and input construction and reference checks are outside the trials.
//! Each call includes its own setup and endpoint accounting.

use std::error::Error;
use std::hint::black_box;
use std::time::Instant;

use max::{Axis, Circuit, Face, Limits, Node, PotentialInputs, SolveError, SolveOptions};

const CELLS: usize = 1_024;
const REPETITIONS: usize = 21;

fn elapsed<T>(attempt: impl FnOnce() -> Result<T, SolveError>) -> Result<u128, SolveError> {
    let start = Instant::now();
    drop(black_box(attempt()?));
    Ok(start.elapsed().as_nanos())
}

fn median<T: Copy + Ord>(values: &mut [T]) -> T {
    values.sort_unstable();
    values[values.len() / 2]
}

fn main() -> Result<(), Box<dyn Error>> {
    let face = |tail, head, conductivity| Face {
        tail,
        head,
        axis: Axis::X,
        distance: 1.0,
        area: 1.0,
        conductivity,
    };
    let faces = (0..CELLS)
        .flat_map(|cell| {
            let g = if cell % 2 == 0 { 3.0 } else { 7.0 };
            [
                face(Node::Electrode(0), Node::Cell(cell), g),
                face(Node::Cell(cell), Node::Electrode(1), 1.0),
            ]
        })
        .collect();
    let circuit = Circuit::new(
        vec![1.0; CELLS],
        2,
        faces,
        Limits {
            cells: CELLS,
            electrodes: 2,
            faces: 2 * CELLS,
        },
    )?;
    let zero_vectors = vec![[0.0; 3]; circuit.faces().len()];
    let zero_ports = vec![0.0; CELLS];
    let input = PotentialInputs {
        electrode_potential: &[0.0, 1.0],
        velocity: &zero_vectors,
        magnetic_induction: &zero_vectors,
        boundary_inflow: &zero_ports,
    };
    let loose = SolveOptions {
        tolerance_amperes: 1.0,
        max_iterations: 0,
    };
    let tight = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 1,
    };
    // Each series pair dissipates g/(g+1) watts across one volt. The two
    // conductance classes occur equally often.
    let exact_heat = CELLS as f64 * (3.0 / 4.0 + 7.0 / 8.0) / 2.0;
    let budget = CELLS as f64 * 3.0 / 4.0;

    let loose_result = circuit.solve_potential(input, loose)?;
    let checked = circuit.solve_potential_with_heat_certificate(input, loose)?;
    let tight_result = circuit.solve_potential(input, tight)?;
    let certificate = checked.certificate()?;
    let steady = certificate.steady_heat();
    let error = certificate.reported_error();
    let tight_heat = tight_result.currents().power().ohmic_heat();
    let loose_heat = loose_result.currents().power().ohmic_heat();
    assert_eq!(loose_result.iterations(), 0);
    assert_eq!(checked.solution().iterations(), 0);
    assert_eq!(tight_result.iterations(), 1);
    assert!(
        loose_result
            .cell_potential()
            .iter()
            .zip(checked.solution().cell_potential())
            .all(|(a, b)| a.to_bits() == b.to_bits())
    );
    assert_eq!(certificate.reported_heat(), loose_heat);
    assert_eq!(tight_heat, exact_heat);
    assert!(steady.lower() <= exact_heat && exact_heat <= steady.upper());
    assert!(error.lower() <= loose_heat - exact_heat && loose_heat - exact_heat <= error.upper());
    let decision = if steady.upper() <= budget {
        "within budget"
    } else if steady.lower() > budget {
        "above budget"
    } else {
        "undecided"
    };

    let mut timings = [[0; REPETITIONS]; 3];
    for trial in 0..REPETITIONS {
        // Rotate the three operations within each paired trial.
        for offset in 0..timings.len() {
            let method = (trial + offset) % timings.len();
            timings[method][trial] = match method {
                0 => elapsed(|| circuit.solve_potential(input, loose))?,
                1 => elapsed(|| circuit.solve_potential_with_heat_certificate(input, loose))?,
                _ => elapsed(|| circuit.solve_potential(input, tight))?,
            };
        }
    }
    let mut differences = std::array::from_fn::<_, REPETITIONS, _>(|trial| {
        timings[1][trial] as i128 - timings[2][trial] as i128
    });
    let iterations = [
        loose_result.iterations(),
        checked.solution().iterations(),
        tight_result.iterations(),
    ];
    println!(
        "{CELLS} cells, {} faces, 2 electrodes, {REPETITIONS} paired trials",
        circuit.faces().len()
    );
    for (method, name) in ["Loose solve", "Loose solve with certificate", "Tight solve"]
        .into_iter()
        .enumerate()
    {
        let microseconds = median(&mut timings[method]) as f64 / 1_000.0;
        println!(
            "{name:<28} {:>3} iterations, {microseconds:>10.3} us median",
            iterations[method]
        );
    }
    let paired_delta = median(&mut differences) as f64 / 1_000.0;
    println!("Paired median (loose with certificate minus tight): {paired_delta:+.3} us");
    println!(
        "Exact heat: {exact_heat:.9} W; loose report: {loose_heat:.9} W; tight report: {tight_heat:.9} W"
    );
    println!(
        "Certified steady heat (binary64 endpoints): [{:?}, {:?}] W",
        steady.lower(),
        steady.upper()
    );
    println!(
        "Certified signed error of loose report (binary64 endpoints): [{:?}, {:?}] W",
        error.lower(),
        error.upper()
    );
    println!("Heat budget: {budget:.9} W; certified decision: {decision}");
    Ok(())
}
