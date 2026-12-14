use std::f64::consts::TAU;

use navier::{NumericalError, periodic::PeriodicTransport};

const LENGTH: f64 = 1.0;
const HORIZON: f64 = 1.0;
const PARTITIONS: usize = 16;

// Exact cell integrals of the continuum solution from c(0,x) = 1 + cos(2pi x)/2.
fn continuum(cells: usize, diffusivity: f64, velocity: f64, time: f64) -> Vec<f64> {
    let width = LENGTH / cells as f64;
    let wave = TAU / LENGTH;
    let half_cell = wave * width / 2.0;
    let amplitude = 0.5 * (-diffusivity * wave * wave * time).exp() * half_cell.sin() / half_cell;
    (0..cells)
        .map(|cell| {
            width * (1.0 + amplitude * (wave * (cell as f64 * width - velocity * time)).cos())
        })
        .collect()
}

fn distance(left: &[f64], right: &[f64]) -> f64 {
    assert_eq!(left.len(), right.len());
    left.iter()
        .zip(right)
        .map(|(left, right)| (left - right).abs())
        .sum()
}

fn main() -> Result<(), NumericalError> {
    println!("Unit ring, c(0,x)=1+cos(2pi x)/2, horizon=1, cell amounts.");
    println!("D_up=|v|h/2 is the leading smooth-field upwind diffusivity, not an error bound.");
    println!(
        "D_up/D is undefined for D=0. PDE errors are measured against analytic cell integrals."
    );
    println!("D,v,cells,D_up,D_up/D,PDE_L1_one,PDE_L1_16,partition_L1,mass_drift,minimum_amount");
    for (diffusivity, velocity) in [(0.002, 0.0), (0.002, -0.05), (0.002, 0.05), (0.0, 0.05)] {
        for cells in [16, 32, 64, 128] {
            let model = PeriodicTransport::new(cells, LENGTH, diffusivity, velocity)?;
            let initial = continuum(cells, diffusivity, velocity, 0.0);
            let expected = continuum(cells, diffusivity, velocity, HORIZON);
            let direct = model.evolve(&initial, HORIZON)?;
            let mut partitioned = initial.clone();
            for _ in 0..PARTITIONS {
                partitioned = model.evolve(&partitioned, HORIZON / PARTITIONS as f64)?;
            }
            let upwind = velocity.abs() * (LENGTH / cells as f64) / 2.0;
            let ratio = if diffusivity == 0.0 {
                "undefined".to_owned()
            } else {
                format!("{:.6}", upwind / diffusivity)
            };
            let drift = (direct.iter().sum::<f64>() - initial.iter().sum::<f64>()).abs();
            let minimum = direct.iter().copied().fold(f64::INFINITY, f64::min);
            println!(
                "{diffusivity},{velocity},{cells},{upwind:.6e},{ratio},{:.6e},{:.6e},{:.6e},{drift:.6e},{minimum:.6e}",
                distance(&direct, &expected),
                distance(&partitioned, &expected),
                distance(&direct, &partitioned),
            );
        }
    }
    Ok(())
}
