//! Velocity along both centrelines at Re = 100.
//! Run `cargo run --release --example cavity_centrelines`.

use std::{
    error::Error,
    io::{self, Write},
};

use navier::flow::{Case, TimeStep};

fn measure(n: usize) -> Result<Vec<[f64; 3]>, Box<dyn Error>> {
    let mut flow = Case::LidDrivenCavity { reynolds: 100.0 }.build([n, n])?;
    flow.advance_to(15.0, TimeStep::Cfl(0.9))?;
    let vertical = flow.probe_line([0.5, 0.0], [0.5, 1.0], 17)?;
    let horizontal = flow.probe_line([0.0, 0.5], [1.0, 0.5], 17)?;
    let up = vertical.sample_flow(&flow)?;
    let across = horizontal.sample_flow(&flow)?;
    Ok(up
        .zip(across)
        .map(|(([_, s], u), (_, v))| [s, u.velocity[0], v.velocity[1]])
        .collect())
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut out = io::stdout().lock();
    writeln!(out, "n,s,u_vertical,v_horizontal")?;
    for n in [16, 32] {
        for [s, u, v] in measure(n)? {
            writeln!(out, "{n},{s:.4},{u:.8},{v:.8}")?;
        }
    }
    Ok(out.flush()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_centreline_components_approach_the_reference() {
        let coarse = measure(16).unwrap();
        let fine = measure(32).unwrap();
        assert_eq!(fine[0], [0.0, 0.0, 0.0]);
        assert_eq!(fine[16], [1.0, 1.0, 0.0]);
        // Quarter stations from Marchi, Suero and Araki, table 6.
        // A single point can improve by cancellation, especially v at the centre.
        for (axis, profile) in [
            (1, [-0.1419301, -0.2091491, 0.0278744]),
            (2, [0.1792433, 0.0575366, -0.2278273]),
        ] {
            let max_error = |rows: &[[f64; 3]]| {
                [4, 8, 12]
                    .into_iter()
                    .zip(profile)
                    .map(|(i, reference)| (rows[i][axis] - reference).abs())
                    .fold(0.0, f64::max)
            };
            assert!(max_error(&fine) < max_error(&coarse));
            assert!(max_error(&fine) < 0.01);
        }
    }
}
