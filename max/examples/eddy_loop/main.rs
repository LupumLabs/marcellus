//! A driven, closed RL loop with two periodic links. Emit one CSV row per interval.
//! Run with `cargo run --example eddy_loop`.

mod transition;

use std::io::{self, Write};

use max::{Axis, Circuit, Face, Limits, Node, PotentialInputs, SolveError, SolveOptions};

const INDUCTANCE: f64 = 0.25; // H

struct Winding {
    circuit: Circuit,
    resistance: f64,
}

#[derive(Clone, Copy)]
struct Drive {
    source: f64,
    motion: f64,
}

struct Interval {
    next: f64,
    induced: f64,
    potential: f64,
    currents: [f64; 2],
    cell_heat: f64,
    supplied: f64,
    mechanical: f64,
    magnetic: f64,
}

impl Interval {
    fn residual(&self) -> f64 {
        self.magnetic + self.mechanical + 2.0 * self.cell_heat - self.supplied
    }
}

impl Winding {
    fn new() -> Result<Self, max::Error> {
        let link = |from, to, conductivity| Face {
            tail: Node::Cell(from),
            head: Node::Cell(to),
            axis: Axis::X,
            area: 1.0,
            distance: 1.0,
            conductivity,
        };
        let circuit = Circuit::new(
            vec![1.0; 2],
            0,
            vec![link(0, 1, 2.0), link(1, 0, 1.0)],
            Limits {
                cells: 2,
                electrodes: 0,
                faces: 2,
            },
        )?;
        let g = circuit.conductances();
        let resistance = 1.0 / g[0] + 1.0 / g[1];
        Ok(Self {
            circuit,
            resistance,
        })
    }

    fn exact(&self, drive: Drive, initial: f64, time: f64) -> f64 {
        let steady = (drive.source + drive.motion) / self.resistance;
        steady + (initial - steady) * (-self.resistance * time / INDUCTANCE).exp()
    }

    fn step(&self, old: f64, drive: Drive, dt: f64) -> Result<Interval, SolveError> {
        let (_, next, induced) = transition::advance(
            old,
            drive.source,
            drive.motion,
            self.resistance,
            INDUCTANCE,
            dt,
        );
        // The source and induced voltage act on A -> B. Motion acts on B -> A.
        let g = self.circuit.conductances();
        let bias = g[0] * (drive.source + induced);
        let solution = self.circuit.solve_potential(
            PotentialInputs {
                electrode_potential: &[],
                velocity: &[[0.0; 3], [0.0, drive.motion, 0.0]],
                magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
                boundary_inflow: &[-bias, bias],
            },
            SolveOptions {
                tolerance_amperes: 1e-13,
                max_iterations: 1,
            },
        )?;

        // Restore the physical current on A -> B before assigning work and heat.
        let faces = solution.currents().faces();
        let currents = [faces[0].current() + bias, faces[1].current()];
        let heat = [0, 1].map(|e| dt * currents[e] * currents[e] / g[e]);
        Ok(Interval {
            next,
            induced,
            potential: solution.cell_potential()[1],
            currents,
            cell_heat: (heat[0] + heat[1]) / 2.0,
            supplied: dt * drive.source * currents[0],
            mechanical: dt * faces[1].mechanical_power(),
            magnetic: 0.5 * INDUCTANCE * (next * next - old * old),
        })
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let winding = Winding::new()?;
    let mut csv = io::BufWriter::new(io::stdout().lock());
    writeln!(
        csv,
        "dt_s,time_s,source_V,motion_V,induced_V,phi_B_V,ab_mid_A,ba_mid_A,end_A,exact_end_A,heat_A_J,heat_B_J,source_J,mechanical_J,magnetic_change_J,residual_J"
    )?;
    for sign in [1.0, -1.0] {
        let drive = Drive {
            source: 5.0 * sign,
            motion: -sign,
        };
        let initial = 1.5 * sign;
        for steps in [4, 8, 16, 32] {
            let dt = 1.0 / f64::from(steps);
            let mut old = initial;
            for k in 1..=steps {
                let row = winding.step(old, drive, dt)?;
                let time = f64::from(k) * dt;
                let midpoint = (old + row.next) / 2.0;
                let residual = row.residual();
                // Absolute diagnostics for this fixed experiment, in A and J.
                if !row.currents.iter().all(|i| (i - midpoint).abs() <= 1e-12)
                    || !residual.is_finite()
                    || residual.abs() > 1e-12
                {
                    return Err(format!("inconsistent loop at dt={dt} s, t={time} s").into());
                }
                let [ab, ba] = row.currents;
                let heat = row.cell_heat;
                writeln!(
                    csv,
                    "{dt},{time},{},{},{},{},{ab},{ba},{},{},{heat},{heat},{},{},{},{residual}",
                    drive.source,
                    drive.motion,
                    row.induced,
                    row.potential,
                    row.next,
                    winding.exact(drive, initial, time),
                    row.supplied,
                    row.mechanical,
                    row.magnetic,
                )?;
                old = row.next;
            }
        }
    }
    csv.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_interval_matches_both_orientations_of_the_shared_fixture() {
        let winding = Winding::new().unwrap();
        for s in [1.0, -1.0] {
            let drive = Drive {
                source: 5.0 * s,
                motion: -s,
            };
            let row = winding.step(1.5 * s, drive, 0.25).unwrap();
            assert_eq!((row.induced, row.potential), (-s, 3.0 * s));
            assert_eq!((row.currents, row.next), ([2.0 * s; 2], 2.5 * s));
            assert_eq!((row.cell_heat, row.supplied), (0.75, 2.5));
            assert_eq!((row.mechanical, row.magnetic), (0.5, 0.5));
            assert_eq!(row.residual(), 0.0);
        }
    }

    #[test]
    fn current_converges_at_second_order_for_drive_and_free_decay() {
        let winding = Winding::new().unwrap();
        for drive in [
            Drive {
                source: 5.0,
                motion: -1.0,
            },
            Drive {
                source: 0.0,
                motion: 0.0,
            },
        ] {
            let errors = [4, 8, 16].map(|steps| {
                let dt = 0.25 / f64::from(steps);
                let mut old = 1.5;
                for _ in 0..steps {
                    let row = winding.step(old, drive, dt).unwrap();
                    for i in row.currents {
                        assert!((i - (old + row.next) / 2.0).abs() < 1e-13);
                    }
                    assert!((INDUCTANCE * (row.next - old) + dt * row.induced).abs() < 1e-14);
                    assert!(row.residual().abs() < 1e-13);
                    if drive.source == 0.0 {
                        assert!(row.magnetic < 0.0);
                        assert_eq!(row.mechanical, 0.0);
                    }
                    old = row.next;
                }
                (old - winding.exact(drive, 1.5, 0.25)).abs()
            });
            for e in errors.windows(2) {
                assert!((3.9..4.2).contains(&(e[0] / e[1])), "{errors:?}");
            }
        }
    }
}
