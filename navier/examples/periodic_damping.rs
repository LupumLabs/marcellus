//! Periodic low-induction Lorentz damping with no electrode electric power.
use navier::maxwell::{Axis, Circuit, Face, Inputs, Limits, Node};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Three periodic x faces; no exterior electrode or external electric power.
    let faces = (0..3)
        .map(|i| Face {
            tail: Node::Cell(i),
            head: Node::Cell((i + 1) % 3),
            axis: Axis::X,
            distance: 0.25,
            area: 0.5,
            conductivity: 3.0,
        })
        .collect();
    let circuit = Circuit::new(
        vec![0.125; 3],
        0,
        faces,
        Limits {
            cells: 3,
            electrodes: 0,
            faces: 3,
        },
    )?;
    let state = circuit.evaluate(Inputs {
        cell_potential: &[0.0; 3],
        electrode_potential: &[],
        velocity: &[[0.0, 1.0, 0.0]; 3],
        magnetic_induction: &[[0.0, 0.0, 2.0]; 3],
    })?;
    state.check_steady(1e-12)?;
    let power = state.power();
    println!(
        "current={} A; Lorentz work={} W; Ohmic heat={} W; balance={} W",
        state.faces()[0].current(),
        power.mechanical_power(),
        power.ohmic_heat(),
        power.balance_residual()
    );
    Ok(())
}
