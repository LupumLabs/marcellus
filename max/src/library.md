Conservative electric currents and certificates for discrete models.

A [`Circuit`] takes an orthogonal finite-volume network with positive scalar
face conductivities, cell volumes, and prescribed-potential electrodes. The
caller supplies velocity and imposed magnetic induction. The normal component
of `J = sigma (-grad(phi) + u × B)` determines each signed face current used
in continuity, Lorentz force, and Ohmic heating.

# Currents and heat

- [`Circuit::evaluate`] computes currents from the supplied [`Inputs`].
- [`Circuit::solve_potential`] finds static cell potentials within an absolute
  current tolerance. [`PotentialSolution::continuity_residual`] includes
  ideal port inflows. [`CurrentState::charge_rates`] covers represented faces.
- [`Circuit::solve_potential_with_heat_certificate`] and
  [`Circuit::solve_potential_with_port_heat_certificate`] additionally try to
  enclose the steady heat of the exact discrete circuit. A
  [`heat::HeatCheckedSolution`] retains the measured solution if certification fails.
  For a single marked face, see [`Circuit::certify_marked_branch_heat`].

Face calculations use binary64. Current and power sums accumulate the
computed binary64 contributions exactly before rounding. A certificate
bounds the quantities defined by its discrete model.

[`Block`] makes the [`Circuit`] of a box of equal cells between electrodes,
insulating walls or periodic ends.

## Evaluate a supplied potential

This one-cell circuit has a 1 S face from the cell to a grounded electrode.

```
use max::{Axis, Circuit, Face, Inputs, Limits, Node};

# fn main() -> Result<(), max::Error> {
let circuit = Circuit::new(
    vec![1.0],
    1,
    vec![Face {
        tail: Node::Cell(0),
        head: Node::Electrode(0),
        axis: Axis::X,
        distance: 1.0,
        area: 1.0,
        conductivity: 1.0,
    }],
    Limits {
        cells: 1,
        electrodes: 1,
        faces: 1,
    },
)?;
let state = circuit.evaluate(Inputs {
    cell_potential: &[2.0],
    electrode_potential: &[0.0],
    velocity: &[[0.0; 3]],
    magnetic_induction: &[[0.0; 3]],
})?;
assert_eq!(state.faces()[0].current(), 2.0); // A toward the electrode
assert_eq!(state.charge_rates(), &[-2.0]); // A of net inflow at the cell
assert_eq!(state.power().ohmic_heat(), 4.0); // W
# Ok(())
# }
```

# Transfer and witness checks

- [`mesh::BoxTransfer`] and [`mesh::TetraTransfer`] register meshes for exact paired
  forward and transpose actions. [`mesh::RigidMotionTransfer`] checks a supplied
  interpolation for preservation of force and torque under transpose scatter.
- The `cert` feature adds exact resistance updates and capacitor contact
  heat checks under `cert::circuit`.

# Fields in time

The default `field` feature solves Maxwell's equations in time on a
staggered grid. The solver keeps the net
magnetic flux out of every cell at exactly zero, and accounts for the energy of
the scheme, the heat in conductors and what leaves through openings up to
rounding. What it reports is measured and not certified.

Enable `field-io` to save or load checkpoints and write ParaView data.
The package README gives SI units, witness conventions and the order of
face data exchanged with Navier.

# Feedback control

[`governor`] is available with every feature combination. Disable the
default features for the freestanding `#![no_std]` library.
