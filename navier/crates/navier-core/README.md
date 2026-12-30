# navier-core

The `no_std` fluid core of [`navier`](https://crates.io/crates/navier). It needs
`alloc` and does no I/O.

- `Grid2` is a uniform grid of rectangles, periodic or insulated on each axis,
  with one oriented face between neighbouring cells.
- `Projection2` holds the discrete divergence and gradient on that grid.
  `FaceVelocity::prepare` removes the divergence of a face velocity by conjugate
  gradients within a work budget. The source changes only on `commit`.
- `FaceGradient::certify_defect` checks a bound on the distance from a stored
  gradient to the nearest discrete gradient, in exact rational arithmetic.
- `staggered` holds fast `f64` kernels for flow in two or three dimensions, with
  periodic ends or moving no-slip walls: divergence, gradient, centred convection,
  viscosity, the terms of the energy balance, vorticity, the Q-criterion and the
  shear at walls.

## Checked projection

An operation that overflows returns an error, and so does a cell area that rounds
to zero.

```rust
use navier_core::{Boundary, Grid2, GridLimits, Projection2, ProjectionBudget, ProjectionLimits};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = GridLimits { cells: 16, faces: 32 };
    let grid = Grid2::new([4, 4], [1.0, 1.0], [Boundary::Periodic; 2], limits)?;
    let operator = Projection2::new(grid)?;

    // Flow through a single face is not divergence free.
    let mut values = vec![0.0; operator.grid().face_count()];
    values[0] = 1.0;
    let mut velocity = operator.velocity(values)?;
    assert_eq!(velocity.divergence()?.maximum(), 4.0);

    let mut budget = ProjectionBudget::new(100);
    let limits = ProjectionLimits::new(1e-9, 1e-12, 40)?;
    velocity.prepare(limits, &mut budget)?.commit();
    assert!(velocity.divergence()?.maximum() <= 1e-9);
    Ok(())
}
```

`navier` re-exports the grid and the projection from `navier::cartesian`.

## Fast kernels

The `staggered` kernels certify nothing. They have no budget and no receipt, do
not rescale the velocity, and let nonfinite values through. In return they do little more than the
arithmetic, and keep the discrete balances of mass and momentum up to rounding,
and that of energy when the velocity has no divergence.

```rust
use navier_core::staggered::{
    Cells, Ends, Faces, Layout, add_viscosity, divergence, energy_rates, work,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Periodic in x, between a wall at rest and one that slides along x.
    let walls = Ends::Walls { lower: [0.0, 0.0], upper: [1.0, 0.0] };
    let layout = Layout::new([8, 8], [1.0, 1.0], [Ends::Periodic, walls])?;
    let shear = |axis, [_, y]: [f64; 2]| if axis == 0 { y * y } else { 0.0 };
    let velocity = Faces::sample(&layout, shear)?.close();

    let mut flow = Cells::zeros(&layout)?;
    divergence(&velocity, &mut flow)?;
    assert!(flow.values().iter().all(|d| *d == 0.0));

    // In one second viscosity does the work that the walls put in, less what is dissipated.
    let nu = 0.1;
    let mut force = Faces::zeros(&layout)?;
    add_viscosity(&velocity, nu, &mut force)?;
    let rates = energy_rates(&velocity, nu);
    let balance = rates.wall_power - rates.dissipation;
    assert!((work(&force, &velocity, 1.0)? - balance).abs() < 1e-15);
    Ok(())
}
```

Version 0.1 held verifier types instead. They now live in
[`hce`](https://crates.io/crates/hce).

Licensed under AGPL-3.0-only.
