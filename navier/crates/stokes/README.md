# Stokes

`stokes` solves steady and backward-Euler modes of incompressible Stokes flow
on periodic domains. It returns the Fourier coefficients of velocity and
pressure. The crate supports `no_std` and requires Rust 1.98 or newer.

```toml
[dependencies]
stokes = "0.2"
```

## Steady mode

```rust
use stokes::{Complex64, StokesError, solve_mode};

fn main() -> Result<(), StokesError> {
    let force = [0.0, 1.0, 0.0].map(|real| Complex64::new(real, 0.0));
    let mode = solve_mode([1.0, 0.0, 0.0], force, 2.0, [0.0; 3])?;
    assert_eq!(mode.velocity[1], Complex64::new(0.5, 0.0));
    Ok(())
}
```

The steady solver uses scaled arithmetic and may allocate for exact
arithmetic when the floating-point result is uncertain.

## Staggered backward-Euler mode

Pass the assembled momentum right-hand side, timestep, and discrete mode to
`solve_backward_euler_mode`. The nonmean mode uses the prescribed gradient
symbol and viscous decay rate. The mean mode returns zero pressure. The
solver uses fixed storage, including on its exact path.
`solve_backward_euler_mode_with_admission` lets callers budget that scratch
before the exact path runs.

The [API documentation](https://docs.rs/stokes/0.2.0/stokes/) describes both
solvers and their input conventions.

Version 0.2 removes the `navier!` macro from 0.1. Stokes 0.2 is licensed
under the GNU Affero General Public License, version 3 only.
