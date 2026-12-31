# navier-arith

`no_std`, zero-dependency exact integer and polynomial sign-checking kernels for
Navier.

- `navier_arith::unit_sign` replays exact sign certificates, rational point
  refutations, root-bracket refutations, and weighted-square certificates for
  integer polynomials on `[0, 1]` using a fixed 35-limb (2240-bit) signed word.
- The kernel in `src/unit_sign/kernel.rs` is extracted cleanly to Lean via
  Charon and Aeneas (`proofs/Navier/UnitSignCapture/`).
- `navier_arith::hom_poly::schur` checks signed Gram row sums, strong Schur
  defects and mixed residual radii without allocating. Supply column-major
  integer numerators to `check_gram`. Its cap is on the same grid as the
  entries. Roundoff and missing coordinates require separate proofs.
- The `fourier-schur` capture covers the Gram scan and both scalar kernels.
  The public scalar methods unwrap positive inputs before the capture.
  Build `Navier.FourierSchurCapture.Recovery` in `proofs/` to check the
  link from successful calls to a whole-inverse bound. The application
  supplies the full-tail floor, stencil, row coverage, entry enclosures
  and final recovery budget.
- `hom_poly::schur::check_direct_gram` certifies a symmetric matrix from
  a rounded matrix and a candidate factor, both row-major. Use this
  for the boundary-corrected Fourier sectors. See
  `Navier.CyclicTail.DirectReplay` for the stencil obligations and
  `Navier.CyclicTail.Rayleigh` for the independent obstruction at 0.688455.
- `hom_poly::schur::check_direct_gram_panel` checks up to 512 complete
  rows at a time for orders through 2048. Retain the whole immutable
  factor and cover every row. `Navier.FourierSchurCapture.PanelCover`
  joins the checks and accounts for the error in the supplied matrix.
- `navier_arith::hom_poly::cyclic::check_cyclic_tail_floor` supplies that
  floor for viscosity one, the amplitude-six cyclic field and the tail
  outside cube two. Pass `4900` for 49/100. The valid range is `1..=10_000`.
  Values through `4902` in that range return `Ok`. Higher valid floors miss
  the row budget and return `BracketFailed`. Out-of-range inputs return
  `InvalidScale`.
- Build `Navier.CyclicTail.Certificate` to check the extracted `cyclic-tail`
  scan, the independent Lean proof on the infinite real lattice, and the
  specialization of Schur recovery. The application still binds the finite
  maps, their error budgets and the enumerated rows to the same coordinates.
- `hom_poly::cyclic::check_perturbed_floor` uses the stronger grouped-path
  theorem. Supply viscosity, absolute amplitude and perturbation bounds
  in `CyclicTailBudget` and the requested floor on one positive grid.
  At unit viscosity, amplitude six and zero perturbation, it admits 0.64.
  Build `Navier.CyclicTail.Perturbation` for the independent kernel proof
  and its link to the captured budget arithmetic.
- `hom_poly::cyclic::check_cube20_return` bounds cube-three error at
  unit viscosity and amplitude six with a bounded perturbation. Supply
  the perturbation norm cap in units of 10⁻¹⁶. The retained defect,
  assembly error, outgoing residual and tolerance share their own grid.
  Build `Navier.CyclicTail.Return` for both single and multiple right-hand
  sides. `Navier.CyclicTail.LongJump` shows why the outgoing term matters
  even with an unchanged retained matrix.
- `hom_poly::cyclic::check_velocity_loss` prices one shared weighted velocity
  budget at amplitude six. Round both caps up in units of 10⁻⁸ and the
  allowed energy loss down in units of 10⁻¹⁸. The low cap covers cube ten.
  The application supplies the reference, sensitivity and block estimates.
- `hom_poly::cyclic::check_strong_probe` tests a minimum modulus at an exact
  amplitude in thousandths. Round the required margin up in ten-thousandths.
  Supply the cube-five test norm, defect and cross estimates at twenty.
  Build `Navier.CyclicTail.Capture.Recovery` for the conditional meaning of
  both comparisons, including the two-sided inverse at a successful probe.
- `hom_poly::cyclic::check_strong_budget` uses the same three test estimates
  for all signed amplitudes in a common-grid enclosure. At viscosity one
  with no remainder it accepts 0.245199 through amplitude twenty. Charge the
  entire remainder norm. Build `Navier.CyclicTail.StrongBudget` for the
  captured status and inverse bound. This gives no energy or time-step guarantee.
- `hom_poly::cyclic::check_metric_exclusion` compares a pairing deficit
  with the response available to a metric correction. The free scalar
  exterior costs an extra absolute trace. Build `Navier.CyclicTail.Evidence`
  for both implications and run `cargo test -p navier-arith --test shear_metric`
  for the independent full-image reconstruction.
- `hom_poly::cyclic::check_peak_cell` compares squared endpoint and ceiling
  words on one positive grid for the rate-1/20 relaxation. It charges
  curvature between nodes. Equality is inconclusive. Build
  `Navier.CyclicTail.Capture.Peak` for the exact status, cell theorem and
  conditional peak enclosure.
- `hom_poly::cyclic::slab_energy_step` propagates a squared-norm cap one
  layer outward for the primal or adjoint equation. Keep the axis and grid
  fixed. The caller establishes the forcing condition. Build
  `Navier.CyclicTail.Galerkin` for the captured arithmetic, the two propagation
  bounds and the resulting low-mode error estimate. See the
  [proof notes](https://github.com/LupumLabs/marcellus/blob/main/navier/proofs/Navier/CyclicTail/README.md) for the assumptions
  and the separate experimental spectral bracket.

## Homogeneous polynomial kernels

`src/hom_poly/kernel.rs` defines the shared types and basic arithmetic.
It uses `include!` for the numbered files in `src/hom_poly/kernel_parts/`
so each item keeps its `hom_poly::kernel` path in Rust and in the
`hom-poly-direct` capture. Charon orders local declarations by source
path and line before accounting for dependencies. Keep the files numbered
in inclusion order to avoid reordering the generated Lean declarations.

The tests use ordinary modules under `src/hom_poly/tests/`. Run the
following checks from the repository root. The explicit `rustfmt` command
covers the included files that `cargo fmt` skips.

```sh
cargo test -p navier-arith hom_poly::tests
cargo fmt -p navier-arith --check
rustfmt --edition 2024 --check crates/navier-arith/src/hom_poly/kernel_parts/*.rs
```

Licensed under `AGPL-3.0-only`.
