# Changelog

## 0.2.0 (2026-12-30)

### Migrating to 0.2.0

- Field callbacks, readings and errors now use `max::Axis`. Iterate with
  `Axis::ALL` and index component arrays with `axis.index()`. In 2D TM,
  the electric field and vector potential still point along `Axis::Z`.
- Defaults now include `std` and `field`. Enable `field-io` for checkpoints
  and ParaView, and `cert` for exact circuit checks. The file format is
  unchanged. For circuits alone, disable defaults and enable `std`.
- Import `Action`, `Impulse`, `Governor` and `CoupledGovernor` from
  `max::governor`. This module also works in a freestanding build with all
  features disabled.
- Import heat results and branch probes from `max::heat`. Import mesh
  registrations, transfers and rigid motion checks from `max::mesh`.
  These types moved from the crate root. Calls on `Circuit` are unchanged.
- **Breaking change from 0.1.0.** Use the `cert` feature and import
  resistance and contact heat types from `max::cert::circuit`. The five
  domain feature flags are gone. Other research witnesses, including
  two-bath covariance, are now private to tests and proof extraction.
  See the [migration guide](README.md#migrating-from-010).

### Changes for users of the development branch

- `field::Maxwell::resistive_port` connects a closed winding to one
  resistor. `field::ResistivePort::step` reports its heat as part of
  the field energy balance, with both states preserved on refusal.
- `field::Maxwell::rl_port` connects a winding to a series resistor and
  inductor. `field::RlPort::step` includes the extra stored energy and the
  resistor heat in the balance. Save the endpoint current separately when
  checkpointing the field.
- `max::governor::BoundedGovernor` integrates signed errors with a deadband,
  separate rise and fall rates and a symmetric cap. It works without `std`.
- The rectangular cavity model and its resonance readings now live in the
  [cavity dispersion example](examples/cavity_dispersion/cavity.rs).
- Construct circuits with `SeriesRlc::new` (usable in const contexts) or
  `CoupledLoops::new` (at run time). Handle component errors there and
  time step and initial state errors at `start`.
- Use `field::Limits::new` for the cell cap, `field::Domain::new` for mixed
  boundaries and `field::Setup::new` to check the grid and induction bound.
  Solver construction checks stability against the actual medium.
  The checkpoint format is unchanged.
- Read samples, step reports and energy ledgers through methods, as in
  `report.energy().after()`. Include a fallback arm when matching the
  non-exhaustive error, boundary and time step enums. This includes
  `BlockError`, `Wall` and `Span` even with the `field` feature disabled.
  Keep the returned copy when calling `setup.with_step(request)`.

## 0.1.0 (2026-12-06)

### Circuits and heat

- Added `Circuit::solve_potential` for static continuity with electrode
  voltages, ideal current ports, and one gauge per floating component.
  Acceptance measures every cell against the ampere tolerance and requires
  finite force, heat, and power accounting. Restarts and retries share the
  iteration budget.
- Added opt-in heat certificates for zero or prescribed ideal-port currents.
  They enclose exact discrete steady heat and the signed error of the reported
  heat. A certification refusal preserves the measured solution.
- Added two-probe marked-face heat intervals and watt-limit decisions. For
  drives with electrode voltages of zero or one shared positive value, with
  that positive value present, a rational compliance cutoff can decide some
  cases with overlapping probe intervals.
- Added `Circuit::prepare_resistance_patch` for exact verification of sparse
  resistance edits using registered base loads and cached unit responses.
- Added exact source-free capacitor contact resets and total energy loss.
  A witness can attribute heat to a named contact under a declared simultaneous
  constant-rate closing law.
- Added `TwoBathFrame` to certify both exterior Grams and their joint
  variance-weighted covariance, and to check real-rational completion.
- Added `Circuit::conductances`, which returns the stored binary64 face
  conductances in face order.

### Mesh transfers and witness checks

- Added exact forward and transpose actions for registered Cartesian box and
  affine tetrahedral meshes. `BoxTransfer` can recover matching grids when
  the width-based denominator overflows. `TetrahedronMotion` checks orientation
  along a declared affine vertex motion.
- Added `RigidMotionTransfer` to check that transpose scatter preserves net
  force and torque for a supplied sparse rigid-motion-reproducing interpolation.
- Added exact checks for exterior cancellation, positive path tails, and
  sparse rotation and reset polygons.
- Added signed work and curl certificates, frozen work receipts, rational
  ellipsoid bounds, and reciprocal gradient defect witnesses.
- Added Whitney curl budget checks across two patches, chains, trees, and
  seam graphs, plus bounded planar Whitney remaps and vacuum midpoint replay.
- Added annulus loop observation capture for a time edge or a declared word
  of midpoint steps. Added a two-coordinate residual bank for the fixed PEC
  square with a certificate for signed projection error at each prefix.
- Added `ledger_step::verify` to admit one remesh step certificate for a read
  ledger. A factor `L`, `d` with nonnegative pivots must leave a residual
  whose signed diagonal entry in each row is at least the sum of the absolute
  off-diagonal entries, so the step matrix is positive semidefinite. Replay
  clears denominators in signed 512-bit words and refuses larger
  intermediates.

### Fracture bounds and flow replays

- Added `collective_fracture::verify`, which replays a postorder trace of
  envelope stages for a scalar spring forest with prescribed displacements.
  The returned rational bounds from below the elastic energy of the retained
  springs plus the rupture charges of the ruptured ones, for every rupture
  mask of the current springs and every real displacement satisfying the
  anchors. A join is either a pruned Cartesian stage or an ordered refinement
  of two covers. Replay borrows its tables and enforces size and work budgets.
- Added `fracture_load_interval::verify` for an affine change of anchor
  displacements. It replays both endpoint traces and checks a displacement
  lift with running intact-energy bounds. For a load parameter `t` in
  `[0, 1]`, `Receipt::verify_at` first checks that the target forest has the
  registered springs, stiffnesses, rupture charges and anchored vertices, with
  anchors at the start anchors plus `t` times the lift. It then accepts a
  lower bound that does not exceed the corrected secant.
- Added `switched_quadratic_read::verify`, which admits a spanning witness
  showing that a quadratic read vanishes from the declared initial state after
  every finite word of the declared exact matrix exponential flows with
  nonnegative durations.
- Added `euler_word::verify`, which checks each step of a bounded rational
  trace against the backward Euler equation for its submitted generator, and
  `guard_face_euler_word::verify` for implicit Euler words of the fixed two-mode guard-face model.
  The latter also checks that the squared change in coordinate 2 between the
  initial and terminal states is at most the squared submitted read multiplier
  times the Euclidean energy loss.
- Added `euler_word::window::verify_two_rate` to check whether an exact flow
  mixture represents a selected admitted Euler step within a deadline. It can
  admit the window, exclude it when both tested rates occur, or report that
  the evidence leaves the question unresolved. `verify_grouped` and
  `verify_anchors` check supplied exact moment laws within the same window.
  Anchor replay allows at most twice as many distinct support nodes as checked
  positive degrees. It compares nodes with the reciprocal Taylor cutoff, so
  support checks can succeed when multiplying a node by the Taylor sum would
  exceed the arithmetic profile. Replay can certify exact fitted anchors
  with positive signed masses, without forming radius or error squares.
  One-moment perturbed fits can use the equivalent linear facet and
  displacement comparisons.
- Added `guard_face_envelope_replay::verify`, which admits six submitted rows certifying
  that the active envelope of the fixed two-mode guard-face model descends under its exact
  flows, and `rational_envelope_violation::verify`, which checks a rational
  point where the cited quadratic piece attains the maximum over the supplied
  pieces and has a strictly positive derivative along the flow.
- Added `implicit_euler_rows::produce`, which computes exact implicit Euler
  weights from a row-stochastic forward hull matrix and checks their defining
  identity.

### Numerical behavior and verification

- Changed from 0.0.1: `Circuit::evaluate` sums the computed binary64 face
  contributions to charge rates, electrode supplies, and power totals exactly
  and rounds each total once, where 0.0.1 rounded a running sum at every
  contribution. Each running subtotal must still round finite.
  `Power::balance_residual` now rounds once from the exact channel sums
  instead of subtracting the rounded totals.
  `CurrentState::check_steady` compares the exact sum before rounding, so a
  refused rate can round to the tolerance.
- The package verifier exercises supplied potentials and a heterogeneous
  steady solve against the pinned Navier `0.2.0` `Grid2` API, including local
  velocity reconstruction, force transfer, and heat scatter.

### Upgrading from development snapshots

- Update imports from `_euler_word` to `guard_face_euler_word`, from
  `_replay` to `guard_face_envelope_replay`, and from
  `_implicit_rows` to `implicit_euler_rows`.
- Update extraction commands to use `guard-face-euler-word` in place of
  `euler-word` and `guard-face-envelope-replay` in place of
  `replay`.
- Add a match arm for `BranchHeatProbeError::CutoffDrive` in exhaustive matches
  of branch heat probe errors. It reports a drive outside the two-level cutoff
  model.
- Add a match arm for `HeatCertificateError::IncompatiblePorts` in exhaustive
  matches of heat certificate errors. It reports a floating component with
  nonzero exact total prescribed inflow. The zero-port entry point reports
  `NonzeroPort` for a nonzero port. `WitnessImbalance` identifies a mismatch
  between the witness outflow and prescribed inflow.

## 0.0.1 (2026-10-03)

The initial release evaluates supplied potentials on orthogonal resistive face
networks. It includes prescribed-potential electrodes, conservative signed
current scatter, charge-density residuals, and shared Lorentz force, Ohmic
heating, and power accounting. The release includes a periodic damping
example and numerical and refusal tests. It uses `AGPL-3.0-only` and the Rust
standard library alone.
