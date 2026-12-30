# Standalone Lean proof check

This Lake package builds the modules listed in `lakefile.toml` under the pinned
Lean toolchain and Mathlib lock. The standalone checkout needs this package and
those modules in `proofs/Mhd/`.

- [DeletionCurrentTransfer](../Mhd/LocalHeat/DeletionCurrentTransfer.lean) proves
  that projecting the restricted old conserved current agrees with
  projecting the restricted drive when surviving incidences and resistances
  are inherited. The deleted signed currents determine the repair demand.
  The two histories agree
  on total heat before and after deletion and on prior owner heat at vertex
  `3`. The repaired owner heats at that vertex are `1/4` and `9/4`. The
  regional monotonicity criterion quantifies over traces of old conserved currents.
- [FixedEmfOwnerHeat](../Mhd/LocalHeat/FixedEmfOwnerHeat.lean) uses a known step
  `h > 0` to change each resistance to `r[e] * (1 + h * w[e])` on the
  same topology with `0 <= w[e] <= cap` and fixed signed electromotive
  force. Let `d` be the old corrected-current energy minus the new
  corrected-current energy, each evaluated with its own resistances.
  The original owner heat at unit duration lies between `d / h` and
  `(1 + h * cap) * d / h`. For a nonnegative duration, multiply each
  endpoint by that duration. Freezing the raw drive gives a negative
  drop in the triangle control.
- [LocalHeatWitnessFusion](../Mhd/LocalHeat/LocalHeatWitnessFusion.lean) combines
  independent flow and potential trials for one weighted graph and signed
  demand. A shared coefficient leaves a sharp positive gap on two edges.
- [SwitchedHeatObservation](../Mhd/Joule/SwitchedHeatObservation.lean) preserves
  agreement on owner heat under every shared switch word when the initial
  states agree on each supplied generator, their span contains the paired
  owner forms, and every switch pullback preserves that span. The delayed
  counterexample uses a rational linear model with equal total energy at
  every stage and positive semidefinite owner and complement forms.

- [DyadicGraphObstruction](../Mhd/LocalHeat/DyadicGraphObstruction.lean) proves
  that a conserved modular current `y` with `r[e] * y[e]` equal to each
  oriented potential drop can obstruct grid replay. For positive integer
  resistances `r` and signed integer source `j`, detection is the sum of
  `r[e] * y[e] * j[e]` in the same odd residue ring, of modulus at least
  three. Nonzero detection excludes the exact correction for `j` from
  every dyadic current grid. The detection residue can be a nonunit.
- [DyadicObstructionReuse](../Mhd/LocalHeat/DyadicObstructionReuse.lean) lifts checked
  edge equations to all edges when the checked set covers the current
  support and every edge incident to a nonzero potential. On a fixed
  oriented topology with unchanged material off a complete edit set,
  checking equality of the edited weighted coefficients preserves each
  signed source's pairing. The triangle regressions show a preserved row,
  a broken cut with unchanged detection product, and a gradient change
  that preserves annihilation while changing detection. The sparse
  coverage controls verify omission for a zero-current edge with two zero
  endpoint potentials and show how scanning current support alone can miss
  a nonzero jump.
- [ExteriorReadBudget](../Mhd/LocalHeat/ExteriorReadBudget.lean) gives a lower bound
  on feasible signed flow energies with nonnegative probe weights. All
  flows vanish outside the base and one shared set of at most `k` extra
  original edges. The threshold is nonnegative, every optional edge has
  an upper conductance bound, and the excess sum covers the complete
  optional set. Adding the fixed trial terms gives the corresponding
  floor for squared residuals. The shift uses full exact trial gradient
  energy and signed work. Zero-extended trials and complete base incident
  records cover every nonzero trial drop, including crossings. In the
  detour example a source witness yields center and budget `1/3` through
  the signed current certificate. One read leaves `[0, 1/3]` unresolved
  under the fixed trial and scalar heat formula. The discrete and fractional
  graph optima at that cap are `1` and `6/7`. Separate controls show a stronger
  joint floor and a false floor when an optional score is omitted.
- [ExteriorPortPlateau](../Mhd/LocalHeat/ExteriorPortPlateau.lean) bounds the sum of
  modeled component conductances by `q / 3` at cap `q + 1` from the signed
  leg and cut sums, a unit resistance envelope, and the admitted port
  counts. Useful singleton IDs belong to a matching of size at most `q`.
  The circuit floor `3 / (q + 3)` requires the parallel decomposition
  with a unit direct edge and an upper bound for every actual component
  conductance, including components assigned zero in the model. The
  heat controls use strict cutoffs and permit containment at equality.
  Native replay must establish these premises and relate the circuit
  resistance to the minimum zero-trial Gram entry over feasible unit flows.
- [InductiveRestart](../Mhd/Restart/InductiveRestart.lean) treats unforced relaxation
  at scale `ε > 0` with fixed finite positive definite inductance `L` and
  resistance `R`. With `L A = R`, each symmetric regional resistance `Q`
  has a unique symmetric matrix `S` solving `Aᵀ S + S A = Q`. The scalar
  stock `ε xᵀ S x` equals the eventual regional heat from restart current
  `x`. When the regional resistances sum to `R`, their stocks sum to
  magnetic energy. A backward Euler step from `x` to `y` decreases the
  stock by `h yᵀ Q y + ε (x-y)ᵀ S (x-y)`. Both terms are nonnegative
  for positive semidefinite `Q` and `h ≥ 0`. For symmetric regional
  resistances, total magnetic energy determines the regional scalar stocks
  for every restart current exactly when each `Q` is proportional to
  `R`. The three-current control agrees on six scalar readings and has
  different regional stocks and losses.
- [ModalHeatGramian](../Mhd/NativeCt/ModalHeatGramian.lean) bounds the error in a
  two-amplitude loss form from the residual of its finite-time Lyapunov
  equation. The bound assumes the exact channel equation. A residual
  computed with an approximate load also needs a load error bound.
  The controls distinguish total loss from its Joule and viscous split
  and compare uniform with directional damping bounds.
- [ModalHeatDirectional](../Mhd/NativeCt/ModalHeatDirectional.lean) uses the signed
  Lyapunov adjoint correction against a symmetric channel observation. With
  positive damping and a certified residual box for the true window load,
  it encloses the correction using a certified radius for the inexact
  adjoint remainder. The exact rational tolerance decision classifies the
  closed interval as pass, fail, or unresolved. Applying it to the physical
  error requires outward endpoints and the declared load and candidate.
- [CompatibleInductionBand](../Mhd/NativeCt/CompatibleInductionBand.lean) bounds
  exchange, reduced damping, and the discriminant for the uniform
  orthogonal-grid Fourier block. The pressure projection requires a
  nonzero bilinear denominator. Exchange uses one signed coefficient in
  both terms. Viscous and magnetic diffusion share
  the ratio of discrete to continuum squared wavenumber. The result uses
  the centered curl, half-cell averages, and centered second differences
  in physical-location phases. The discriminant estimate uses the
  trace and determinant of the continuum and discrete generators.
  The oblique controls have exact exchange-work cancellation
  with a false null or false excitation.
- The Lean spatial model realizes this block on Cartesian Fourier bins
  with positive axis lengths, constant material, and velocity and
  magnetic amplitudes transverse to the discrete divergence normal.
  At each nonzero discrete wavenumber it recovers the cell pressure from
  the velocity-divergence equation. The two free transverse coordinates
  each carry the same signed two-by-two generator in velocity units.
  The harmonic branch has zero tangent and free constant pressure.
  Half-cell phases and the mean-zero pressure follow from the periodic
  wraps. The Rust replay takes supplied cell pressure, measures its work,
  and returns the unprojected Lorentz numerator. [Modal correspondence](../Mhd/NativeCt/NativeCtModal.lean)
- The integer and complex extensions use the same stencils, with a
  componentwise scalar map that commutes with the replay operators. The
  correspondence is for the spatial operator. [Scalar map](../Mhd/NativeCt/NativeCtScalarMap.lean)
- The cutoff controls distinguish the real self-conjugate axial bin from
  mixed Nyquist modes. At the axial cutoff the exchange vanishes, with
  retained viscous and resistive diffusion. The Rust fixtures also check the
  signed odd/even highest non-Nyquist bins and the two oblique nulls.
  [Cutoff proofs](../Mhd/NativeCt/NativeCtCutoffControls.lean)
  [Native controls](../../src/signed_current_replay/native_ct/modal_controls.rs)
- [NativeBattery](../Mhd/NativeCt/NativeBattery.lean) models the electron-pressure
  integral on straight segments in the declared thermodynamic coordinates.
  Uniform entropy gives a vertex gradient and zero native curl. The
  positively oriented rectangular control gives `-18` quarter units.
  Subdivision preserves the edge integral, and the bend formula measures the
  change for a different path. The signed work identity uses the same edge
  field and the native adjoint current.
- [NativeHallGuide](../Mhd/Hall/NativeHallGuide.lean) derives the current and
  scatter adjoints for the staggered periodic physical-density stencils.
  The wedge composed with curl is symmetric on edge potentials.
  The midpoint energy result uses checked endpoint
  primitives with a fixed guide, equality of the stored EMF with the
  native Hall assembly evaluated at the endpoint midpoint, and exact
  Faraday using that same EMF. Anchored helicity conservation also assumes
  the guide history advances by minus the step length times the stored
  EMF's guide contraction. Constant coefficients and discrete closure
  give zero sums in all EMF components. The residual identity takes a
  primitive of the Faraday residual. An imposed constant EMF can pass a
  curl-only check and change guide and total wedge work.
- [HallTerminalFixedGrid](../Mhd/Hall/HallTerminalFixedGrid.lean) evaluates the
  native Hall stencil on a periodic box with fine spacing one and
  coarse spacing two. Both signs solve the fine ODE at every time, restrict
  to the same stationary coarse trajectory, and have zero projected
  defect. Their common energy is 56. The true fine edge current squared
  is at most 512 and the coarse value is 16. Both start with zero native
  fluctuation helicity. The fine exchanges at time one are opposite, with
  positive magnitude between 5.6295185 and 5.6295186 by the alternating
  series of sine. The common observation therefore needs at least that
  positive magnitude in absolute prediction radius. This witness uses a
  single fixed pair of grids.
- [HallTerminalEnergy](../Mhd/Hall/HallTerminalEnergy.lean) proves the exact
  native cancellation in the relative Hall work. The compared paths use
  the same native coefficient and start from the same data. Their squared
  error is absolutely continuous, and the difference follows the forced
  native difference equation almost everywhere. The terminal squared
  error is at most `2 exp(2 M) I`. Here `M` bounds the full-window integral
  of a nonnegative rate whose product with the squared error bounds the
  comparator's quadratic growth at each time. The input `I` bounds the
  full-window integral of a pointwise upper envelope on the absolute
  pairing of the error and forcing. Both envelopes are interval integrable.
  A curl-dual defect bound and true-current witnesses can supply the
  absolute forcing-work envelope.
- [HallMidpointBranchWitness](../Mhd/Hall/HallMidpointBranchWitness.lean) gives
  two exact implicit midpoint updates at step length two on a unit-spaced
  periodic `3 × 3 × 1` grid. They share the initial magnetic field, the
  constant guide, the sampled coefficient and the conserved energy. Their
  native fluctuation helicity increments are `-2581552/6075` and
  `17325008/6075`.
- [HallFrozenSolve](../Mhd/Hall/HallFrozenSolve.lean) keeps the current implicit
  and freezes the magnetic factor. Skew symmetry gives a nonexpansive inverse.
  [HallFrozenStencil](../Mhd/Hall/HallFrozenStencil.lean) uses
  `C = 4 Σᵢ dᵢ⁻²` over nonidentity wraps and `K ≥ max |k|`. The condition
  `|h/2| K C ‖B₀ − G‖₂ < 1` gives a unique continuous branch through zero
  for any constant guide G. A second test uses the maximum weighted gathered
  current at a trial midpoint and proves global uniqueness at that step.
  Both bound endpoint error by the full Faraday defect divided by the
  contraction margin, using unweighted density norms.
  [HallFrozenAmbiguity](../Mhd/Hall/HallFrozenAmbiguity.lean) excludes the
  two-root example above for every guide. The theorems assume the numerical
  premises. They do not verify binary64 arithmetic or Newton convergence.
- [HallCurrentStress](../Mhd/Hall/HallCurrentStress.lean) bounds loss of
  coercivity by `|h| L / 4` from first differences of the weighted gathered
  current. L stays bounded at fixed aspect ratio and bounded physical
  derivatives. [HallDirectionalBall](../Mhd/Hall/HallDirectionalBall.lean)
  projects the trial to the initial affine curl sector without changing its
  current. For coercivity α > 0, full residual norm R, peak weighted current J
  and `U² ≥ 1 + (|h/2| √C J)²`, U ≥ 0, the strict test
  `|h/2| K C U R/2 < α²` gives a unique endpoint within
  `√(R² + (U R/α)²)`. The [combined certificate](../Mhd/Hall/HallDirectionalCertificate.lean)
  permits outward bounds. [HallDirectionalAmbiguity](../Mhd/Hall/HallDirectionalAmbiguity.lean)
  excludes all trials for the two-root example.
- [HallDefectRank](../Mhd/Hall/HallDefectRank.lean) factors each changed
  coefficient through the image of a cross product, of dimension at most
  two. For a constant guide, a fixed reference material differing at s
  sites and an exact right inverse R, the right-preconditioned operator
  A differs from identity by rank at most 2s. For every b, the span of
  b through A^(2s)b contains x with Ax = b. The physical correction is
  Rx. The proof covers the pure-Hall linear problem in exact arithmetic.
  It assumes no particular FFT implementation.
- [HallTemporalExistence](../Mhd/Hall/HallTemporalExistence.lean) cuts off
  the finite-dimensional field outside an energy sublevel, solves on a
  larger interval and removes the cutoff by zero work.
  [HallTemporalTube](../Mhd/Hall/HallTemporalTube.lean) proves orbit
  uniqueness, curl displacement and a weighted error estimate. Its
  polynomial weight permits any integer degree n above the growth bound g.
  [HallTemporalCurve](../Mhd/Hall/HallTemporalCurve.lean) controls growth
  by half the duration times the maximum current stress at the three
  quadratic Bernstein controls. [HallTemporalDefect](../Mhd/Hall/HallTemporalDefect.lean)
  reduces the continuous defect to four positive-time samples via
  [quartic interpolation](../Mhd/Core/QuarticSamples.lean).
  [HallTemporalCertificate](../Mhd/Hall/HallTemporalCertificate.lean)
  adds the final Faraday mismatch separately. The
  [four-site whistler](../Mhd/Hall/HallTemporalWhistler.lean) separates
  exact midpoint satisfaction from accuracy relative to the ODE.
- [HallMidpointRate](../Mhd/Hall/HallMidpointRate.lean) relates signed rate
  differences to work on the comparator fluctuation.
  [HallMidpointBranchBounds](../Mhd/Hall/HallMidpointBranchBounds.lean) uses that
  identity to control differences of the midpoint residual. It uses the
  native volume norm, a nonnegative step length `h`, an upper bound
  `R` on the initial fluctuation norm, and a cap `M` on the rate norm for
  unit fluctuations in the curl range. When `h R M / 2 < 1`, the exact
  midpoint is unique if it exists. For a candidate in the same sector, its
  distance to an exact midpoint is bounded by the norm of its native
  midpoint residual divided by `1 - h R M / 2`. The same factor applies
  to endpoint error when the residual is the full native Faraday defect.
- [HallMidpointDirectional](../Mhd/Hall/HallMidpointDirectional.lean) proves the
  centered directional-work identity on the exact curl sector for arbitrary
  displacements, deriving global root localization `‖m - c‖ ≤ η₀ / α` and
  global conditioning `κ = α - h M η₀ / (2 α)` beyond the small-step cutoff.
  It also separates the skew-adjoint linear guide operator `L_g`, proves
  `‖(I - (h / 2) L_g) v‖ ≥ ‖v‖` for all real `h`, proves that the constant-guide
  direct work `⟨E_k(z + g), g⟩` is purely quadratic in `z`, and bounds its
  outward perturbation around a midpoint center.
- [HallMidpointContinuation](../Mhd/Hall/HallMidpointContinuation.lean) formalizes
  anchored branch continuation, seam gluing, and simple-fold obstruction
  through six explicit hypotheses tested by exact counterexamples: box overlap
  swapping roots (`H1`), zero-slack boundary contraction, `γ = 1` non-uniqueness,
  and non-square contraction without zeros alongside finite-dimensional square
  invertibility (`H2`), discontinuous centers and pointwise-only isolation
  alongside interior branch continuity, global agreement with any competing
  continuous zero-graph, and inductive slab chains (`H3`), an exact 3D
  Hall-structure Euler-top with a globally unique regular branch whose symmetric
  Jacobian becomes indefinite for `h > 4` (`H4`), a cube-root singularity and
  an exact 3D Hall-structure pitchfork passing through a singular Jacobian at
  `h = 2` into three energy-preserving continuous branches alongside the
  certified strictly concave simple-fold obstruction against any continuous
  graph and one-sided square-root conditioning (`H5`), and a wrong root with
  better Jacobian conditioning and matching positive readout sign (`H6`).
- [HallMidpointOdeBridge](../Mhd/Hall/HallMidpointOdeBridge.lean) formalizes
  discrete-to-continuous semidiscrete Hall ODE certification through five
  hypotheses tested by exact counterexamples: unsquared error-energy Grönwall
  tubes (both nonzero and zero growth) and multi-slab seam-jump induction vs a
  zero-defect comparator hiding arbitrary error behind an omitted seam jump
  (`H1`); exact quadratic secant identity, linear `O(h)` defect and `(h/12) q(Δ)`
  quadrature offset, endpoint cubic Hermite `O(h²)` cancellation and unit `L¹`
  inexact Faraday absorption vs exact refutations of both the arithmetic-midpoint
  quartic (drops back to `O(h)`) and the midpoint-slope quartic (algebraically
  inconsistent whenever `Q(Δ) ≠ 0`); exact Control B proving an
  energy-conserving exact single-step midpoint root gives `-3/845 < 0` while the
  exact continuous ODE exchange is `sin(20)/200 > 0`, alongside the sharp
  `|x|³ / 12` Cayley-vs-exponential phase chord bound (`H3`); energy-aware
  `min(L(2V+η)η, L(E+V)η)` readout tightening, the inexact midpoint helicity
  telescope `H(b) - H(a) = h q(m) + 2 M_H(m, d)` with sign-flipping counterexample,
  and the exact `T / 2` zero-growth endpoint-vs-rate crossover (`H4`); and the
  exact finite-horizon quadratic DWR identity alongside counterexamples refuting
  omitted `q(e)` at `v = 0` and omitted incoming boundary terms after slab-local
  dual resets (`H5`).
- [HallScalableCertificates](../Mhd/Hall/HallScalableCertificates.lean) formalizes
  spectral-tail tiers and scalable inverse reducers through two
  hypotheses tested by exact counterexamples: first-difference `K⁻¹` fallback
  (both `2 / √3` and sharper quadratic-block forms) and three-band far-block
  `K⁻²` bounds on native `CutoffWitness` vs a two-mode positive-floor order-zero
  counterexample breaking `K⁻²` (`H6`); and quadratic radii-polynomial contraction,
  stabilized-skew Woodbury inverse bounds, the `2 × 2`
  block-splitting contraction criterion, ambient quotient invertibility, and the
  `‖L_g‖`-free guide-resolvent perturbation bound vs staggered
  whistler blind-mode, off-diagonal block-coupling, and extensive negative-inertia
  tiling counterexamples (`H7`).
- [HallTerminalObservation](../Mhd/Hall/HallTerminalObservation.lean) bounds the
  signed exchange omitted by a resolved-path projection, given the native
  bilinear-form bound, a nonexpansive projection in the physical norm, and a
  uniform full-window fluctuation norm cap. It uses the true-current tail,
  the time-square current budget and the full-window rate balance. Resolved
  integrals with their own enclosures give a signed fine-minus-coarse
  interval. Continuous paths agreeing on any finite set of state samples
  can have opposite signed integrals.
- [HallGuideCovariance](../Mhd/Hall/HallGuideCovariance.lean) constructs the
  Riesz operator `C` of the native guide form on the curl range and proves
  its sample-shift and forward-difference identities.
  [HallGuideStress](../Mhd/Hall/HallGuideStress.lean) uses native forward
  closure to express the polarized form through stencil commutators.
  [HallGuideFormBound](../Mhd/Hall/HallGuideFormBound.lean) bounds them using
  first differences of the signed cell samples in physical spacing.
  [HallGuideCurrentBound](../Mhd/Hall/HallGuideCurrentBound.lean) identifies the
  sum of the three squared directional norms on exact curls with the
  squared true current. Applying the form bound to the original samples
  and to each directional difference gives `C₁ = L + sqrt(Σᵢ Lᵢ²) / σ`,
  where `L` uses first differences, `Lᵢ` uses row `i` of the second
  differences, and `σ` is a lower current gap on exact curls.
  [HallGuidePeriodGap](../Mhd/Hall/HallGuidePeriodGap.lean) derives a usable
  `σ` from the reciprocal of the sum of the three physical period lengths.
- [HallSpectralTail](../Mhd/Hall/HallSpectralTail.lean) gives the signed spatial
  allowance `(2 / sqrt(3)) C₁ E / K²` with an orthogonal cutoff in the field
  and current metrics and a full-window budget `E` for the squared true
  ungathered current. The cutoff gap applies to the omitted field and to
  the omitted output of `C`.
  [HallSpectralReceipt](../Mhd/Hall/HallSpectralReceipt.lean) combines the
  sample-derived cap with the squared integer radius comparison. It checks
  the enclosure from an outward cap word, the sample and gap evidence, the
  cutoff, and the window budget and balance. The Rust producer computes the
  inverse-cutoff allowance.
- [HallTerminalLinearRead](../Mhd/Hall/HallTerminalLinearRead.lean) proves an exact
  magnetic endpoint read on a native midpoint step. The supplied test's
  gathered current represents the guide modulo constant work at the sampled
  coefficient and the step satisfies the native midpoint equation.
- The [signed endpoint receipt](../../src/signed_current_replay/native_ct/helicity/terminal.rs)
  checks both named trajectories on a common physical clock and compares
  the box dimensions and integer nesting. The producer certifies that both
  datasets use a shared physical origin and orientation.
  The caller supplies an authoritative producer record, and the verifier
  matches the exact endpoint rows, bounds and cochain scale to that record.
  Each trajectory ID identifies one immutable run with its own model and
  initial data in that producer's namespace.
  It reads each grid's own native fluctuation helicity and widens the fine
  increment minus the coarse increment using separately supplied endpoint,
  time-discretization and omitted-mode radii. At each matched time the
  endpoint radius compares the cochain reading with retained numerical
  helicity and the omitted-mode radius compares retained with full numerical
  helicity. The time radius compares the full numerical increment with the
  target increment. The producer certifies these bounds and path provenance.
  At the initial physical time the target coarse face flux equals the
  oriented sum of the target fine fluxes on its child faces.
  [HallTerminalReplay](../Mhd/Replay/HallTerminalReplay.lean) proves the extracted
  arithmetic and closed tolerance decision under that coverage. Run
  `merci verify run helicity-replay --repo-root .` to replay Charon, Aeneas and Lean.
  It needs the tools listed in the [replay guide](../replay-check/README.md#standalone-verification).
- The [streaming receipt](../../src/signed_current_replay/native_ct/helicity/terminal/stream.rs)
  binds the two paths to that same physical subject and exact window. Each
  path can use its own partition and physical true-curl cutoff. For each slab
  the producer certifies that the signed word and its quadrature radius
  enclose the true retained-rate integral on that slab in the query's
  helicity units. A separately certified omitted-mode radius bounds the
  difference between the true exchange and the true retained integral over
  the whole window. The verifier matches the authoritative subject, band,
  slab endpoints and words, then requires exact contiguous coverage on both
  paths before returning the shared signed interval verdict. It keeps constant
  scratch space. A rejected slab leaves the accepted prefix available for retry.
  [HallStreamingCoverage](../Mhd/Hall/HallStreamingCoverage.lean) composes the
  certified slab integrals, using integrability of the retained rate over the
  window. [HallStreamingReplay](../Mhd/Replay/HallStreamingReplay.lean) connects
  both time partitions and the extracted running sums to the physical interval.
- The [streaming producer](../../src/signed_current_replay/native_ct/helicity/terminal/stream/producer.rs)
  derives the verifier's words from two kinds of trusted evidence. Signed rate
  bounds cover the target's retained rate throughout a slab, including the
  numerical error of the trajectory or rate approximation. The caller binds
  both kinds of evidence to one trusted trajectory namespace and each slab
  to the exact projector certified for its path. The producer
  multiplies the bounds by the exact slab duration, rounds the two endpoints
  outward and supplies their integer center and radius. For the full window,
  the evidence binds the projector and the native rate balance and supplies
  a bilinear form bound `L`, fluctuation norm cap `F` and a bound `B` on the
  integral of the squared true current norm. It certifies that the target lies
  in the fluctuation sector and the native projector preserves it. It includes
  projector contraction, the true-current tail at cutoff `K` and integrability
  of the rates and current norms. With duration `T` and helicity denominator `D`,
  the checked omitted-mode radius bounds `2 D L F sqrt(T B) / K` in words.
  The producer rounds the squared expression upward and checks the proposed
  integer radius by squaring. [HallStreamingProducer](../Mhd/Replay/HallStreamingProducer.lean)
  connects the extracted checks to the streaming verifier's coverage premises.
  [HallStreamingProducerControl](../Mhd/Hall/HallStreamingProducerControl.lean)
  certifies the rate envelopes and physical caps used by the two signed native
  producer regressions.
- [HallScalarSlab](../Mhd/Hall/HallScalarSlab.lean) certifies a signed scalar
  integral from a comparator area and a retained state-error bound over the
  slab. Both rates use the same native form and projector. Callers supply
  an ordered slab, a positive word denominator, a nonnegative form cap
  `L` on the retained sector, and pointwise bounds `V` on the comparator
  norm and `η` on the retained error. Both retained rates and the
  correction bound `L (2 V + η) η` must be integrable on the slab. Callers
  also supply a bracket for the signed comparator integral, an upper bound
  on the integrated correction, and word endpoints enclosing the enlarged
  bracket. The theorem gives `CoversSlab` in integral units. The Rust
  producer accepts whole-slab rate bounds and multiplies them by the slab
  duration.
- [HallJacobi](../Mhd/Hall/HallJacobi.lean) proves that the native unit-coefficient
  Hall update has a bracket on linear magnetic observables whose Jacobi sum
  is nonzero. On the unit `3 × 3 × 1` periodic grid, the three left-nested
  terms at the curl of one axial edge are `0`, `0` and `−1/2048`.
  The helicity replay proof target checks the rational values against the
  native density stencils.
- The obstruction uses the unit `3 × 3 × 1` periodic grid with zero guide
  field and unit Hall coefficient. Its 16 real phase coordinates span
  exactly the native curl range. A skew state-linear bracket giving the
  same magnetic-energy flow and treating native helicity as a Casimir agrees
  with the native bracket if it respects both periodic translations. A tensor
  that is continuously differentiable near zero inherits these requirements
  in its linearization.
  The nonzero Jacobi sum therefore rules out such a Poisson tensor on this
  exact face space. [Helicity coordinates](../Mhd/Hall/HallLeafModes.lean) ·
  [Linear uniqueness](../Mhd/Hall/HallPoissonNoGo.lean) ·
  [Local differentiable obstruction](../Mhd/Hall/HallPoissonSmoothNoGo.lean)
- [HallPoissonMixedShell](../Mhd/Hall/HallPoissonMixedShell.lean) rules out a
  Poisson tensor on the same leaf that is C¹ near zero, reproduces the
  native magnetic-energy flow, and makes native helicity a Casimir. The
  argument allows translation symmetry to break. The flow and Casimir
  identities fix the mixed-shell inner actions. Two cycles then cancel the
  allowed correction and leave the exact obstruction `243/256`.
- [NativeHelicityReceipt](../Mhd/Helicity/NativeHelicityReceipt.lean) relates oriented
  integral cochains to the native density model, including the wrapped
  curl, the four-edge and two-face wedge sums, and the rational Faraday
  update. [NativeHelicityAssembly](../Mhd/Helicity/NativeHelicityAssembly.lean)
  identifies the full integrated EMF numerator over `2048 V³` with the
  native cellwise Hall assembly at the endpoint midpoint. The
  [exact Rust receipts](../../src/signed_current_replay/native_ct/helicity.rs)
  check integral endpoints with a fixed guide. Midpoint verifies the
  actual stored EMF and its signed guide exchange, cancelling a common
  cell volume factor in the scalar comparison. Aligned restriction
  checks the summed fine faces and the curl of the restricted primitive,
  preserving history in the coarse-minus-fine anchored jump. The caller
  supplies the context and history origin. Both receipts use helicity
  eighths and history sixteenths on every grid.
  [HelicityLedgerReplay](../Mhd/Replay/HelicityLedgerReplay.lean) verifies the
  extracted arithmetic and combines it with checks on admitted rows and
  finite sums. The Rust entry points check geometry and dense row
  admission. Run `merci verify run helicity-replay --repo-root .` from the
  checkout root to compare the pinned extraction and build the integrated
  Lean statements.
- [HelicityRestriction](../Mhd/Helicity/HelicityRestriction.lean) characterizes
  descent of a symmetric quadratic to linear restriction fibers by its radical.
  Affine reference terms and a specified coarse formula have their own
  coefficient conditions. The short-primitive theorem assumes that the
  coarse readout agrees with the fine quadratic on prolonged fields and
  the edge pairing represents the fine form on curls. Under those identities,
  a primitive of the fine field minus its prolonged restriction gives
  the signed fine-minus-coarse contraction.
  The six-layer readout admits zero-period transverse fields and verifies
  the prefix primitive across the seam. Its shared native control has
  equal retained densities, cut fluxes and fine energy with helicities
  `−2` and `2`.
  On the six-to-three periodic strip, potential restriction commutes
  with native curl. With history held fixed, the coarse-minus-fine
  anchored change is the negative sum of all three block losses,
  including the block that wraps to the first node.
- [TerminalHelicityObservation](../Mhd/Helicity/TerminalHelicityObservation.lean)
  characterizes linear face records that determine signed fine helicity.
  Every exact curl invisible to such a record must vanish under the native
  pairing. Measuring all eight translated dyadic face partitions recovers the
  paired field on even Cartesian grids with positive spacings.
- [TerminalHelicityCutMenu](../Mhd/Helicity/TerminalHelicityCutMenu.lean) proves that
  each of those eight origins is necessary for this menu on the unit-spaced
  `4 × 4 × 4` torus. For each omitted origin, a potential supported on two
  axial edges produces zero coarse faces at the other seven origins and a
  native paired-curl component of `−1/8`. Consequently those seven records
  admit equal observations with different signed endpoint helicities.
- [TerminalHelicityFiber](../Mhd/Helicity/TerminalHelicityFiber.lean) computes the
  whole attainable interval on one six-layer checkpoint. Its nonzero coarse
  field, fine energy 4, true-current norm squared 16, discarded energy 2,
  and discarded true-current norm squared 10 permit every helicity in
  `[−4,4]`. Both extremes agree on pointwise magnetic and true-current
  component squares and the instantaneous guide rate for every sampled
  coefficient. One signed difference of two transverse face values recovers
  helicity on this coarse fiber. These results concern endpoint observations
  on fixed native grids.
- [HelicityCochainHomotopy](../Mhd/Helicity/HelicityCochainHomotopy.lean) proves the
  one-dimensional nonempty-block prefix identities, both endpoint
  conditions and a squared density-norm bound with factor `(H/2)²`. The
  axial subdivision pairing and fine-minus-coarse block identity also hold
  for every positive refinement ratio. The coarsening ledger takes the
  opposite sign. The full mesh cap needs a tensor norm proof.
- [HelicityContinuation](../Mhd/Helicity/HelicityContinuation.lean) gives two exact
  six-layer guide states with the same coarse flux, fine energy and fine
  fluctuation helicity and opposite instantaneous guide rates under a
  fixed positive variable coefficient. The control evaluates the shared
  Hall assembly on those fine fields.
- [HelicityContinuationMoments](../Mhd/Helicity/HelicityContinuationMoments.lean)
  derives the transverse generator of the six-layer native axial ODE
  at fixed coefficient profile. The integrated signed guide rate is the
  change in native fluctuation helicity. Explicit native solutions
  attain the full two-moment interval and its minimax endpoint radius.
  Two rational starts share an initial rate and separate at suitable
  phases.
- [FoldedMagneticMemory](../Mhd/Restart/FoldedMagneticMemory.lean) treats a finite
  collection of magnetic branches coupled to one velocity polarization.
  A single signed moment closes for all states exactly when its active
  branches share a decay rate. Equal resolved data and quadratic magnetic
  readouts can conceal a signed velocity response.
- [PassiveModalProjection](../Mhd/Core/PassiveModalProjection.lean) verifies
  signed projection and return for a supplied real orthonormal invariant
  basis. The hidden derivative is autonomous and its energy adds to the
  active stock. Each rate block's Gram residue bounds its factor row count.
  A factor sign change requires the matching change to restart coordinates.
- [HiddenStockReplay](../Mhd/Restart/HiddenStockReplay.lean) replays total hidden
  Ohmic heat for an equal-rate block. It adds the delivered prefix and an
  adjoining suffix once, composes through checkpoints, and gives an
  attainable suffix interval when a nonzero hidden direction exists.
  Physical replay requires a shared stream context, exact coverage, an
  authenticated prefix and stock, and the physical exponential factor.
  Directional channels need additional observation data.
- [RestartChannelObservability](../Mhd/Restart/RestartChannelObservability.lean)
  classifies exact autonomous heat histories by quadratic coefficients
  grouped by the sum of hidden rates. The sampling theorem uses one window
  per distinct sum, a common positive width, and equally spaced starts with
  nonzero spacing. With reachable shared active paths, the
  forced classification adds signed linear coefficients grouped by single
  rate. A surjective source with arbitrary continuous mechanical forcing
  provides that reachability. Distinct pair contributions in the first
  partition control give identical channel histories after grouping. The
  driven partition reveals an initially invisible sign on later windows.
  The results give equality criteria in real energy coordinates for the
  declared channels. Conditioning and minimum checkpoint size under general
  drive restrictions remain open.
- [RestartObservationBounds](../Mhd/Restart/RestartObservationBounds.lean) derives
  exact meter and target coefficients from the specified logarithmic windows.
  With meter error `3ρ/16` and `B² = 1 + ρ`, the physical and PSD upper
  endpoints are attained at `B²/8` and `9B²/64`. At zero meter noise the
  scalar midpoint meets closed tolerance `1/16`. At that same noise level,
  each feasible physical restart has a compatible state whose heat differs
  by `1/8`.
- [RestartObservationSharedEndpoints](../Mhd/Restart/RestartObservationSharedEndpoints.lean)
  characterizes common analog two-increment records by the span of the three
  cumulative truth differences. For independent closed endpoint errors of
  radius `ρ` in both worlds, the span must be at most `4ρ`. The rational
  control has two overlapping marginals and a disjoint joint record at
  `ρ = 1/12`. Equality at `ρ = 1/8` permits a common record.
- [WallCurrentPartition](../Mhd/Joule/WallCurrentPartition.lean) decomposes the
  power of rational tangential currents with positive layer conductances
  and positive total conductance. The sheet term minimizes dissipation at
  fixed integrated current, with equality at conductance-proportional
  currents. With supplied
  oriented Ohm laws and vertex charge balance, the Joule power assigned
  to series resistance parts equals electromotive power plus terminal power.
  Independent constant voltage shifts preserve terminal power exactly
  when each labeled component has zero net injection. The labels are
  constant along edges when deriving this closure from vertex balance.
- [CoupledWallReduction](../Mhd/Joule/CoupledWallReduction.lean) compares form
  solutions on the same state space with a common load. For the
  positive semidefinite difference `Δ = a_sheet − a_bulk` with
  `Δ(v,v) ≤ θ a_bulk(v,v)` and `θ ≥ 0`, the bulk error energy is at most
  `θ Δ(x_sheet,x_sheet)`. Its regional square-root power bound uses
  a bulk-energy bound for the observer and a certified same-state gap
  after a lift that preserves the sheet observer's norm at that state.
  A physical wall needs the common representation and those bounds.

With Elan, Git, and curl installed, run from the checkout root. The clean shell
drops inherited Git environment variables and disables user and system Git
configuration and attributes, hooks, and automatic CRLF conversion. The check
uses Mathlib's official cache for the needed import closure.

```sh
env -i PATH="$PATH" HOME="$HOME" ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" \
  TMPDIR="${TMPDIR:-/tmp}" sh -eu <<'SH'
  cd proofs/pressure-check
  export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ATTR_NOSYSTEM=1
  export GIT_CONFIG_COUNT=3 \
    GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null \
    GIT_CONFIG_KEY_1=core.autocrlf GIT_CONFIG_VALUE_1=false \
    GIT_CONFIG_KEY_2=core.attributesFile GIT_CONFIG_VALUE_2=/dev/null
  export LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$PWD/.lake/lake-cache"
  export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"

  elan run --install leanprover/lean4:v4.31.0 lake --no-cache exe cache get \
    Mathlib.Algebra.BigOperators.Field Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Pi \
    Mathlib.Algebra.BigOperators.Group.Finset.Piecewise \
    Mathlib.Algebra.Group.Fin.Basic Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Algebra.Order.Field.Rat \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.Chebyshev Mathlib.Algebra.Order.Floor.Ring \
    Mathlib.Algebra.Module.LinearMap.Basic Mathlib.Algebra.Order.Star.Real \
    Mathlib.Algebra.QuadraticDiscriminant \
    Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.MeanValue \
    Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Calculus.Deriv.Prod Mathlib.Analysis.Calculus.Deriv.Star \
    Mathlib.Analysis.InnerProductSpace.Adjoint Mathlib.Analysis.InnerProductSpace.Calculus \
    Mathlib.Analysis.InnerProductSpace.GramMatrix \
    Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.InnerProductSpace.Positive \
    Mathlib.Analysis.Matrix.Order Mathlib.Analysis.Normed.Group.Constructions \
    Mathlib.Analysis.Normed.Algebra.MatrixExponential \
    Mathlib.Analysis.Normed.Group.Real Mathlib.Analysis.Normed.Module.Basic \
    Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Analysis.Real.Sqrt \
    Mathlib.Analysis.Real.Pi.Bounds \
    Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.Log.Basic \
    Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Series \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc Mathlib.Data.Complex.Basic \
    Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Data.Fin.Embedding Mathlib.Data.Fin.Rev \
    Mathlib.Data.Fin.VecNotation \
    Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Sum \
    Mathlib.Data.Matrix.ColumnRowPartitioned Mathlib.Data.Matrix.Mul Mathlib.Data.Nat.Prime.Basic \
    Mathlib.Data.Rat.BigOperators Mathlib.Data.Rat.Defs Mathlib.Data.Real.Basic Mathlib.Data.ZMod.Basic \
    Mathlib.LinearAlgebra.BilinearForm.Properties Mathlib.LinearAlgebra.Eigenspace.Matrix \
    Mathlib.LinearAlgebra.CrossProduct \
    Mathlib.LinearAlgebra.FiniteDimensional.Basic \
    Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Matrix.DotProduct \
    Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.LinearAlgebra.Matrix.Trace \
    Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
    Mathlib.LinearAlgebra.Matrix.Notation Mathlib.LinearAlgebra.Matrix.PosDef \
    Mathlib.LinearAlgebra.Matrix.Rank Mathlib.LinearAlgebra.Matrix.SchurComplement \
    Mathlib.LinearAlgebra.Prod Mathlib.LinearAlgebra.QuadraticForm.Signature Mathlib.LinearAlgebra.Span.Basic \
    Mathlib.LinearAlgebra.StdBasis Mathlib.LinearAlgebra.Vandermonde Mathlib.Logic.Function.Iterate \
    Mathlib.Logic.Equiv.Fin.Rotate \
    Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun \
    Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic \
    Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
    Mathlib.Order.Interval.Set.Basic Mathlib.Order.Interval.Set.Infinite \
    Mathlib.Tactic.Abel Mathlib.Tactic.DeriveFintype Mathlib.Tactic.Eval Mathlib.Tactic.FieldSimp \
    Mathlib.Tactic.FinCases Mathlib.Tactic.FunProp \
    Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Module Mathlib.Tactic.NormNum \
    Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Instances.Matrix
  elan run leanprover/lean4:v4.31.0 lake --no-cache build
SH
```

Dependencies, downloaded artifacts, and build outputs live in this package's
ignored `.lake/` directory. Use a checkout on a volume with room for the cache.
Reuse trusts the dependency checkouts, including their repository-local Git
settings and attributes, and the build artifacts in that workspace. Use a fresh
checkout when that provenance is uncertain.
