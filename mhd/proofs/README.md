# MHD proofs

## Module layout

Name Rust modules, Lean declarations, captures and fixtures after the mathematical object or operation they verify. Research numbers belong in the archived reports and intakes. A checked result should be identifiable from the checkout alone.

Handwritten proofs under `Mhd/` are organized by domain (keeping `Mhd/Generated/` reserved for Charon/Aeneas captures declared in `proofs/capture.toml`):

- `Mhd/Core/`: core transfer, closed energy balance, passive step composition, RT1 moments/harmonics, and endpoint/residual foundations
- `Mhd/Joule/`: Joule loss, current Schur/condensation/saddle bounds, channel heat receipts, single-current evidence, and conductance updates
- `Mhd/LocalHeat/`: local heat adjoint/projection, exterior read budgets, and midpoint/dyadic graph obstructions
- `Mhd/Pressure/`: pressure Schur, trace rank, coarse image, footprint graph, harmonic defect, and trial enclosures
- `Mhd/Restart/`: inductive restart, folded magnetic memory, layered mean restart, and restart observation bounds
- `Mhd/NativeCt/`: native constrained transport, battery, Fourier/modal/phase/stencil/cutoff controls, flux transport, and two-fluid wave validity
- `Mhd/Hall/`: Hall adjoint, native Hall guide, leaf/Poisson no-go, Hall midpoint/guide/spectral/terminal/exchange/streaming proofs, and 3D Hall obstructions
- `Mhd/Helicity/`: helicity cochain homotopy, restriction, continuation, terminal helicity, and simplicial/Cartan/Hodge geometry
- `Mhd/Replay/`: Aeneas-connected replay verification harnesses and arithmetic/layout/row/scan helpers
- `Mhd/Frontiers/`: mathematical frontier theorems (gyroscopic KYP, periodic Stein, Stokes/Fortin, splines, shocks, SBP, walls, Biermann, Beltrami/radii)
- `Mhd/Kyp/`: focused Hall and rank-one audits, imported by the aggregate targets
- `Mhd/Certificates/`: exact integer certificate arithmetic and real soundness theorems
- `Mhd/Bridges/`: Aeneas/Charon soundness and certificate integration
- `Mhd/Generated/`: Charon/Aeneas generated captures (do not edit manually)

## Transfer

The captured [`transverse_slots`](../src/transfer_kernel.rs) computes the four absolute indices used by each default tangential component of [`face_rows`](../src/transfer.rs). Both the velocity gather and the force scatter consume these rows. [`transverse_slots_in_block`](Mhd/Core/Transfer.lean) proves that four valid local offsets produce their exact absolute indices in the component block when its exclusive end is at most one past the largest `usize`.

`captured_transverse_pairing` uses those same four indices to prove that gathering with four quarter weights and pairing with a load gives the same work as pairing the face values with the scattered load. The proof sums each contribution when indices repeat. `normal_pairing` gives the single unit-weight row identity. These identities use exact rational arithmetic. The grid supplies the component base and the local periodic neighbors. The extraction covers slot additions in the Rust kernel.

The Rust gather copies each normal velocity. For a default transverse component it sums the four stored velocity words exactly, divides by four, and rounds once to nearest with ties to even. The force transpose follows the incidence in reverse, accumulating the normal force and the quarter-weight transverse contributions exactly. It divides each sum by the exact product of stored density and cell volume before rounding the acceleration once. [Transfer implementation](../src/transfer.rs)

For the optional oriented quadratic rule, the captured `quadratic_taps` returns
three slots and signed numerators `(-1, 6, 3)` in eighths.
[`captured_quadratic_tensor_pairing`](Mhd/Core/Transfer.lean) composes two
directions, with exact rational pairing even for repeated slots.
`quadratic_tensor_product` checks the signed machine weight products and
`quadratic_swapped_pairing` identifies the reverse gather with the transpose
given inverse periodic shifts. Neighbor selection, integer accumulation,
rounding and mass division remain outside the extraction.

## Closed energy balance

`electrical_pairing` uses Max's orientation convention. A positive current leaves the tail and enters the head, so total electrical power equals the negative pairing of cell potentials with net inflows. Zero net inflow makes that power vanish. The same-current face law gives `electrical − mechanical = Ohmic` on each face, which yields `closed_lorentz_power`. `deposited_heat_total` proves conservation when each face deposits half its heat at each incident cell. [Energy.lean](Mhd/Core/Energy.lean)

`backward_euler_work` derives the kinetic energy change and temporal dissipation from the scaled momentum equation at each face. Testing that equation with the endpoint velocity uses the identity `u(u − u₀) = (u² − u₀² + (u − u₀)²)/2`. `closed_backward_euler` combines this identity with the electrical and deposition results. If the native force work equals the Lorentz work, the pressure and momentum-residual work vanish, and the viscous and Ohmic losses are nonnegative, the kinetic energy change plus the temporal, viscous and deposited Ohmic losses is zero. The nonnegative losses force kinetic energy to be nonincreasing.

The exact rational model uses the current and power definitions of `max::Circuit::evaluate` and the same momentum equation as Navier's `PeriodicStokes3::measure_for_energy`. Its common face mass represents density times cell volume. The model takes same-current face work, the force transfer equality and the exact solver conditions as hypotheses. The runtime constructs the force and remeasures the candidate at its own electrical endpoint. It checks the exact balance of the stored electromagnetic terms and the exact balance that includes the rounded cell heat deposits. The two transfer checks compare the corresponding rounded work and heat totals. [Periodic step](../src/periodic.rs), [energy ledger](../src/energy.rs)

## Coupled load iteration

[LoadProjection](Mhd/Core/LoadProjection.lean) proves residual minimization
over a finite family of measured steps for an affine response with exact
secants and orthonormal images. No symmetry is needed for the projection.
For `A = I + D` with symmetric `0 ≤ D ≤ L I` in the same inner product,
relaxation by `2/(L+2)` bounds the new residual by `L/(L+2)` times the old
norm. The scalar endpoint bound is minimax. The [Rust mixer](../src/periodic/acceleration.rs)
uses measured binary64 secants and heuristic damping. The theorem assumes
exact arithmetic and does not establish the stronger response conditions
for the pressure-coupled problem.

## Joule loss

[`compressed_cross_loss_of_solenoidal`](Mhd/Joule/JouleSpectrum.lean) derives the common loss for both polarizations under the constant-material MAC Fourier model. The exact oblique examples give baseline and continuum rates of `(0, 1/5)` and `(1/16, 0)` in units of conductivity over density. Both use a unit polarization in the two divergence-free planes. The same module proves the even-lattice polar reflection identity and the resulting obstructions for a linear, reflection-covariant field response.

[`witness_form_le_heat`](Mhd/Joule/JouleCertificate.lean) bounds the loss form from below using a matrix of charge-free trial currents. The complementary upper bound uses a current representing a trial potential. Both certificate gaps are exact resistance-weighted error squares. The zero-loss characterization depends only on the divergence and motional source. The one-edge counterexample shows how an infeasible trial overstates the lower bound.

[`component_unisolvent`](Mhd/Core/RT1Moments.lean) constructs the unique reference-cell RT1 component from its two sets of four face moments and one set of four interior moments. [`preserves_linear_source`](Mhd/Core/RT1Moments.lean) shows how three interior moments preserve the pairing against the corresponding component of `R₀ u × B`. Global source separation additionally needs normal trace assembly, divergence commutation and the periodic gradient characterization.

For a constant material, unit spacing, y-directed field and velocity
`u_z(x,y)`, [ResolvedShear](Mhd/Joule/ResolvedShear.lean) bounds the
charge-projected heat with the oriented quadratic transfer between one
quarter and all of the projected heat from the unfiltered discrete drive.
The lower bound is sharp. The four-by-four example proves a step amplitude
of `128/135`. The orientation sacrifices reflection symmetry. The result
does not extend by assumption to oblique fields or other polarizations.

The [Rust Nyquist regression](../tests/coupling.rs) exercises the actual transfer and endpoint solve with a closed energy ledger and zero magnetic heat, then checks the active quarter-wave control. The companion quadratic test checks the corrected amplitude and endpoint heat. A general proof that the native transfer and both projections implement the Fourier model would require a geometry and arithmetic correspondence.

## Enriched current assembly

[`solenoidalEquiv`](Mhd/Core/RT1Preconstraint.lean) identifies charge-free trimmed RT1 cell fields with balanced normal traces and three independent zero-normal curl coordinates. The polynomial divergence calculation retains the mean-flux constraint, and the inverse recovers the curl coordinates from the field. The construction works for diagonal spacings with nonzero side lengths.

[`exact_obstruction`](Mhd/Core/RT1TraceObstruction.lean) checks a rational `4 × 2 × 2` periodic example. Every conforming charge-free RT1 current with affine traces gives zero source work. A conforming charge-free lift carrying the missing product trace gives exact unnormalized work `1/9`. The proof checks the cell integration-by-parts identity and the cyclic face cancellation.

[`principal_normal_coefficient`](Mhd/Core/RT1Harmonic.lean) computes the squared sinc factor of the principal harmonic. [`interpolate_scaled_harmonic_contraction`](Mhd/Core/RT1Harmonic.lean) checks the endpoint-and-mean quadratic's norm bound on complex harmonics. The same interpolation increases the squared norm of `t^4` from `1/2304` to `21/32000`. [`sinc_eighth_rate_of_witness`](Mhd/Core/RT1Harmonic.lean) transfers the work and norm bounds to the resolved rate. Applying it on a grid requires a globally charge-free witness and preservation of its source work.

[`heat_after_elimination`](Mhd/Joule/CurrentCondensation.lean) and [`trace_force_adjoint`](Mhd/Joule/CurrentCondensation.lean) check the condensed heat and force for symmetric local resistance. The two-current example has an exact trace solve with zero trace heat and full heat of two. The eliminated source response supplies the difference and the corresponding force.

## Local Joule heat

Assembling disjoint owner interiors preserves the sum of their resistance forms. The exact global trace and source responses restrict to each owner equation. Symmetry then cancels the mixed term for that owner. On shared interiors a positive semidefinite owner form remains positive under pullback. The rational shared-interior control gives the same pure trace and pure source readings for swapped owners. At simultaneous drive the heats are `(2, 0)` and `(0, 2)`. Dropping mixed terms gives `(1, 1)`. Reversing the interior candidate preserves the total and exchanges the owner heats with residual two. [Owner assembly and pullback](Mhd/Joule/OwnerHeatCondensation.lean)

For positive two-slot weights and nonnegative quadratic coefficients, a hidden one-parameter material fiber is preserved by the next electrical observation exactly when each moving edge has zero endpoint curvatures and a common affine gain. Any certified interval for a quadratic observation pays the curvature times the squared parameter width divided by four. A shared reflection characterizes post-update collisions and independent calibrated responses can recover the signed parameter. The unequal-weight rational control has present resistance, total heat and current of four, four and one respectively. Its updated resistance ranges from 12 to 14. Even adaptive common drives with an unsigned heat contrast cannot distinguish the oriented extremes. One-sided calibrated heating supplies an exact identification criterion. [Material update and observation theorems](Mhd/Joule/HeatUpdateIdentifiability.lean)

The proofs use owner forms and exact series weights. Linking those inputs to native cells and checking rounded owner heat requires a separate extraction and arithmetic correspondence. The runtime step receipt allocates half of each face's heat to each endpoint slot.

## Heat certificates

`sharp_coordinate_midpoint` attains the exact coordinate half widths on a nonempty compatible set. The common-transcript theorem keeps one calibration per trajectory and uses each action's observed prefix. The four-owner example admits the same baseline next current and heater differential for two different materials under a 305 K ceiling. Their owner temperature radius is at least `119 / 1850` K. A separate history is safe on its posterior set while a compatible pre-heater trajectory exceeds the ceiling. [NoisyHeatObservability.lean](Mhd/Joule/NoisyHeatObservability.lean)

`Witness.gap_identity` splits the constitutive gap into orthogonal current and potential errors. The regional interval uses a contractive restriction and can incorporate total and complementary power bounds. An independently certified adjoint bounds the signed correction and leaves a nonnegative quadratic remainder. In the finite two-loop circuit, the local residual, signed means, total power and global gap agree while regional powers are zero and two. These results take field conformity, integration bounds and physical-data correspondence as premises. [RegionalJouleBounds.lean](Mhd/Joule/RegionalJouleBounds.lean)

`constantOnShell_iff` characterizes regional heat on one exact total-energy shell by a zero center cross term and a scalar compression of the regional form. Uniform identification over all transcripts of fixed signed readouts requires a common generalized eigenspace on their kernel. `scalar_probe_budget_iff` counts the stacked shifted forms' rank for unrestricted real linear probes. The exact three-region range excludes an equal allocation admitted by all valid linear bounds. Sensor constraints, observation error and physical reconstruction require their own models. [RegionalHeatInformation.lean](Mhd/Joule/RegionalHeatInformation.lean)

`decoder_error` bounds a readout-based heat estimate using a relative form comparison, the total-energy measurement error and the error in the readout quadratic. `quadratic_readout_error` propagates a norm radius through that quadratic. An exact scalar factor attains this readout bound with a quarter-unit observation error. [Regional heat decoder](Mhd/Joule/RegionalHeatInformation.lean)

## Current Schur step

[`mixed_iff_saddle`](Mhd/Joule/CurrentSchur.lean) recovers the solenoidal velocity and physical pressure from a solution of the current and potential saddle equations. It assumes a fixed linear Stokes response with its projected action laws. The current block adds the Stokes response term to the positive resistance. The charge constraint retains harmonic currents, and uniqueness of the potential itself uses a gauge hypothesis. The one-cell wrong-sign system rejects the physical current and gives negative quadratic work. A single zero-start CG iteration on a positive diagonal matrix fails additivity and bilinear symmetry.

[`fiveField_physical_iff`](Mhd/Joule/LayerSchurResponses.lean) checks local resistance elimination. The same five-field matrix yields the physical step at zero continuity load and the potential Schur response at zero momentum load. The mixed-current solve yields the inverse current action from the signed load. The scalar Woodbury control loses positivity exactly when the relative fluid overestimate times magnetic coupling reaches one. These exact results check the original response equations.

[`current_comparison`](Mhd/Joule/CurrentBlockBounds.lean) turns facewise conductance ratios into bounds on the current block with its magnetic response fixed. The potential Schur bounds reverse the comparison. [`applied_comparison`](Mhd/Joule/CurrentBlockBounds.lean) transfers both inverse bounds through their factors to the scaled current block and the constraint Gram matrix. [`spectrum_enclosure`](Mhd/Joule/CurrentSaddleSpectrum.lean) bounds both spectral intervals and excludes zero. The matching-block control has the golden roots on each potential coordinate and eigenvalue one on the current kernel. A binary profile swap can lose the full contrast factor. An active constraint can make an exact graph inverse lose the gap even when the reduced magnetic loss vanishes.

[`twoLevel_rank_obstruction`](Mhd/Joule/CurrentPatchEnergy.lean) analyzes a rank-one magnetic response with exact singleton patch solves. Opposite currents keep unit resistance energy per coordinate while their separate patch energies grow with coupling. Aligned currents violate a dimension-uniform synthesis bound at fixed strength of the unnormalized rank-one term. An additive correction with fewer coarse coordinates than the dimension of the zero-sum current space leaves an eigenvalue of `1 / (1 + γ)`. This model isolates the decomposition obligation for a hierarchy. Applying it to periodic or enriched currents requires a separate embedding. The real and rational results leave FFT, band factors and floating inverse bounds to the numerical boundary.

## Pressure and inverse certificates

[`solves_augmented_iff`](Mhd/Pressure/PressureSchur.lean) preserves both solution coordinates under primal augmentation when the load includes the penalty at the prescribed divergence. [`augmentation_inverse_of_posDef`](Mhd/Pressure/PressureSchur.lean) checks the additive pressure inverse formula. [`pressure_energy_le`](Mhd/Pressure/PressureSchur.lean) identifies the minimum-energy compatible lift. The rational three-cell control gives an ordinary gradient lift whose energy grows with the squared field while a coupled lift for the same divergence has zero combined voltage and energy `23 / 8`.

[`Witness.negative_inertia`](Mhd/Pressure/PressureTraceRank.lean) bounds the number of low local modes using a basis of zero interior voltage, a lower cut-energy bound and an upper fluid-energy bound. [`slab_trace_rank`](Mhd/Pressure/PressureTraceRank.lean) gives a growing trace space on a homogeneous periodic slab with odd transverse width. [`slab_repair_budget`](Mhd/Pressure/PressureTraceRank.lean) shows the cost of restoring the weighted divergence after replacing those lifts by globally cancelling ones. A finite-field cutoff requires the energy bounds in addition to rank. Extensions from different patches can be linearly dependent.

[`signed_current_residual_bound`](Mhd/Core/AppliedInverseCertificate.lean) bounds error in the extracted current against a represented mixed inverse by the sum of the squared velocity and current residual norms in the inverse diagonal block energies. Both reconstructed diagonal blocks must be positive definite. The binary64 Cholesky control has an exact positive definite represented inverse and a rounded application with squared relative error at least `4 / 5`. This calls for separate setup and application checks, with transfer and recurrence error bounds at their respective interfaces.

## Endpoint error

[`feasible_witness_identity`](Mhd/Core/EndpointError.lean) pairs the exact mixed residual with the velocity and current errors. On a feasible candidate, the motional terms cancel and the majorant equals the squared product energy error plus a squared witness mismatch. The simplest witness sums squared force residuals weighted by inverse backward-Euler mass rate and squared voltage residuals weighted by conductance. A supplied viscous witness can improve the estimate. [`corrected_residuals`](Mhd/Core/EndpointError.lean) checks the two constraint corrections. The reconstructed bounds transfer the estimate back to the stored fields, and `joule_heat_error_bound` bounds ideal discrete step heat.

The same module gives exact families where zero signed defect hides arbitrary mean-flow error, charge tends to zero with large resistance-weighted error, and a circulating current passes continuity but violates the voltage equation. It also shows that a strong field can make the simplest upper bound loose even with exact constraints and voltage replay. An executable certificate needs an independent enclosure of the actual force and voltage residuals, a check of the correction witnesses, and a separate rounding bound for stored or deposited heat.

[`gap_eq_schur_errors`](Mhd/Core/EndpointSchur.lean) identifies the complementary gap with the sum of both Schur error energies in feasible coordinates. The certificate checks two uncoupled response equations. The same module proves existence and uniqueness of the exact endpoint in those coordinates and shows an exact electrical response at the trial velocity can overestimate the optimal gap by an arbitrarily large factor. A forged inverse response can report zero gap, and a wrong force scatter can pass trial work while hiding velocity error.

[`product_error_eq_inverse_schur_residuals`](Mhd/Core/EndpointSchur.lean) recovers the squared product field error by evaluating the momentum and voltage residuals in their inverse Schur norms. [`product_error_eq_schur_witness`](Mhd/Core/EndpointSchur.lean) checks those responses with four original block actions and identifies their work with the exact error. A practical strong-coupling checker needs certified bounds for approximate Schur responses.

[`stored_current_bound`](Mhd/Joule/ElectricalReplay.lean) checks a squared same-resistance bound with separate contributions for stored-current discrepancy, electrical replay gap and reference voltage error. Its factor of three follows from the squared triangle bound. [`transport_resistance`](Mhd/Joule/ElectricalReplay.lean) gives the exact change to the voltage side when the resistance differs. Two scalar circuits show that either a voltage or resistance mismatch can leave nonzero reference error with zero replay gap.

## Boundary and limiting arguments

[`weighted_column_sum_bound`](Mhd/Frontiers/FortinTransportBudget.lean) assembles local mean-jump estimates with one gradient energy per source cell. Unit row sums can charge that energy arbitrarily many times. The adaptive Fortin application needs a mesh-wide column bound.

[`exactly_two_roots_of_strictConvexOn`](Mhd/Frontiers/CompositeShockMatching.lean) gives a scalar root count for the reduced temperature matching row. A smooth perturbation with value error at most `4 ℓ²` can leave four roots near a quadratic fold. The physical application needs resolved far-field branches and derivative bounds on the projected mismatch.

[`essentiallySelfAdjoint_iff_graphApproximation`](Mhd/Hall/HallDomainEvidence.lean) identifies the graph approximation required for a densely defined symmetric operator. Smooth scalar profiles supported arbitrarily close to the characteristic latitude defeat uniform division by `B·n`. The concrete Hall operators still require identification of their adjoint and attainable traces.

## Rank-one gyroscopic KYP certificates

[The sharp global price](Mhd/Bridges/RankOneKypSharpPrice.lean) is the exact cost J★ of the isolated collision root, with `229.26890750208923 < J★ < 229.26890750208924`. The [attainment proof](Mhd/Bridges/RankOneKypOptimality.lean) gives the entire terminal cost range `[J★, ∞)` and strict range `(J★, ∞)`. At equality, folding the two rotation signs recovers the collision and fixes every storage entry. For symmetric storage, `W > 0`, `ρ > 1` and `1 < t ≤ 4/3`, the two PSD pencils alone imply `32 W² ρ (7 − 5ρ) > J★`. Here t is the pencil parameter. In the moment chart below t denotes V/Z.

For strict arcs with ρ = 1 + s², pencil parameter 4/3 − s and margin ms + s² (m ≥ 0), [prescribing the six omitted storage entries](Mhd/Kyp/RankOne/Storage/Section.lean) of a direction adds twice a weighted nuclear norm to the unrestricted slope. The [polar hyperplane](Mhd/Kyp/RankOne/Storage/Hyperplane.lean) has dimension five. A subspace retains the entire sparse premium exactly when it lies in that hyperplane.

[Interpolation](Mhd/Kyp/RankOne/Storage/Interpolation.lean) realizes every fraction of the premium, including zero, with a single added direction. The same fraction persists on every intermediate subspace up to a suitable five-dimensional enrichment. This describes the infimum of leading costs for fixed directions. It leaves open the behavior of directions that change with s.

On success, `grid_cost` puts the returned rational objective strictly above J★. The corresponding `wide_cost` uses the exact objective reconstructed from the accepted input. Both theorems use the existing extracted checkers and the [closed outer exclusion](Mhd/Bridges/RankOneKypMomentResults.lean).

The [Rust API](../src/certs/kyp_stein/rank_one.rs) lives under `mhd::certs::kyp_stein::rank_one`. Its modules correspond to the `RankOneKyp` proofs and `rank-one-*` captures. For example, `moment_cover` uses separate `rank-one-moment-cover` and `rank-one-moment-layout` captures for closed boxes and packed indices.

[`seven_sixths_lt_of_posSemidef`](Mhd/Frontiers/RankOneKypTraceGap.lean) improves the normalized rank-one storage pencil's admissible interval `1 < t < 4/3` to `7/6 < t < 4/3` using symmetry and feasibility at one frequency. With the strict storage bound `U ≻ I/2`, [`tau_lt_of_posSemidef`](Mhd/Frontiers/RankOneKypTraceGap.lean) further excludes `t ≤ (67 + 5√145)/108`. Its polynomial form gives a rational pruning test.

The [grid witness checker](../src/certs/kyp_stein/rank_one/grid_witness.rs) derives `V = Wρ` and reconstructs both normalized pencils, with the residual terms expressed as signed rational summands. The extracted checker uses exact integer floors on a `2^-28` grid. Diagonal shifts bound the storage slacks and shifted pencils from below in PSD order, and strict Sylvester minors give the required positive margins. The [Lean bridge](Mhd/Bridges/RankOneKypWitnessAeneasBridge.lean) connects a successful replay to the original strict parameter domain, both storage slacks, both pencil inequalities with the supplied margin, and the exact frequency and objective outputs.

The [wide limb kernel](../src/certs/kyp_stein/rank_one/wide_witness/limbs.rs) checks signed arithmetic with 3072 magnitude bits. The [extracted limb proofs](Mhd/Bridges/RankOneKypWideLimbs.lean) connect conversion, sign tests, and successful addition, subtraction, and multiplication to their exact integer values.

The [wide witness checker](../src/certs/kyp_stein/rank_one/wide_witness.rs) accepts the same rational input type as the grid checker. It derives `V = Wρ`, clears the storage and endpoint matrices with positive integer multipliers, and tests the strict Sylvester minors exactly. The [wide witness bridge](Mhd/Bridges/RankOneKypWideWitnessBridge.lean) proves that acceptance implies the original strict parameter domain, strict storage bounds, and positive definiteness at both frequencies after subtracting the claimed positive margin. The wide witness fixture certifies margin `1 / 4000000000000`. Highly unreduced inputs can exhaust the checked capacity even when each original coefficient fits the input limit.

The [collision Gram checker](../src/certs/kyp_stein/rank_one/collision_gram.rs) takes a full signed `7 × 7` factor with denominator `10^6`. It reconstructs the half-Hessian `M` and residual Jacobian `K` at the fixed rational centers. Exact signed-limb arithmetic checks all entries of `M + 20 KᵀK − GᵀG − (17/4)I` against the inclusive absolute tolerance `1/1000`. The [growth bridge](Mhd/Bridges/RankOneKypGramGrowthBridge.lean) carries acceptance through to the exact collision. For terminal or strict feasible points within physical distance `1/10000`, it bounds the cost increase below by three times the terminal trace, six times the inward ratio displacement, and the squared full distance divided by `160`.

[`cost_gt_147_of_pencils`](Mhd/Frontiers/RankOneKypLowerCertificates.lean) derives the pointwise lower bound directly from both normalized pencils. The same module gives a sub-200 point with strict storage, a positive rotation gap, and positive determinants of both `(2,3)` blocks. Both `(1,4)` blocks fail. This point refutes exclusion at 200 by the one-block relaxation.

[`terminalLift_feasible_iff_physical`](Mhd/Frontiers/RankOneKypTerminalStorage.lean) identifies the affine endpoint and storage LMIs with the physical terminal constraints at fixed rotations and frequency ratio. Joint feasibility forces a positive squared frequency. The [perspective Jensen gap](Mhd/Frontiers/RankOneKypPerspective.lean) is an explicit PSD Gram term for positive denominators. Interpolation preserves weighted pencil margins and yields at least the anchor's mixing weight times its physical storage margins. [`exists_collision_scaling_obstruction`](Mhd/Frontiers/RankOneKypRecoveryObstructions.lean) exhibits a zero pencil with strict storage whose surviving kernel direction defeats simple scaling.

[Finite terminal recovery](Mhd/Frontiers/RankOneKypFiniteRecovery.lean) keeps both rotations fixed. At distinct frequencies the endpoint sum has gap `μ = (45/296)(ρ - 1)²`. Mixing the frequencies and restoring strict storage and `t` retains pencil margin `με/4` for `0 < ε ≤ 5μ/384`. At collision, an explicit strict anchor and perspective interpolation retain margin `ηε/4` for `0 < ε ≤ 5η/428`. The arcs place each finite terminal point, and its objective value, in the closure of the corresponding strict set.

[Finite search](Mhd/Frontiers/RankOneKypFiniteSearch.lean) proves that original strict and full terminal points of cost at most `231` lie in a finite box. The frequency estimate gives `2/3 ≤ W < 11000`. The [joint block test](Mhd/Frontiers/RankOneKypRotationTail.lean) now bounds both rotation magnitudes by `25/8` independently of frequency. Saturation at 231 puts the ratio strictly below `7/5 − 33/(32·11000²)`. The [outer projection](Mhd/Frontiers/RankOneKypOuterProjection.lean) proves the necessary guards from the full pencils, including both endpoint determinants and `KᵀK ≼ (9/16)I`. [Exact counterexamples](Mhd/Frontiers/RankOneKypTailObstructions.lean) exercise determinant products, loss of divided slack at zero scale, and infeasible rotation vertices surrounding a feasible slice.

[`boxTensor_independent_derivative_average_le`](Mhd/Frontiers/ConductingBoxAveraging.lean) controls the exact signed 36-entry row under finite derivative averaging at fixed value and primitive data. The continuum smoothing application also needs endpoint and normalization estimates. [`secondDerivativeBudget_threshold`](Mhd/Frontiers/ConductingBoxRegularityBudget.lean) proves the sharp budget floor of `12` for a Lipschitz derivative representative with zero mask endpoints and unit mass. Equality determines the normalized parabola. [`secondDerivativeBudget_gap_at_twelve`](Mhd/Frontiers/ConductingBoxRegularityBudget.lean) transfers its boundary probe to the essential supremum and proves a gap of at least `136003/128000` relative to the reference upper bound `10499/1000`.

## Hall material interfaces

Run `merci verify run hall-interface --repo-root .` for the [audit](Mhd/Hall/InterfaceAudit.lean),
the two captures and the Rust slab tests.

[Locality](Mhd/Hall/InterfaceLocality.lean) bounds the coefficient reach by
one periodic cube and the input reach by two. [The native reduction](Mhd/Hall/InterfaceCut.lean)
keeps three coordinates per site where the radius-two cube sees another
label, at most 375 coordinates per distinct lower anchor of an unlike forward
face. Equal labels must have equal values. Coalescing identical materials
removes fictitious interfaces. For any real coefficients and exact homogeneous
inverses, masking both the input and output gives a unique trace solve.
[Reconstruction](Mhd/Hall/InterfaceReduction.lean) transfers the trace residual
to the physical residual with a minus sign and no norm growth.

[The signed slab](Mhd/Hall/InterfaceObstruction.lean) loses a nonzero load
under output-only masking on the 4 × 4 × 4 torus. At the nearby exactly
representable material value −6637314887056172 / 2⁵⁰, a load is attenuated
by a factor exceeding 2 × 10¹⁵ in exact arithmetic. The physical inverse
remains contractive.

[The captured layout](../src/certs/hall/slab.rs) folds normal layers from
both ends of the cycle and interleaves each triple. [The bridge](Mhd/Bridges/HallSlab.lean)
checks all machine inputs and derives scalar half-bandwidth 14 before
elimination from the native stencil. This bounds normal coupling even for
varying coefficients. Independent tangential modes require layers. There
is no verified FFT, QR implementation or iteration bound here.

[The residual check](Mhd/Bridges/HallInterfaceResidual.lean) reuses the
`hall-square` accumulator on three streams. If R bounds the measured residual
in density units and δ bounds its evaluation error, R + δ ≤ ε ‖f‖ bounds
both the true residual and absolute solution error by ε ‖f‖. Coverage,
outward rescaling and the evaluation allowance remain explicit premises.
The result concerns one linear guide solve. The nonlinear step retains its
own acceptance checks.

## Directional midpoint certificate

`merci verify run hall-directional --repo-root .` checks the Rust Hall tests,
the `hall-square` capture, the endpoint bridge and the ambiguous-step exclusion.
[HallSquare](Mhd/Bridges/HallSquare.lean) proves the exact charge and rejection
conditions of [add_square](../src/hall_ct/certify/square.rs). For an axis peak
exponent p, a sample bounded by m × 2^(p − lag − 52) is charged
ceil(m² / 2^(42 + 2 lag)) units of 2^(2p − 62) squared webers.
A u128 total suffices for a u64 count of 53-bit significands.

[ResidualRuns.endpoint](Mhd/Bridges/HallDirectional.lean) combines three
accepted streams with the actual face areas and
[directional premises](Mhd/Hall/HallDirectionalCertificate.lean). It proves
global uniqueness and an unweighted density error bound for the discrete
unforced pure-Hall step. Inputs still include site correspondence, sample
coverage, the current and difference bounds, and outward scalar estimates.
The floating-point stencil, dyadic encoding, traversal and rescaling remain
trusted. Neither a nonlinear solver trace nor an FFT is a proof premise.

## Correction enclosures and split residuals

Run `merci verify run hall-correction --repo-root .` for the [audit](Mhd/Hall/CorrectionAudit.lean)
and the `hall-correction` and `hall-square` captures.

[The scalar check](../src/certs/hall/correction.rs) takes seven u32 words.
Decode the last six over the positive first word. For radius r > 0, require
ε < 1, η + ε r + q r² ≤ r and ℓ r < α. Here η bounds the preconditioned
midpoint residual and ε bounds the inverse defect. Round these and the
time-scaled diagonal quadratic and margin-loss coefficients q and ℓ upward.
Round the trial margin α downward. All estimates must concern the same trial,
curl sector, norm and preconditioner. The trial minus the initial field must
be a curl. A rejection is inconclusive.

[The bridge](Mhd/Bridges/HallCorrection.lean) proves global uniqueness and
a cell-volume weighted endpoint error bound. [Continuation](Mhd/Hall/HallCorrectionContinuation.lean)
scales the constant term from zero to one. Positive directional margin
keeps the derivative invertible throughout the ball. Compactness covers
equality at the final radius. Zero work then excludes competitors anywhere.
The check requires no contraction estimate for the nonlinear iteration.
[Analytic bounds](Mhd/Hall/HallCorrectionEnclosure.lean), including weighted
current differences and the norm embedding, remain caller obligations.
A linear guide solve alone supplies no such certificate.

[The split bridge](Mhd/Bridges/HallSplitResidual.lean) takes three vector
measurements in midpoint units. Remove the current-free normal displacement p
and measure the projected defect f − p + (h/2) B(c,p) after subtracting an
orthogonal curl z with zero gathered current. Only this remaining defect
enters the strict uniqueness test. The squared endpoint error in counting
units includes four times the squared norms of p and z. [The projection](Mhd/Hall/HallRadical.lean)
exists for every trial. Computing the witnesses and enclosing the vector
sum, including cancellation and rounding, remain external.

[The rational planar family](Mhd/Hall/HallPlanarPair.lean) has two roots at
unit material for every axial guide on every periodic cube of side n ≥ 13.
With d = 1/n and half-step t > 0 the guide trial has margin one and physical
residual below 363 d³/t. No fixed positive tolerance suffices. In the opposite
direction a transverse checkerboard can yield arbitrarily large raw residual
and zero reduced residual. Neither result changes runtime step acceptance.

### When the guide solve gives a nonlinear root

[Transverse layers](Mhd/Hall/HallLayers.lean) permit arbitrary signed
material jumps along the first axis. Require the material and the initial
fluctuation to be invariant under the other two wraps, with zero normal
fluctuation. The constant guide may point anywhere. The unique guide solve
preserves these symmetries. Its nonlinear self-interaction has longitudinal
electric field and zero curl, so even the two-sided trace reconstruction
gives a full nonlinear midpoint root.

[The endpoint check](Mhd/Bridges/HallLayered.lean) uses the absolute linear
error budget R + δ from three residual streams. Bound weighted current
differences on the transverse layered fields in this ball and require the
resulting full-space margin to stay positive. This gives global uniqueness
and counting-norm endpoint error at most 2(R + δ), even for a numerical
proposal that breaks symmetry. A [4 × 4 × 1 example](Mhd/Hall/HallLayerCounterexample.lean)
has a tangential material jump from 1 to 2. Its exact guide solution misses
one nonlinear residual component by 1/16. Keeping a unit normal component
in the fluctuation instead of the guide gives a residual component of −1/2
even with both symmetries and unit material.

### Computing a certificate from one periodic line

`merci verify run hall-layer --repo-root .` checks the [Rust producer](../src/certs/hall/layer.rs),
its capture and the [Lean audit](Mhd/Hall/Layer/Audit.lean). The certificate
covers pure Hall evolution with zero resistivity and zero external EMF
curl. The trial also has transverse layer symmetry. Encode density and
material in positive units F and K, the normal guide in units F, and the full step h by
`p/q = h K F / (8 dx²)`. The aspect bound must cover dx/dy and dx/dz.
Each row represents an entire plane. The caller must establish this
representation and the exact units before applying the result to a grid.

One pass measures the squared guide residual and the largest forward
jumps of each centered, material-weighted difference. The [integer check](Mhd/Bridges/HallLayer/Producer.lean)
rounds the line residual norm up to a multiple of F/q. Transferring
the jump estimates to the [actual root](Mhd/Bridges/HallLayer/Decode.lean)
costs twice the maximum absolute material times that radius on periods
of at least four. Three cells require a larger allowance because two
samples coincide. On shorter periods the centered difference vanishes.
[Counterexamples](Mhd/Hall/Layer/Obstruction.lean) show why checking only
the trial or using the four-cell factor on three cells fails.

The margin is tested on all periodic curls because every difference
between two roots is a curl. With positive margin the [endpoint theorem](Mhd/Bridges/HallLayer/Endpoint.lean)
gives uniqueness among all three-dimensional fields and counting-norm
error at most `2 F sqrt(ny nz) radius / q`. Rejection reports invalid
input, insufficient integer range or insufficient margin. It leaves
uniqueness open. The solver's step acceptance is unchanged.

### Binding a prepared step to the line

[`PreparedHallStep::certify_layered`](../src/hall_ct/solver.rs) checks a
borrowed [witness](../src/hall_ct/certify/layer.rs) before commit. It
requires zero resistivity and absent or identically zero external EMF.
A nonzero curl-free control is conservatively refused. Use powers of two
for F and K. Put the entire normal field in the guide and include the
tangential guide in the transverse line values. The line must have nx rows.

The [grid check](Mhd/Bridges/HallLayer/Geometry.lean) compares the actual
duration and spacing words with the proposed ratio and aspect bound. For
each x-fastest site the checker verifies material and installed face
fluxes against the row at `site % nx`. Products use signed integer
significands and binary exponents. A rounded area or timestep can change
the problem even if recomputing it in binary64 appears to give equality.

The [prepared endpoint](Mhd/Bridges/HallLayer/Physical.lean) may depart
from the represented endpoint by at most `F allowance` in each density
component. With q the step denominator, the counting-norm error is at most

```
2 sqrt(ny nz) F radius / q + sqrt(3 nx ny nz) F allowance
```

This allowance never relaxes an input check. Set it to zero to require
exact agreement. A positive allowance can cover nonlayered roundoff in
the candidate. The [whistler test](../src/hall_ct/tests/layer.rs) exercises
both terms. Refusal leaves the installed state intact. Work is billed
before the line and grid scans, with no allocation during certification.

The Lean theorem assumes the checks ran on every actual buffer word.
Buffer selection, traversal, unforced provenance and the outward binary64
readout remain trusted. The `hall-layer` suite replays the binary64 decoder,
the physical checks and the line producer and audits their composition.

### Comparing positive layered media

[Resistance comparison](../src/certs/hall/resistance.rs) is independent of
midpoint certification. Supply one pair of positive integer resistances per
material site in a common unit S. For grid spacing d, each word times S
represents the integrated resistance 2d/k of the link centered there. For
a known heterogeneous reference use the integral of reciprocal material
between the endpoints. Rounded words compare only the represented media.

The [extracted scan](Mhd/Bridges/HallLayer/ResistanceScan.lean) visits the
center j+1 on the way from node j to j+2. Even periods have two chains
starting at zero and one. Odd periods have one chain starting at zero
that traverses two physical periods. [Coverage and seams](Mhd/Hall/Layer/Chain.lean)
explain why splitting an odd grid erases a genuine flux. Each chain reports
its largest absolute prefix discrepancy and its signed final discrepancy.
For alternating coefficients 1 and 4 on a unit circle, take S = 2d/8.
Point samples give words 8 and 2 against a harmonic reference of 5. The
two scaled totals are −3/8 and 3/8 at every even resolution. Exact links
over one full material period give 5 at every center.

For real, zero-sum integrated loads f and g on a chain, let u and v
solve the two periodic problems with these loads respectively. The
[comparison theorem](Mhd/Bridges/HallLayer/Resistance.lean) gives

```
|sum(u g − f v)| ≤ S (2 peak + |total|) sum |f| sum |g|
```

Here the integrated load is the negative centered bend with conductance
k/(2d). [Cross-testing](Mhd/Hall/Layer/Resistance.lean) eliminates the
arbitrary potential offsets. Summation by parts charges the final drift
once and each flux variation once. [Equal totals](Mhd/Hall/Layer/ResistanceExample.lean)
can still give inverse energies 12 and 16 for the same load.

If the unit-period reciprocal profile has primitive ρx + P(x), with P
periodic and bounded in magnitude by B, [exact links](Mhd/Bridges/HallLayer/Primitive.lean)
against reference 2dρ give zero total and S peak ≤ 2B/M for M physical
periods on the unit circle. The theorem assumes exact primitive differences.
It does not establish material provenance, bind these words to live solver
buffers or bound continuum wave error. No solver input is changed.

The [four-site control](Mhd/Hall/Layer/Locked.lean) starts from a single
Fourier mode. With material 1, 6, 1, 6 and h g/(8 dx²) = 1/8 the measured
mode vanishes at step two and recovers unit magnitude at step four. A
restart from the low coefficient alone loses information. The [Rust replay](../src/certs/hall/resistance/layer_tests.rs)
gets zero correction radius from the line producer at all four steps.
The `hall-layer` suite includes both the resistance capture and this control.

### What a two-cell resistance omits

For a forward link of width ε, let s increase from 0 to 1. In one exact
resistance unit supply the integrals L of (1−s)/k and D of s/k against
physical length. Each hat spans the entire link. Their sum is the raw
resistance R. The signed moment b = ε(L/R − 1/2) is positive toward the
left endpoint. The forward centroid displacement ε(D/R − 1/2) equals −b.

Use [`hat_moments`](../src/certs/hall/resistance.rs) at every material
center. Both words must lie in 1 through 2³¹−1. This leaves room for
any neighboring sum in a u32. Pass the moments in site order and a
same-length output slice to `corrected_links`, then pass the output to
`compare`. Shape errors leave the output unchanged. In chain order,

```
discrete[i]  = D[i] + L[i+1]     reference[i] = L[i] + D[i]
prefix[j]    = L[j] − L[0]       total = 0
```

The [extracted loop](Mhd/Bridges/HallLayer/Moments.lean) uses the
center two sites ahead. The [peak](Mhd/Bridges/HallLayer/MomentChain.lean)
is the largest absolute change from the initial L on each circuit.
This diagnostic changes no prepared material, solver or conservation law.
Evolving the corrected stiffness would change individual static links.

For real integrated loads f, the [dual flux proof](Mhd/Hall/Layer/DualFlux.lean)
identifies the corrected graph flux with the unique periodic affine flux
having the prescribed jumps and zero reciprocal-weighted integral. The
corrected inverse energy exceeds its affine flux integral by exactly
sum γᵢ fᵢ², where γᵢ integrates s(1−s)/k over the link. For k ≥ c > 0
let P be the reported peak times the resistance unit and B = 2P (sum |fᵢ|)².
The [combined bound](Mhd/Bridges/HallLayer/MomentPairing.lean) places the
raw inverse energy minus that same integral in [−B, B + ε/(4c) sum fᵢ²].
A density load must first be multiplied by ε. Exact registration of the
physical moments, coefficient bounds and the periodic solutions are
premises of that identity. The finite evolution construction below supplies
the periodic solutions.

[Six identical raw readings](Mhd/Hall/Layer/MomentCollision.lean) can
hide corrected inverse energies 128/3 and 119/3 on the first circuit.
Even the best prediction on this pair has worst-case error 3/2 in
units of ε/32. The [Rust control](../src/certs/hall/resistance/layer_tests.rs)
builds both circuits from shared physical half cells.

[Equal hats](Mhd/Hall/Layer/HatCollision.lean) still leave a cell term.
On three unit links, compare reciprocal profiles 1 and 6s² − 6s + 2.
Both endpoint hats equal 1/2, including after the half-link shift.
The first circuit has identical corrected fluxes for load (1, −1, 0)
but affine pairings 1/3 and 2/5. A zero scan peak cannot remove the
integration allowance.

### Dynamic link measurements

The [local pencil](../src/certs/hall/pencil.rs) uses the forward resistance
coordinate y. In one integer scale D supply t, v, w, z for the harmonic
mass entries M01, M11 and the first dynamic row W00, W01. The tests are
1 and y − 1/2. Reversal negates t and z. Keep these observations separate
from the reciprocal hats used by `WaveRun`.

For endpoint mean x, difference y₁ and one internal amplitude a, the mass
and stiffness before physical scaling are

```
M = [D t w; t v z; w z μw] / D
K = diag(0, D, w) / D.
```

Multiply M by the link width and K by the inverse integrated resistance.
The [captured constructor](Mhd/Bridges/HallLayer/Pencil.lean) checks
D > 0, Dv > t² and w > 0. It computes μ as an exact positive ratio with
signed 128-bit intermediates. [Completing squares](Mhd/Hall/Layer/LinkPencil.lean)
leaves w/(60D) on the unnormalized internal coordinate, giving μ = 1/10
for constant material. Static minimization sets a = 0. Below the pole, eliminating a
adds −s²R/(1−sμ) to the normalized endpoint pencil. The rank-one
coefficient R has first row (w,z)/D. The residue at s = 1/μ is R/μ³.

[Reflected cubic profiles](Mhd/Bridges/HallLayer/PencilCollision.lean)
give D = 10080, t = 0, v = 840, w = 841 and z = ±12. They have the same μ.
The [mixed form](Mhd/Hall/Layer/LinkOrientation.lean) telescopes for a
constant signed amplitude but adds coherently under sign modulation at twice the carrier.
[Restart](Mhd/Hall/Layer/LinkRestart.lean) can fail even with both quadratic
invariants. In the uniform sector, opposite internal amplitudes at zero
endpoints yield opposite endpoint signals after a quarter turn. This
counterexample allows arbitrary enlarged states.

The constructor checks local algebra. Material registration, uniform
conditioning, global assembly and a full-field propagation estimate for
this enlarged state remain separate obligations. No solver or checkpoint
format consumes the pencil.

#### Two internal amplitudes

Use `pencil::complete_pair` when both loads can be measured. In the same
scale D, add the linear compliance u = W11 and the bubble mass entries
p = Z00 and q = Z01. For density ρ in the forward resistance coordinate
and tests ℓ = (1, y − 1/2), the zero-endpoint solutions satisfy
−f″ = ρℓ. W/D integrates ℓᵀf against ρ and Z/D integrates fᵀf against ρ
before completion. Reversing a link negates t, z and q.

```
M = [D t; t v]      W = [w z; z u]      Z = [p q; q l]
mass = [M W; W Z] / D                  stiffness = diag(0, D, W) / D
P = W M⁻¹ W
l = P11 + (q − P01)² / (p − P00) + det(W) / (140 w)
```

Apply the same physical factors as above. The [extracted function](Mhd/Bridges/HallLayer/PairPencil.lean)
requires positive D, det(M), det(W) and p − P00, in that order. It returns
the completed l in numerator units as six signed factors. Use rational
division and widen before squaring the mixed factor. Even accepted data
can overflow a 128-bit square. Only the constructor result carries the
guarantee. Exact observations outside the common word scale and the
effects of rounding require separate treatment.

The [mass proof](Mhd/Hall/Layer/PairMass.lean) gives a sharp margin of
1/140 after ordered normalization of the second direction. Dropping the
mixed square can give mass −139/140 even with all three blocks positive.
In constant material l/D = 1/30240. The [response](Mhd/Hall/Layer/PairResponse.lean)
in numerator units adds −s²W − s³Z − s⁴Z(W − sZ)⁻¹Z near zero. A single
rank-one factor cannot reproduce W when its determinant is positive.

For densities 1 ± P₅(2y − 1)/2 with P₅ the Legendre polynomial, the
[extracted pair](Mhd/Bridges/HallLayer/PairCollision.lean) retains
q = ±3953 at D = 164324160. The completed diagonals agree, as do the two
exact diagonals across the pair. Observing M, W, Z00, Z11 and |Z01| on
every link still leaves a [carrier obstruction](Mhd/Hall/Layer/QuinticOrientation.lean)
for the mixed cubic form at fixed resistance. This finite bound does not establish an error
rate for the evolved physical field. Neither constructor advances a wave.

### Resonant orientation words

[`resonance::orientation`](../src/certs/hall/resonance.rs) selects a
reflected cell profile at any periodic link index i. For N cells and mode
m with 0 < 4m < N, use the forward profile exactly when

```
2 * ((m * (2*i + 1)) mod N) <= N.
```

This is the midpoint sine sign at twice the carrier frequency. Both zeros
take the forward sign. Apply `opposite` to the completed word to obtain
the other medium. Negating the sine before the comparison would preserve
the ties. [Extraction](Mhd/Bridges/HallLayer/Resonance.lean) covers the error
order, widened operations and every u32 index. The
[quintic bridge](Mhd/Bridges/HallLayer/ResonantPencil.lean) takes either
orientation through the two-mode constructor at amplitude 1/2.

Consider equal widths, common resistance and densities 1 ± α Pⱼ(2y − 1),
with 0 < α < 1 and Pⱼ the Legendre polynomial. The instruments are distinct.

| Family | Observed on each interval | Additional signed entry |
|---|---|---|
| Cubic | R, M, W00 | W01 |
| Quintic | R, M, W, Z00 | Z01 |

[Pair composition](Mhd/Hall/Layer/Overlap.lean) eliminates the common
endpoint at four times the elementary spectral parameter. It assumes
the elementary boundary expansion with a continuous fourth-order
remainder. For each family, even the elementary and forward two-cell
[arrays together](Mhd/Hall/Layer/ResonantReports.lean) miss every choice
of signs. The extra signed pair entry observes adjacent sums, which
distinguish the two resonant words. Only opposite alternating binary
words can still collide on even rings. This is a statement about these
families at fixed amplitude and resistance.

[Transfer elimination](Mhd/Hall/Layer/ReflectedTransfer.lean) requires
determinant one and nonzero upper-right entry b. It gives a cyclic
diagonal potential proportional to the current sign minus the preceding
sign. There are [exactly 4m changes](Mhd/Hall/Layer/ResonantWord.lean).
On the complex carrier span the squared norm of multiplication by these
jumps is at most 32m/N. The [compressed mixed entry](Mhd/Hall/Layer/ResonantCarrier.lean)
can be nonzero when N/gcd(2m,N) is odd, even on prime grids.

The [Schur bounds](Mhd/Hall/Layer/ScatteringSchur.lean) require an
invertible complementary block with a quantitative gap. The
[field comparison](Mhd/Hall/Layer/ScatteringLoss.lean) requires two
isometries with eigenmodes aligned to one unit datum. Given vanishing
alignment errors and a limiting phase difference with nonzero half-angle
sine, the [risk theorem](Mhd/Hall/Layer/ScatteringRisk.lean) gives the
corresponding inverse power for every sufficiently large integer N.
It quantifies over predictors of the whole array at fixed datum and time.
The continuum transfer, spectral window and physical alignment estimates
remain separate obligations. The selector supplies test media orientations
and makes no solver or restart changes.

### Signed Hall reversals

At zero mean signed reciprocal, a constant cell flux need not vanish.
Its centered primitive supplies a second physical direction. The positive
resistance coordinate and positive link pencil above require a different
material class. No change to the Hall step or restart format follows.

In [normalized coordinates](Mhd/Hall/Reversal/Companion.lean) the generator
H sends (U,V) to (ωV, −ωU − (d + ih)V). For guide g, frequency ξ, scaled
reciprocal mean μ and positive primitive norm σ, the coefficients are
ω = gξ/σ, d = −g Im(μ)/σ² and h = g Re(μ)/σ². Nonnegative damping
contracts every pair. The exact squared mass lost is 2d ∫ |V|². For
nonzero frequency, positive damping and nonzero data this is strictly
positive at every positive time. The lossless quarter turn instead
moves all incident mass to the companion. Restart needs its phase.

The critical ramp and shelf laws share μ = −iπ/√3 but use squared
primitive norms 1/48 and 1/24. With g = 1, ξ = 2π and identical initial
data (1,0), their visible signals differ strictly at τ = 1/(4√48).
An outer observer with overlap 1/√2 misses half the shelf companion
mass. These are exact reduced examples. Identifying their parameters
from shrinking microscopic profiles remains an analytic obligation.

Let E reconstruct the pair, J lift it into the microscopic generator
domain, and D = J − E. Supply outward bounds p,q on the squared column
norms of D and r,i on the absolute real and imaginary parts of their
inner product. All four numerators and the squared budget l have the
same positive denominator s. The [Rust check](../src/certs/hall/reversal.rs)
requires p,q ≤ l and r² + i² ≤ (l−p)(l−q). Equality is allowed. The
[captured comparison](Mhd/Bridges/HallReversal/Check.lean) covers every
machine input. The [Gram proof](Mhd/Hall/Reversal/Gram.lean) gives
‖D‖ ≤ a = √(l/s). Columns 1 and i pass every real unit probe with
norm one but amplify a complex unit input by √2.

The [field theorem](Mhd/Bridges/HallReversal/Field.lean) requires a
strongly continuous microscopic contraction and right generator data
AJ = EH on the two lifted columns. For initial mismatch b, the full
error through time T is at most b + a(2 + T‖H‖)‖z₀‖. A
[rotation](Mhd/Hall/Reversal/Lift.lean) attains the factor two under
the abstract assumptions. For isometric E, prepared unit data and bound
ε, the [observation theorem](Mhd/Hall/Reversal/Observation.lean) bounds
the sum of squared readout error and orthogonal residual mass by ε².
An independently balanced nonnegative loss differs from the reduced
integral by at most 2ε.

For the prepared pair (1,0), zero detuning and ω > 0,
[`quarter_turn`](../src/certs/hall/reversal.rs) uses only p,q and s.
Choose `Abrupt` for d = 0 or `Critical` for d = 2ω. The choice determines
the lift as well as the reference trajectory. With column norm bounds
a,b the [variation estimate](Mhd/Hall/Reversal/Variation.lean) charges
each column its coordinate's initial and final magnitudes plus total
variation. This gives 2(a + b) or 2(a + b/e) throughout 0 ≤ ωτ ≤ π/2.
The critical companion turns at ωτ = 1. Charging twice its terminal
magnitude after that time underestimates the variation cost.

The [captured search](Mhd/Bridges/HallReversal/ColumnRadius.lean)
rounds each norm up to the least covering millionth. Zero scale fails.
The critical weight rounds up to 0.368. At ωτ = π/2 the reference norm
is one or lies in [0.626, 0.627]. Expand by the field radius, intersect
with [0,1] and subtract squared endpoints from one in reverse order.
The [loss proof](Mhd/Bridges/HallReversal/QuarterField.lean) uses the
same isometry and microscopic contraction as above. A large field
radius can give [0,1]. Overlap is inconclusive.

[Exact replays](Mhd/Bridges/HallReversal/Compact.lean) at scale 100000
give the following outward-rounded intervals for 1 − ‖v(τ)‖².

| Periods | Reference | p | q | Loss |
| ---: | --- | ---: | ---: | --- |
| 64 | Abrupt | 2 | 54 | [0, 0.107773] |
| 64 | Critical | 2 | 166 | [0.556532, 0.655354] |
| 32 | Abrupt | 5 | 216 | [0, 0.202723] |
| 32 | Critical | 6 | 646 | [0.507690, 0.696011] |

The [cell inverse](Mhd/Hall/Reversal/CellLift.lean) fixes the phase
and sign for D = ∂ + iθ, 0 < θ < π, c = K + iν, measurable real K
and ν > 0. For the periodic inverse P of D, solve q = P f and
j = −δ P(c⁻¹q) with f = EH z / i. The total flux −δ q and field j
are periodic H¹ representatives, giving −(i/δ) D(c D j) = EH z.
Reversing the denominator phase breaks the seam even for a constant
load. Negating j fails for every nonzero load.

The [cell theorem](Mhd/Bridges/HallReversal/Cell.lean) requires the
microscopic L² contraction to realize this differential graph.
For caller-supplied profiles, registration of K and the phase, isometric
reconstruction and rigorous column bounds are premises. Identifying the
norm deficit with physical dissipation requires the energy identity.
Here δ is the cell period and physical time is δτ at fixed Fourier sector.

### Graded cell integration

[`graded_quarter`](../src/certs/hall/reversal.rs) accepts exactly the
four `GradedCell` variants in the table above. It chooses the reference
and budget together and runs the same integer calculation as
`quarter_turn`. The offline [kernel replay](Mhd/Hall/Reversal/Replay.lean)
justifies those constants. Runtime uses no quadrature or floating point.

For M = 32 or 64 set δ = 1/M, ν = δ², θ = 2πδ and ω = 2π√48.
The [sharp cell](Mhd/Hall/Reversal/Profile.lean) takes +1 then −1 on
the two halves. Each ramp replaces both jumps, including the periodic
seam, by linear transitions of full width δ/√3. The [isometry](Mhd/Bridges/HallReversal/Triangle.lean)
uses 1 and 4√3 (1/4 − |s − 1/2|) as an orthonormal pair. The comparison
uses scaled time 1/(4√48), incident pair (1,0) and zero detuning.

Each piece has 16384 addressable intervals. On a ramp, divide the core
0 ≤ |K| ≤ ν and every successive doubling of |K| into quarters. This gives
210 panels at M = 64 and 178 at M = 32. Sharp cells need two panels.
Each of the two columns uses a continuous periodic polynomial trial for
the signed flux P and field J, with independent derivatives across cuts.
Integer traces must match exactly. The [checker](Mhd/Hall/Reversal/Panel.lean)
derives the material, load and width from the cuts. For panel width h,
D = ∂ + iθ, c = K + iν and f = EH z / i, it bounds the real and imaginary
components of h(DP + δf) and h(cDJ − P) by 10⁻¹⁵ everywhere inside the
panel. It integrates both real squares of J − E z using
[enclosed polynomial moments](Mhd/Hall/Reversal/PanelPoly.lean).
The integral of xᵏ on [0,1] is 1/(k+1). One factorial clears all the
monomial denominators before the final outward rounding.

With Rₚ and Rⱼ the summed residual charges, G the summed upper bound
on trial squared error and B = 1 + 1/(2 sin(θ/2)), the
[periodic stability theorem](Mhd/Hall/Reversal/Residual.lean) bounds
the exact squared column error by (√G + B(Rⱼ + B Rₚ)/ν)².
Here B ≤ 20. At most 256 panels give an additive norm error at most
10⁻⁶. An integer comparison pays for the cross term and rounds outward
at scale 100000. [Negative controls](Mhd/Hall/Reversal/Adversarial.lean)
include a perturbation with double roots at the two endpoints and the
midpoint. Those value and derivative probes miss a discrepancy above 0.9.

The [captured result](Mhd/Bridges/HallReversal/Graded.lean) now needs
only a contractive realization of the registered differential graph to
bound the norm deficit. The proof covers both diagonals. It makes no
claim about mixed Gram entries, arbitrary interpolations of sampled
materials, or other period counts.

Run `merci verify run hall-reversal --repo-root .` for the capture,
kernel replay and axiom audit. The first build takes several minutes.
The trial data and proof batches came from a generator that is no longer in the
repository. The checked-in files are now the source. The proof uses no
assumption about that generator, its precision or any external interval
arithmetic implementation.

### Loss from a partial record

The two columns above control a prepared incident orbit. A general restart
can hide arbitrary fields. Record total initial mass m and the mass a of
the orthogonally retained component, including both visible amplitudes.
The omitted mass is r = m − a. For modeled retained survival q, the
[Rust check](../src/certs/hall/omission.rs) supplies the offset in

```text
predicted loss = (m − w r / 2) − q
absolute error ≤ δ a + 2 c √(a r) + w r / 2
```

All numerators use one positive scale. Masses must be exact, bounds
outward and tolerance no greater than the intended allowance. Throughout
the requested window, bound the error of q by δ a, omitted survival by
w r and the absolute real inner product of the two evolved fields by
c √(a r). Contraction permits w = 1 and c = 1/2. The
[captured comparison](Mhd/Bridges/HallOmission/Arithmetic.lean) checks
the sign before squaring and uses division with remainder to avoid a
130-bit intermediate. [Soundness](Mhd/Bridges/HallOmission/Bound.lean)
uses these bounds and the exact mass split. Interpreting the norm deficit
as physical loss still needs energy balance. A refusal concerns these
bounds alone. The estimate is insufficient to continue the field.

A [contractive projection](Mhd/Bridges/HallOmission/Counterexample.lean)
maps (1/2, ±1/2) to itself or zero depending on the sign. Both inputs
have the same retained first component. Omitting coupling would certify
1/16 against an actual error of 5/16. Even arbitrarily many fixed
linear readings leave [blind pairs](Mhd/Hall/Reversal/Blind.lean) in
infinite dimension under a strongly continuous contraction semigroup
compact at every positive time. With initial mass known and a unit ball
of inputs, minimax loss error is 1/2 on any nontrivial full window. It
rises to 1 for histories right continuous and exact at zero. These
obstructions do not cover a finite grid or arbitrary nonlinear storage.

A delay need not help. At a fixed time, [compact contractions](Mhd/Hall/Reversal/Abrupt.lean)
that asymptotically preserve every fixed input norm do so uniformly on
compact classes. On the whole unit ball the worst error still approaches
1/2, even for changing complex-linear observations of fixed finite dimension. This covers the
abrupt scenario given its pointwise limit and compactness.

For a positive delay b, the [diagonal model](Mhd/Hall/Reversal/Delayed.lean)
instead has sharp error exp(−2 b γₙ)/2 after n additional bounded complex-linear
readings, with rates indexed from zero. The [signed ordering](Mhd/Hall/Reversal/CollisionOrder.lean)
counts both signs of each sharp root. Using the normalized ramp flux law
at b = 0.001, the [two-mode gap](Mhd/Hall/Reversal/Collision.lean)
exceeds 0.36754. Tolerance 0.1 requires and admits two additional
bounded complex-linear readings. The threshold persists for a uniform
loss discrepancy ≤ 0.01668. If nonlinear measurements are allowed,
[one real reading](Mhd/Hall/Reversal/Nonlinear.lean) suffices. The sum
of squared amplitudes of the two slow modes determines their entire
survival history because the rates agree. This discards both phases.
For n ≥ 2 the [captured estimate](Mhd/Bridges/HallOmission/Threshold.lean)
uses scale 100000, tail cap 16664 and tolerance 8332 with zero model and
coupling charges in the diagonal model. Its remaining allowance of 1668
covers the transfer to physical loss. Supply exact representable masses
and evaluate retained survival exactly for this specialization.

The flux and survival laws, physical compactness and a uniform discrepancy
for any particular finite period remain external. Fixed-mode convergence
alone cannot supply the discrepancy. Run
`merci verify run hall-omission --repo-root .` to check the capture,
Rust tests and audited theorems.

### From inverse work to finite wave evolution

For positive semidefinite generators A and B in one finite complex mass
space, require the same kernel and bound the norm of D = B† − A† by η.
For common data z let E = Re ⟨z,Az⟩. The [cutoff](Mhd/Hall/Layer/SpectralCut.lean)
retains the reference eigenvalues up to r², including zero. On a retained
state u the [transfer](Mhd/Hall/Layer/InverseTransfer.lean) sends u to
u + DAu. Applying B gives Au, leaving DA²u as the evolution defect.
The proof needs neither commutation nor a bound on the target energy.

For continuous time t ≥ 0 take τ = t|g|. For m matching midpoint steps
take τ = m|hg|, with no restriction on h. In either case the
[mass norm of the difference](Mhd/Hall/Layer/CutoffRate.lean) is at most

```
√E inf_{r>0} (2/r + 2ηr + τηr³) ≤ √E (2 + τ + 2√η) η^(1/4).
```

On the [mean-zero chain](Mhd/Bridges/HallLayer/MassFrame.lean) coordinates
store √ε times density. For any successful [two-column scan](Mhd/Bridges/HallLayer/ScanComparison.lean),
use η = Nε (|D_N| + 2P) with physical terminal drift D_N, peak P and circuit
length Nε. The discrete column supplies the reference energy. For
[registered hats](Mhd/Bridges/HallLayer/ChainEvolution.lean) with
0 < a ≤ ρ ≤ 1/c and c > 0, both graphs can instead use the same affine
reference. Its inverse subtracts the exact cell term from corrected graph
work. Then η is ε²/(4c) for corrected links and ε²/(4c) + 2NεP for raw
links. For bounded reference energy and guide time the corrected comparison
costs O(√ε). The physical comparison below charges the transfer to
cell averages and the change of registration separately.

[One mode](Mhd/Hall/Layer/CutoffSharpness.lean) already forces the quarter
power. Frequencies n² and n²+1 with amplitude 1/n give unit reference
energy, inverse gap 1/(n²(n²+1)) and separation 2/n at time π with g = 1.
Unit amplitude permits separation two. Changing a zero mode to an odd
frequency gives the same separation at zero reference energy.
[Matching midpoint steps](Mhd/Hall/Layer/MidpointSharpness.lean) recover
each strict violation under refinement even when one stiff step hides it.
These examples concern general inverse bounds and leave room for stronger
rates from additional structure.

### From cell averages to the centered physical field

The [registered chain](Mhd/Bridges/HallLayer/RegisteredChain.lean) connects
the captured scan to a continuum model on a mean-zero complex Hilbert space.
K is its bounded positive injective inverse. J embeds edge-cell constants
isometrically and P is the adjoint average. The proof takes two physical
inputs in addition to the registered hats and material bounds.

- [Readout](Mhd/Bridges/HallLayer/CellReadout.lean) identifies mass and cell
  averages with actual integrals. A state with form norm at most e has a
  continuous periodic representative with increments given by its integrated
  derivative and derivative norm at most e/√c.
- [CellFlux](Mhd/Bridges/HallLayer/FluxCompression.lean) supplies periodic
  face potentials, integrated divergence, reciprocal-weighted increments
  and the physical work identity for cell loads. These force affine fluxes
  and the same gauge as the corrected graph. Lean derives P K J = B⁻¹
  for the finite ideal generator B.

The [lift](Mhd/Hall/Layer/CellLift.lean) K J B preserves averages and
minimizes energy. The projection error costs δ times the form norm or δ²
times the load norm, with δ = ε/√(2c). This conservative cell estimate
follows from integrating the derivative. The report uses the sharper
Poincaré constant ε/(π√c).

The weak laws are (K u)′ = igu or the corresponding midpoint difference.
Only the initial bound |⟨u₀,f⟩| ≤ e √Re⟨f,Kf⟩ is required for all loads f.
[Energy propagation](Mhd/Hall/Layer/WeakEnergy.lean) uses two passes of
K(r⁻²I + K)⁻¹ and density of the range. The [low residual](Mhd/Hall/Layer/CellResidual.lean)
pairs an unresolved lift with an unresolved load, gaining two factors of δ.
With the finite cutoff r² the transfer costs (6/r + 2δ + τδ²r³)e.
Taking r = 1/√δ recovers the half power without continuum eigenvectors.

[Physical evolution](Mhd/Bridges/HallLayer/PhysicalEvolution.lean) starts
both graphs from point samples, keeps their actual sampled mean, then
integrates the full squared error over centered cells. Sampling costs at
most δe and the half-cell shift costs εe/(2√c). The translation acts on
the physical solution. For either graph the resulting L² bound is

```
e [(6 + τ)√δ + 3δ + (2 + τ + 2√η) η^(1/4) + ε/(2√c)].
```

Use the inverse budgets above. For corrected links and δ ≤ 1 this is at
most (14 + 2τ)√δ e. Use half the sum of the squared circuit errors with
the corresponding circuit energies, including on the odd double cover.
[Flux factorization](Mhd/Hall/Layer/FluxFactor.lean) identifies the dual
energy ball for K = Q† Q with the image under Q† of a flux ball. The
minimum-norm flux lies in the closure of the range of Q. Membership in
the range itself is equivalent to the potential belonging to the range
of K. The [readout constructor](Mhd/Bridges/HallLayer/FluxReadout.lean)
therefore needs a derivative estimate only on adjoint primitives. It
still requires mass and averages for all classes.

[Inverse dynamics](Mhd/Hall/Layer/InverseDynamics.lean) constructs the
unique midpoint orbit for every signed schedule on a bounded symmetric
injection. For a positive injection, [time reversal](Mhd/Hall/Layer/FluxEvolution.lean)
preserves the exact dual energy, including infinity. Given an initial
flux, `Readout.midpoint_from_flux` constructs the continuum orbit and the
sampled comparison for either registered graph. For continuous time the
inverse derivative law already gives uniqueness. Constructing the physical
primitive and flux identities from a measurable coefficient, constructing
the continuous group and bounding time discretization remain open in Lean.

[Exact inverse compression](Mhd/Hall/Layer/CellObstruction.lean) can miss
a unit-energy mode at every time and step. A singular inverse can even hide
motion from zero at zero guide. [One periodic turn per cell](Mhd/Hall/Layer/CellAlias.lean)
gives zero averages, unit samples and a sign reversal under the half-cell
shift. Its initial centered squared error is two. This family excludes
every sampling power above one on derivative-controlled data.

### Inexact midpoint trajectories

[Variable schedules](Mhd/Hall/Layer/Propagation.lean) replace the fixed
guide increment by signed dⱼ and use τ = ∑ |dⱼ| through the requested
prefix. The [physical comparison](Mhd/Bridges/HallLayer/InexactEvolution.lean)
uses the same increments for both weak and computed trajectories. It applies
to arbitrary arrays wⱼ of complex transverse densities By + i Bz. On each
circuit, with forward resistances Rᵢ, set

```
mᵢ = (wⱼ₊₁,ᵢ + wⱼ,ᵢ) / 2
Qᵢ = (mᵢ₊₁ − mᵢ) / Rᵢ
rⱼ,ᵢ = wⱼ₊₁,ᵢ − wⱼ,ᵢ − i dⱼ (Qᵢ₋₁ − Qᵢ) / ε.
```

The [stencil identity](Mhd/Bridges/HallLayer/GraphStencil.lean) derives
this action from the inverse work by testing differences of point loads.
Both means on an even grid count. For a change Δμ of the circuit mean,
the [squared defect](Mhd/Bridges/HallLayer/Inexact.lean) includes Nε |Δμ|²
in addition to the squared projected residual. An independently restarted
solve also pays the mass norm of every jump into its local initial state.

For contiguous data and final observation b, the centered field error is at most

```
spatial(ε,c,η,τ) e + ‖w₀ − samples(u₀)‖ + ∑ ‖rⱼ‖ + ‖b − wₙ‖.
```

Use the spatial factor above with ε = 2 dx. For the raw graph use the larger
circuit peak and the actual circuit length Nε. The corrected graph uses
η = ε²/(4c). Use the same graph for every residual. The
[combined budget](Mhd/Bridges/HallLayer/SpatialOrder.lean) uses the root of
half the sum of squared circuit form norms for e. Each discrete norm is
√(dx ∑ |vᵢ|²) over all x sites, by [node coverage](Mhd/Bridges/HallLayer/CircuitMass.lean).

[`WaveRun`](../src/hall_ct/certify/wave.rs) borrows the installed state
exclusively. It compares the first x-line at each accepted transition and
takes the largest terminal difference over all tangential copies. It accepts
positive solver durations hⱼ and uses dⱼ = hⱼ g with the supplied signed
guide g. The clock is the sequence of requested durations. Neither measured
material nor a corrected link replaces a solver input. Differences between
the live evolution and the comparison graph enter the measured residual.
Only the final observation term is replaced on commit. The initial error
stays fixed, and time and defects accumulate. Setup retains one link per x
site. Each subsequent check charges one line and one grid pass with no
allocation. Refusal or cancellation discards the candidate and preserves
the prior bound and spent work.

The reference requires exact registered hats and point values, reciprocal
material bounded above and away from zero, the supplied coefficient floor
and initial form bound, and the physical realization and weak evolution
described above. The assembly and scan are captured. Live buffer selection,
the [floating stencil and reductions](../src/hall_ct/certify/wave/measure.rs),
outward readout and commit wiring remain trusted. This bounds transverse
fields on each x-line against matching physical midpoint steps. It gives
neither full nonlinear uniqueness nor an error against continuous time.

[Negative controls](Mhd/Bridges/HallLayer/InexactSharpness.lean) include
a rotating mode with squared error n² and summed squared defects 2n,
a pure mean drift invisible to the projection, two exact solves separated
by a hidden restart, and an exact solve with a wrong observation.

### Binding a reciprocal profile to a prepared step

Build a [`ReciprocalProfile`](../src/certs/hall/primitive.rs) from a positive
integer scale and 1 to 65535 equal phase bins. Supply positive integer bands
enclosing `scale / k` throughout each bin. A bin spanning a jump must
enclose both sides. Point samples cannot establish that premise.
`on_grid(n, M, phase_ticks)` registers M full material periods across n
spacings, with n at least three and M positive, both fitting u32. A period
has n times the bin count in ticks. The offset at node zero must lie in
the first period. Recompute it on refinement to keep physical phase fixed.

Two prefix tables cost linear time and storage in the bin count.
`link(j)` integrates from node j−1 to j+1 in constant work, even across
many periods. The [extracted evaluator](Mhd/Bridges/HallLayer/Link.lean)
rounds the lower average down and the upper average up. Its enclosure
allows [integrable variation within bins](Mhd/Hall/Layer/Reciprocal.lean).

[`PreparedHallStep::certify_material`](../src/hall_ct/certify/layer/material.rs)
requires unforced, nonresistive Hall evolution, positive material and
bitwise identical tangential copies. It bills one grid pass and checks
each live reciprocal against the exact binary64 coefficient. An upper
endpoint beyond u64 fails closed. For instance, hardware division gives
5 for `8 / 1.6`, but the [stored word](Mhd/Bridges/HallLayer/ReciprocalWord.lean)
requires [4, 5] in whole units. The [checked ratio](Mhd/Bridges/HallLayer/Ratio.lean)
retains the exact scaled reciprocal until division. If the denominator
exceeds 2⁹⁶, even the largest scale gives less than one fractional tick.
The check then permits an interval from zero to scale / 2⁹⁶.

The prepared scan uses [directed division](Mhd/Bridges/HallLayer/Refine.lean)
with 32 fractional bits on both the live ratio and the reference integral.
It sums four unsigned endpoints and subtracts opposite endpoints before
rounding each signed prefix to whole units. This preserves the fractional
part shared by successive prefixes. At most 2³² links of size at most
(2⁶⁴ − 1) × 2³² ticks fit in each u128 sum. The [accumulator](Mhd/Bridges/HallLayer/Rounding.lean)
takes unsigned differences before narrowing to signed whole units.

For example, 4097 links with identical exact averages of 3/2 now give
zero drift and zero peak. Subtracting [1, 2] from [1, 2] independently
would have given a peak of 4097. Equal outward intervals for 4/3 still
give a peak of one because 4/3 has no exact binary representation.
[Singleton input bands](Mhd/Bridges/HallLayer/Width.lean) add at most two
fractional ticks of interval width per link. Every projected prefix then
spans at most three whole units, regardless of grid size. This width
bound allows large physical drift. Genuine uncertainty in a supplied
band can still accumulate across the full chain.

For each chain the signed total lies in [lower, upper] and every absolute
prefix is at most peak, all in units S = 2 dx / scale. The caller limits
peak in these units. Zero requires exact agreement. The
[prepared pairing bound](Mhd/Bridges/HallLayer/Fine.lean) uses the
formula above with `max(abs(lower), abs(upper))` in place of `|total|`.
The certificate retains dx and scale separately to avoid rounding S.
Compared with the original [whole-unit scan](Mhd/Bridges/HallLayer/Traversal.lean),
the refined scan returns a contained total interval and no larger peak
when both succeed on the same inputs. A tighter peak can admit a step
previously refused by the caller's limit. The public `link(j)` result
continues to use whole units.

Success returns the same transition for optional endpoint certification
or commit. Failure drops it without installing a candidate or refunding
billed work. Material is never replaced. The spatial result alone gives
no time-step or continuum wave bound. The caller supplies profile validity
and registration. The [captured constructor](Mhd/Bridges/HallLayer/Construction.lean)
builds both columns from the same input bands after validation and
reservation of two empty vectors. Lean checks each exclusive prefix,
both final sums and the column views passed to the evaluator.

The [copy scan](Mhd/Bridges/HallLayer/Copies.lean) checks each x-fastest
copy against its first-line word. The [centered walk](Mhd/Bridges/HallLayer/Walk.lean)
starts each chain from zero and checks the first result before beginning
the second. The [composition](Mhd/Bridges/HallLayer/Traversal.lean) derives
the trace, copy equality and peak limit from successful scans given local
callback contracts. Allocation, input validation, live buffer selection,
control provenance, callback wiring and budget handling remain trusted.

## Local time accuracy

`merci verify run hall-temporal --repo-root .` checks the Hall tests, the
`hall-square` capture, the [time certificate](Mhd/Bridges/HallTemporal.lean)
and the [four-site counterexample](Mhd/Hall/HallTemporalWhistler.lean).
For an initial field a, candidate x, duration h and pure Hall rate F, set
v = h F(a), d = h F((a + x)/2). The comparison p(s) = a + s v + s²(d − v)
starts with the exact velocity. Its final mismatch x − p(1) is the full
Faraday residual, including any displacement outside the curl sector.

[HallFluxNorm](Mhd/Bridges/HallFluxNorm.lean) converts the captured axis
totals to density bounds. Use R for the mismatch norm and M for the largest
upper bound on ‖p′ − h F(p)‖₂ at s = 1/4, 1/2, 3/4, 1. The defect is zero
at s = 0. [QuarticSamples](Mhd/Core/QuarticSamples.lean) bounds its
supremum by 9 M / 4. With g bounding one-sided work on the whole path,
the local error is at most

```text
R + (9 M / 4) / (1 − g/n)^n,   0 ≤ g < n,   n = 65536.
```

[The Rust check](../src/hall_ct/certify/temporal.rs) bounds the reciprocal
power with 16 outward squarings. The proof assumes correct sample coverage,
axis scaling, current differences, scalar enclosures and correspondence
between the real and floating stencils. It needs no midpoint uniqueness
premise. The requested duration is the supplied binary64 step, independent
of rounding in the accumulated clock.

## Common Hall storage on six periodic layers

The [Hall target](Mhd/HallContrast.lean) fixes the supply, removes the two parity means of each field and rephases velocity by the centered difference divided by √3/2. Only the magnetic coupling changes between modes. The two internal rotations both remain √3 λ/2. The [physical equivalences](Mhd/Frontiers/HallSixLayerBridge.lean) distinguish a shared modal matrix from arbitrary live-space storage. The latter needs only two independent modal choices, coincident at zero contrast. A pointwise matrix already fails on a live velocity input. The unchanged supply also fails on the kernel.

### Common designs

The [critical affine design](Mhd/Frontiers/HallContrastContact.lean) is unique, with four rank-one contacts. [Five rational tests](Mhd/Frontiers/HallContactBounds.lean) confine each design coordinate and the contrast c★ = 0.52563151041839742831… to intervals of width 10⁻³⁹. Only weak affine feasibility includes c★. At nonnegative contrast, [finite common storage](Mhd/Frontiers/HallContrastClassification.lean) exists exactly below c★. At c = 1 the explicit range-two stencil still works at λ = 16 with separate modes.

For every positive λ, the [four block tests](Mhd/Frontiers/HallModalStorage.lean) are exact for the corresponding residual convention. The slow tests control the reconstructed storage norm. Bounds alone can fail under projection. For each subcritical nonnegative contrast the [minimum rate](Mhd/Frontiers/HallContrastAttainment.lean) is attained weakly, with strict storage at every larger rate. At c = 13/25 the [rate certificates](Mhd/Frontiers/HallContrastRate.lean) place the minimum strictly between 21.331067897968829 and 21.331067897968830.

The [sharp rate theorem](Mhd/Frontiers/HallRateBounds.lean) gives `minimumRate(c) √(c★ − c) → K` from below in contrast, with `1.5981508485951589016192435170 < K < 1.5981508485951589016192435171`. Freezing the affine optimizer fails the slow block at every positive penalty. Each omitted-block witness gives a direction that improves the other three tests. [Coordinate elimination](Mhd/Frontiers/HallSupportAlternative.lean) then proves that the four tests span precisely the kernel of a positive functional. The [support equation](Mhd/Frontiers/HallContactSupport.lean) bounds every trial design and solves for a moving design at any strictly affordable slope. The [limit argument](Mhd/Frontiers/HallRateAsymptotic.lean) gives no finite error radius. Use exact block tests at a specified rate.

### Nearest-neighbor storage

[Symmetry on all inputs](Mhd/Frontiers/HallLocality.lean) gives exactly the common modal feasibility region, even with site-dependent coefficients. [Symmetry on live inputs](Mhd/Frontiers/HallLiveLocality.lean) allows independent X,Y while sharing Z,L. Both models test positivity and residuals on live inputs only. At contrast one even the larger class requires radius two, and a symmetric radius-two witness works at rate 16.

For the live-only class the [sharp contrast](Mhd/Frontiers/HallSplitThreshold.lean) satisfies
`0.530931739276944701600419346803998067866 < splitCritical < 0.530931739276944701600419346803998067867`.
The [contact construction](Mhd/Frontiers/HallSplitContact.lean) reduces to one continuous scalar equation with opposite signs at rational endpoints. The unique normalized affine maximizer has three rank-one blocks and a zero fast right block. Its [support](Mhd/Frontiers/HallSplitSupport.lean) uses three fixed directions on that zero block. Two directions suffice when one can depend on the contact. A single direction misses a rank-one form on its orthogonal line. The [first variation](Mhd/Frontiers/HallSplitVariation.lean) makes its full derivative positive definite.

For nonnegative contrast, [positive finite rates](Mhd/Frontiers/HallLiveRates.lean) exist exactly below this endpoint. The weak minimum exceeds two and strict feasibility holds exactly above the minimum. With gap Δ = splitCritical − c, weak feasibility requires λ²Δ ≥ 3/8, while λ²Δ ≥ 10⁷ suffices for strict feasibility at positive rates. The [sharp limit](Mhd/Frontiers/HallLiveBounds.lean) of the minimum rate times √Δ lies in (1.5983644044866342804305846349, 1.5983644044866342804305846350). The [comparison](Mhd/Frontiers/HallRateComparison.lean) distinguishes two orderings. Allowing independent mixed entries cannot increase the minimum rate at fixed contrast, yet increases the leading constant measured from each class's own endpoint.

Both proofs use [one normalized pair](Mhd/Frontiers/HallRateInterpolation.lean) with Z,L shared by construction. Common designs embed by repeating X,Y. [Compactness](Mhd/Frontiers/HallRateRegion.lean) applies before projecting out the design, so equality constraints survive projection. [Block margins](Mhd/Frontiers/HallBlockMargin.lean) and [rate limits](Mhd/Frontiers/HallRateLimit.lean) are shared. The contact equations and first-order tests depend on the storage class.

The [moving support](Mhd/Frontiers/HallSplitOptimality.lean) tests four dual weights, feasibility, complementarity and six stationarity equations. Freezing those weights at a candidate excludes every larger penalty. Additional diagonal signs give uniqueness at positive penalty. The affine endpoint supplies an exact instance. [Finite inversion](Mhd/Frontiers/HallSplitInversion.lean) converts a supported positive penalty ε to the physical minimum. Given 0 < Δ − K²ε ≤ 5.37ε² it bounds the relative correction by 103Δ/250.

The [validated continuation](Mhd/Kyp/Hall/Contact/Continuation.lean) proves this signed bound for every real gap `0 < Δ ≤ 1/10000`. Thus the minimum weak rate times √Δ divided by the limiting constant exceeds one by less than `103Δ/250 ≤ 0.0000412`. [Global optimality](Mhd/Kyp/Hall/Contact/Optimal.lean) includes the unique weak design at the maximal penalty and the greatest contrast at that penalty.

The proof divides the six design displacements and the penalty by Δ. [Exact polynomial secants](Mhd/Kyp/Hall/Contact/Term.lean) enclose all pairs in one box. [Kernel checks](Mhd/Kyp/Hall/Contact/Validation.lean) bound the preconditioned center residual by 1/2000 and each defect entry by 1/20. The row sum is at most 7/20. A [contraction](Mhd/Kyp/Hall/Contact/Contraction.lean) supplies a root, and [separate sign checks](Mhd/Kyp/Hall/Contact/DualBounds.lean) validate the moving support. At that root the [fixed endpoint support](Mhd/Kyp/Hall/Contact/Gap.lean) measures the quadratic loss by three squares. This gives the error estimate directly without a branch differentiability hypothesis.

### Common and split witness replay

The [Rust checker](../src/certs/kyp_stein/hall_contrast/kernel.rs) accepts bounded rational designs. Use `verify` for a common design. For example, at contrast 13/25 and rate 22 use `(X,Y,Z,L) = (771,−1007,1523,1021)/2991`. The [Aeneas bridge](Mhd/Bridges/HallContrastAeneasBridge.lean) proves totality for every field combination using the [signed word bounds](Mhd/Bridges/Arithmetic/Word.lean). Acceptance is equivalent to positive denominators, rate at least three and the four strict tests for the supplied design. It gives a strict nearest-neighbor stencil on the live space. Rejection of a single design gives no general infeasibility result.

For common storage the [profile grid](Mhd/Bridges/HallProfileBridge.lean) has a largest subcritical contrast of 113/215. The design `(15063,−19694,29711,20039)/58474` works at every representable contrast through this maximum for all integer rates from 230 through 255. At the maximum, [real designs](Mhd/Frontiers/HallProfileRates.lean) first work at integer rate 226. The [lattice obstruction](Mhd/Frontiers/HallDesignLattice.lean) rules out even weak block tests at 229 for every common denominator through 65535, regardless of numerator width. Increasing the rate preserves a normalized strict design, so 230 is sharp for replay. This gap concerns the encoding at the specified contrast.

For `verify_split`, only the fast X,Y numerators vary independently. The same extracted endpoint arithmetic proves totality and exact strict acceptance. The largest attainable profile contrast is 43/81. At 103/194, the next fraction, even real designs require a rate above 255. At 43/81 the [real minimum](Mhd/Frontiers/HallSplitProfile.lean) lies strictly between 194.49 and 194.491. The leading estimate is below 194.49. The encoded split witness `(X₀,Y₀,X₁,Y₁,Z,L) = (15055,−19894,14654,−19710,29710,19840)/58614` works at 198 and fails at zero contrast. This gives a live-symmetric nearest-neighbor realization where ambient symmetry fails at every rate. Minimality of 198 on the encoding grid is open.

### Longer even cycles

For four channels on 2m sites with m ≥ 3, [live symmetry](Mhd/Kyp/Hall/Locality/CycleSymmetry.lean) forces ambient symmetry for every realization exactly through radius m − 3. At radius m − 2 a two-channel witness has no symmetric extension below radius m. This is a representation gap. It does not compare performance optima.

On a [homogeneous rephased mode](Mhd/Kyp/Hall/Locality/CycleMode.lean), let s be the absolute sine of the frequency and p the real magnetic cross entry of A = λ(U − 6I/5). Weak performance at a positive finite rate forces 1/2 < s²p < 7/10 for arbitrary Hermitian A. Open storage bounds then force 3λs² > 2. A trial offset diagonalizes the affine residual. At the lower endpoint it passes weakly only after the penalty is dropped.

[Eight sites](Mhd/Kyp/Hall/Locality/EightSite.lean) separate the scalar and matrix tests. A radius-two scalar stencil gives −C²Z = 3I/5 on live inputs. Yet no radius-two realization symmetric there passes even the affine inequality. Four velocity differences and two alternating parity vectors give incompatible exchange bounds of 16 and 72/5 directly for variable coefficients. These proofs do not assume a scalar-to-matrix equivalence or establish a general limiting radius.

The [cycle model](Mhd/Kyp/Hall/Model/Cycle.lean) keeps the centered difference, generator, supply and weak penalty in the original site coordinates. Only sites 2 and 3 have modified coefficients. At zero contrast the magnetic term is the negative square of the centered difference. Spatial radius always constrains the actual matrix entries, regardless of the cost of applying a structured matrix.

At zero contrast the [real block reduction](Mhd/Kyp/Hall/Locality/WaveStorage.lean) is exact at each rate for strict performance, live preservation, live symmetry and the open storage window on nonzero live inputs. The [paired bases](Mhd/Kyp/Hall/Locality/RealWaves.lean) rephase velocity using the centered difference, leaving its kernel untouched. The [orthogonal transform](Mhd/Kyp/Hall/Locality/WaveTransform.lean) identifies that kernel with the excluded parity means. Each remaining coordinate needs one real symmetric four-channel block. A physical storage can mix frequencies, but on a single-frequency input its other outputs can only add penalty. Conversely, independent blocks at the same rate assemble to a physical matrix. This equivalence imposes no radius bound.

A [Chebyshev stencil](Mhd/Kyp/Hall/Locality/Stencil.lean) realizes strict admissible storage at zero contrast without a global inverse. Put D = cosh(2πd/m) and r = sin(π/m). Radius 2d suffices if D > 6 and the positive rate satisfies (λr²)² ≥ 25D/(2(D − 6)). The [divided difference](Mhd/Kyp/Hall/Locality/StencilPolynomial.lean) is a polynomial in the negative square of the centered difference. Each recurrence step increases the physical support by at most two sites. In particular, [radius 2⌈79m/200⌉](Mhd/Kyp/Hall/Locality/StencilRate.lean) works at λ = 64/r² for m ≥ 3. Rounding can erase the radius saving on small cycles.

There is a [rate-independent obstruction](Mhd/Kyp/Hall/Locality/SeparatedPulses.lean) at zero contrast. Weak live-symmetric storage requires radius at least 2⌊m/2⌋ − 2⌈m/7⌉. Two separated pulses force equal [translation-averaged magnetic transfer](Mhd/Kyp/Hall/Locality/MagneticTransfer.lean) for their difference and their centered sum. The difference overlaps strongly with the first frequency, where [near-optimal rates force higher transfer](Mhd/Kyp/Hall/Locality/ModeRigidity.lean). Thus for m ≥ 100 and (λr²)² ≤ 47/10 the [necessary radius](Mhd/Kyp/Hall/Locality/RadiusBounds.lean) rises to 2⌊m/2⌋ − 2⌈19m/200⌉. This is 81% of the half-length up to rounding, even with site-dependent coefficients and no storage window.

The [price of locality](Mhd/Kyp/Hall/Locality/RadiusCost.lean) is already positive at the rounded stencil radius. For m ≥ 2000 the strict dense infimum is below 0.22m² and the local weak infimum is at least 0.23m². Both local classes are feasible. These bounds leave the optimal rate at that radius open.

For m ≥ 3 and any fixed real contrast, [strict recovery](Mhd/Kyp/Hall/Locality/DefectFrontier.lean) keeps the same radius at every rate above a positive weak live-symmetric rate. It retains preservation when required. [Weak and strict positive rate sets](Mhd/Kyp/Hall/Locality/DefectFrontierAttainment.lean) are then respectively closed and open upper rays with a shared endpoint. This holds separately for each class. Equality of the two classes' endpoints at nonzero contrast remains open.

At fixed m ≥ 3 and radius, the [feasible contrasts](Mhd/Kyp/Hall/Locality/DefectFrontierContinuity.lean) form an open set. The minimum positive rate varies continuously there and diverges along feasible contrasts tending to any excluded contrast. The proof controls two finite observations of each storage action, since the generator depends affinely on contrast.

More precisely, a local live-symmetric strict trial at positive rate q and contrast c has a [relative margin](Mhd/Kyp/Hall/Locality/DefectFrontierLipschitzMargin.lean) ε > 0. This means its performance dominates ε(2‖x‖₂² + ‖G₀x‖₂² + ‖G₁x‖₂²) on live inputs. At every excluded contrast d one has ε < 4q|d−c|. At fixed m ≥ 3 and radius, [interpolation](Mhd/Kyp/Hall/Locality/DefectFrontierLipschitzMix.lean) gives a [Lipschitz constant](Mhd/Kyp/Hall/Locality/DefectFrontierLipschitz.lean) of 4q²/ε for the minimum rate throughout the closed interval of radius ε/(8q) about c, within the trial's class.

At zero contrast, the [minimum physical radius](Mhd/Kyp/Hall/Locality/SampledRadius.lean) over all positive rates is determined to within two sites. Let d be the least degree of a real polynomial equal to one at one and of absolute value below 1/6 on the distinct live cosine nodes cos(2πk/m), 1 ≤ k ≤ ⌊m/2⌋. For m ≥ 3 both minima are attained and satisfy 2d−2 ≤ R_weak = R_strict ≤ 2d. A [finite test for degree d](Mhd/Kyp/Hall/Locality/SampledScalar.lean) checks whether the sum of the absolute Lagrange weights for evaluation at one exceeds six on every subset of d+1 nodes.

An [exact physical test](Mhd/Kyp/Hall/Locality/PhysicalAffine.lean) for feasibility at some positive rate uses four real polynomials in y = sin²(πj/m). The entries p,w cost twice their degree in physical sites. Nonzero u,v cost twice their degree plus one. At every live sample, [two symmetric matrices of order two](Mhd/Kyp/Hall/Locality/PhysicalAffineMode.lean) must be positive definite. A passing design gives [an explicit stencil](Mhd/Kyp/Hall/Locality/PhysicalAffineStencil.lean) at every sufficiently large rate.

For a [prescribed positive rate](Mhd/Kyp/Hall/Locality/PhysicalBudget.lean) λ, the same four polynomials parameterize the rate-scaled entries. On each live sample the two forms must each pay for one squared linear functional with budget 4λ²/15. These are [closed tests](Mhd/Kyp/Hall/Locality/PhysicalBudgetMode.lean) for weak live-symmetric storage and open tests for strict admissible storage. Their lifts are affine in the polynomial coefficients and λ².

At a feasible radius, [minimizing the peak](Mhd/Kyp/Hall/Locality/PhysicalBudgetMinimum.lean) across both blocks and all samples gives exactly 4ρ²/15 for the minimum weak rate ρ. A design is [fundable](Mhd/Kyp/Hall/Locality/PhysicalBudgetPrice.lean) if each block admits some positive budget. This condition has a finite test even for singular forms. A fundable design attains the minimum. Designs passing the strict rate-free test have the same infimum. Interpolating on the distinct live samples shows that [radius 2⌊m/2⌋−1](Mhd/Kyp/Hall/Locality/PhysicalBudgetSaturation.lean) already realizes both unrestricted rate sets for m ≥ 3.

The [four adjoint columns](Mhd/Kyp/Hall/Locality/PhysicalAdjointMoments.lean) pair two positive semidefinite multipliers per sample with the rate-free tests. Factor out 4y and compare those columns to [complementary polynomials](Mhd/Kyp/Hall/Locality/PhysicalAdjointComplement.lean) with exact cancellation. For the absolute residuals in u,p,w,v order, the [weights](Mhd/Kyp/Hall/Locality/PhysicalAdjointEnvelope.lean) are 9/5, 14/5, 14/5−y and 7/5. At radius zero omit u and v. A positive total trace and a [nonpositive sum of the constant and weighted error](Mhd/Kyp/Hall/Locality/PhysicalAdjoint.lean) exclude every positive rate at this radius for zero contrast and m ≥ 3. Strict negativity excludes even a closed affine design. Equality alone does not establish closed feasibility.

The [Rust charge](../src/certs/kyp_stein/hall_residual.rs) takes four u64 residual bounds in units of 1/S and a u32 lower endpoint for y in units of 1/(2³²−1). [Extracted arithmetic](Mhd/Bridges/HallResidualArithmetic.lean) proves the exact u128 numerator. The [radius bridge](Mhd/Bridges/HallResidual.lean) requires valid enclosures, PSD multipliers of positive total trace and exact cancelling reference columns. A mathematical sum of up to 2²⁶ charges fits in u128. At [m = 4](Mhd/Bridges/HallResidualExample.lean) the charges exhaust the budget at radius two. A strict design at three fixes both minima and invalidates reuse of the same moment evidence there.

The [exact alternative](Mhd/Kyp/Hall/Locality/PhysicalAlternative.lean) is complete. For m ≥ 2 the [maximum common margin](Mhd/Kyp/Hall/Locality/PhysicalMargin.lean) against diag(1,y) equals the minimum exact dual constant at unit normalized trace. Both are attained. At m = 19 and radius twelve [zero constant with positive definite multipliers](Mhd/Kyp/Hall/Locality/PhysicalMarginExample.lean) coexists with closed infeasibility. Only a zero optimum identifies the boundary.

Every cancelling tuple has a [unique complementary representation](Mhd/Kyp/Hall/Locality/PhysicalComplementComplete.lean). With normalized trace one, maximize the [score](Mhd/Kyp/Hall/Locality/PhysicalMarginScore.lean) s = (u+2p+2w−v)(0) of the four complementary polynomials subject to the local scaled block tests. The best margin is 1/5−3s/10 at that maximum. Strict feasibility means s < 2/3 and closed feasibility means s ≤ 2/3.

The [local gauge](Mhd/Kyp/Hall/Locality/PhysicalGaugeLocal.lean) is the least normalized trace of a PSD completion at one node. These costs [add independently](Mhd/Kyp/Hall/Locality/PhysicalGauge.lean). A [radius lies below both minima](Mhd/Kyp/Hall/Locality/PhysicalGaugeRadius.lean) at zero contrast for m ≥ 3 exactly when four complementary polynomials with total gauge ≤ 1 achieve score ≥ 2/3. A checker can supply any completions within budget. The [local counterexamples](Mhd/Kyp/Hall/Locality/PhysicalGaugeLocalExample.lean) rule out symmetry under sign reversal and a restriction to rank at most one in each block.

All three positions in the radius bracket occur. On [12 and 16 sites](Mhd/Kyp/Hall/Locality/PhysicalExamples.lean) d = 3 gives minimum radii four and five respectively. On [22 sites](Mhd/Kyp/Hall/Locality/PhysicalOddEleven.lean) d = 4 gives radius eight. In general, [radius below 2d](Mhd/Kyp/Hall/Locality/PhysicalOdd.lean) forces every degree d signed rule to have absolute mass strictly above six even after weighting each term by 1−2y/55. Conversely [error at most 1/7](Mhd/Kyp/Hall/Locality/PhysicalExamplesBounds.lean) suffices at 2d−1 for positive d.

At m = 19, [integer complementary data](Mhd/Kyp/Hall/Locality/PhysicalShortcutRadius.lean) exclude even closed affine feasibility at radius twelve. A [rounded four-polynomial trial](Mhd/Kyp/Hall/Locality/PhysicalShortcutPrimal.lean) passes at thirteen. The strict scalar degree is seven and both physical minima are thirteen. [Every passing design](Mhd/Kyp/Hall/Locality/PhysicalShortcutNineteen.lean) defeats the equal-block restriction u = p/2, v = −p/2. At odd radius 2d+1 a block swap on the whole grid is representable precisely when ⌊m/2⌋ ≤ d+1 or the degree d coefficient of u−p−v vanishes.

An [alternative certificate](Mhd/Kyp/Hall/Locality/SampledCertificate.lean) for m = 2n uses two cosine sums of degrees at most d and n − d, each normalized to one at angle zero. The first must have absolute error below 1/6 at the nonzero samples. The second must have total absolute mass at most six there, counting reflected pairs twice and the Nyquist point once. Alternating signs cancel every frequency below n, so the second sum excludes all smaller degrees. Integer coefficients and valid absolute sample enclosures suffice.

For real coefficients the paired test is [also necessary](Mhd/Kyp/Hall/Locality/SampledComplement.lean) for 1 ≤ d ≤ n. On [either grid parity](Mhd/Kyp/Hall/Locality/SampledComplementGrid.lean), the full rule uses minus the highest cosine, counting reflected samples twice and an unpaired sample once. At m odd this gives 2(−1)^(j+1) cos(πj/m) for 1 ≤ j ≤ ⌊m/2⌋. [Two telescoping sums](Mhd/Kyp/Hall/Locality/SampledOddMass.lean) give its absolute mass and the first moment of that mass in the squared frequency. Every positive-degree [minimum-mass rule](Mhd/Kyp/Hall/Locality/SampledComplementFirst.lean) gives the first node signed weight strictly above one.

On power-of-two grids [`checkFFT`](Mhd/Kyp/Hall/Locality/SampledFFT.lean) computes the enclosures from the two signed integer arrays. It checks the support lengths and positive normalizations, then uses a shared [fixed-point transform](Mhd/Certificates/FFT/Transform.lean). Acceptance proves the exact least degree and limiting bracket. Rejection can mean insufficient precision. A [kernel example](Mhd/Kyp/Hall/Locality/SampledFFTExample.lean) proves degree three at eight samples.

Adding [h degrees](Mhd/Kyp/Hall/Locality/SampledBoostScalar.lean) for m ≥ 3 can reduce the tolerance by a factor of at least 1 + 18(h/m)². The Chebyshev multiplier stays bounded on the live cosine interval and grows at the missing constant sample.

For the upper bound [arbitrary sampled polynomials lift](Mhd/Kyp/Hall/Locality/SampledConstruction.lean) to physical stencils. For the lower bound [summing two phases](Mhd/Kyp/Hall/Locality/SampledTransfer.lean) produces a cosine polynomial of degree at most ⌊R/2⌋, even with site-dependent coefficients. Multiplying by the squared frequency adds one degree. [Signed moment rules](Mhd/Kyp/Hall/Locality/SampledDual.lean) then bound the rate in terms of the excess of their mass over six.

There is a [limiting radius fraction](Mhd/Kyp/Hall/Locality/SampledLimit.lean) α. At every m ≥ 3,
`αm−3 ≤ R_weak = R_strict ≤ αm+2`.
The [sampled degree at one size](Mhd/Kyp/Hall/Locality/SampledFraction.lean) bounds α between (2d−2)/m and (2d+1)/m. To compare two sizes, [lift to a common multiple](Mhd/Kyp/Hall/Locality/SampledDilation.lean) with a Dirichlet window, then fold back with nonnegative Fejér weights. The error tolerance survives both operations. Thus for [each β > α](Mhd/Kyp/Hall/Locality/SampledThreshold.lean) a single coefficient C > 0 gives strict storage at rate Cm² and radius at most βm for every sufficiently large m. For β < α even weak live-symmetric storage at any finite rate is eventually impossible at that radius.

For every strict tolerance 0 < η ≤ 1 let B(η) be the [limiting twice-degree per sample](Mhd/Kyp/Hall/Locality/SampledBandwidth.lean). A complementary Fejér kernel and a truncated Fourier sum give (1−η)/(1+η) ≤ B(η) ≤ 1/(1+η). With B(0) = 1 by extension, B is a [continuous strictly decreasing bijection](Mhd/Kyp/Hall/Locality/SampledContinuity.lean) of [0,1] onto itself, with 9|B(η)−B(ξ)|³ ≤ 22|η−ξ|. The Hall fraction is B(1/6).

The [reciprocal bandwidths](Mhd/Kyp/Hall/Locality/SampledResonance.lean) have exact values. For integers q ≥ 2 and n ≥ 1, degree n on 2qn samples gives error 1/(1+2n tan(π/(2q)) tan(π/(2qn))). The [trial](Mhd/Kyp/Hall/Locality/SampledResonanceKernel.lean) alternates at indices 1, q, 2q, …, nq. At tolerance η = 1/(1+(π/q)tan(π/(2q))) the strict least degree is n and B(η) = 1/q. Squeezing between consecutive reciprocal bandwidths gives the [endpoint law](Mhd/Kyp/Hall/Locality/SampledResonanceEndpoint.lean) B(η)/√(1−η) → √2/π as η increases to one.

For m tending to infinity, [Chebyshev composition](Mhd/Kyp/Hall/Locality/SampledResonanceSparse.lean) gives (1−E)/(2d/m)² → π²/2 for the optimal error E whenever d is eventually positive and 2d/m tends to zero. In particular m²(1−E) → 2π²d² at every fixed degree, including zero.

At the [optimal uniform error](Mhd/Kyp/Hall/Locality/SampledInverse.lean) E for degree d ≤ ⌊m/2⌋, the inverse bracket tightens to 2d/m ≤ B(E) ≤ (2d+1)/m. With at least one live node the strict test fails at E and passes at every larger tolerance. For m < 2 every tolerance passes. Along any sequence with m tending to infinity and 2d/m tending to B(η), the optimal error tends to η. For η > 0 the minimum signed mass tends to 1/η. In particular the critical mass tends to six even without a storage witness.

As η decreases to zero, [(1−B(η))/η](Mhd/Kyp/Hall/Locality/SampledDenseLimit.lean) tends to a positive slope L. The proof compares [minimum absolute means](Mhd/Kyp/Hall/Locality/SampledMeanMass.lean) of normalized cosine polynomials of the same degree on [unrelated grids](Mhd/Kyp/Hall/Locality/SampledResample.lean). For 0 < d < ⌊m/2⌋, put b = 2d/m and A = 1+1/E. The [finite bounds](Mhd/Kyp/Hall/Locality/SampledDenseFinite.lean) are b(1−b−1/m)A ≤ L ≤ (1−b)A/b. If b tends to one and m−2d tends to infinity, (1−b)/E tends to L.

On 2n samples at degree n−r with [fixed positive gap](Mhd/Kyp/Hall/Locality/SampledDenseGap.lean) r, the ratio (r/n)/E converges to Cᵣ. The [slope is both the limit and infimum](Mhd/Kyp/Hall/Locality/SampledDenseInfimum.lean) of these costs as r ranges over positive integers, with (1−1/(2r))Cᵣ ≤ L ≤ Cᵣ. [Third-harmonic cancellation](Mhd/Kyp/Hall/Locality/SampledDenseDual.lean) and a [linear trial](Mhd/Kyp/Hall/Locality/SampledDenseTrial.lean) give [12/11 ≤ L ≤ 39/20](Mhd/Kyp/Hall/Locality/SampledDenseBounds.lean). At r = 1 the exact error 1/(2n−1) gives C₁ = 2, so the growing-gap law cannot cover every fixed gap.

The [optimal sampled margin](Mhd/Kyp/Hall/Locality/SampledPrice.lean) also prices a given physical radius. Write X(d) = (λ sin²(π/m))²(1−6E), with E the best error at degree d. At zero contrast and m ≥ 3, weak live-symmetric storage requires 64X(⌊R/2⌋+1) > 25. At m ≥ 9 and 2d/m ≥ 5/7 for d = ⌊R/2⌋+1, the [first live weight bound](Mhd/Kyp/Hall/Locality/SampledFirstWeight.lean) strengthens this to 32X(d) > 15. For positive λ, 2X(⌊R/2⌋) ≥ 25 suffices for strict admissible storage at radius R.

As m grows, if R/m tends to B(η) and λ/m² tends to C > 0, [both costs converge](Mhd/Kyp/Hall/Locality/SampledPriceLimit.lean) to (Cπ²)²(1−6η). Below 15/32 weak feasibility eventually fails. Above 25/2 strict feasibility eventually holds. For 0 ≤ η < 1/6 this bounds the required coefficient within a factor of √(80/3). The dependence of the margin on excess bandwidth near B(1/6) remains open.

For D the first strict degree at tolerance 1/6, [critical margin tests](Mhd/Kyp/Hall/Locality/SampledExchange.lean) compare 1−6E at degree D+h ≤ ⌊m/2⌋ to bounds on 1−6η as a function of B(η)−B(1/6), for 0 ≤ η ≤ 1/6. Evaluate a continuous nondecreasing upper bound vanishing at zero at (2h+3)/m and a lower bound at (2h−1)/m. Each law is equivalent to the corresponding uniform tests eventually along any sequence of grids tending to infinity, even after skipping h below a sublinear threshold and allowing vanishing nonnegative error. At h = 0 an uncorrected linear upper bound always fails.

[One-sided local linear estimates](Mhd/Kyp/Hall/Locality/SampledExchangePrice.lean) give independent price bounds. If the upper slope L applies through (2h+3)/m and ⌊R/2⌋+1 = D+h ≤ ⌊m/2⌋, weak live-symmetric storage at zero contrast requires 25m⁵ < 64λ²π⁴L(2h+3) for m ≥ 3. The linear law itself remains open.

[Independent multipliers](Mhd/Kyp/Hall/Locality/SampledMultiplier.lean) improve Eₘ(d) by a factor of at least cosh(2h arsinh(tan(π/m))) at degree d+h for m ≥ 3. The resulting [strict rate](Mhd/Kyp/Hall/Locality/SampledMultiplierRate.lean) at zero contrast and radius ≥ 2(D+h) is asymptotic to 5m³/(2π³h) for fixed h > 0.

There is a [limit to this argument](Mhd/Kyp/Hall/Locality/SampledMultiplierBarrier.lean). As 2D/m → α and b = 2h/m → 0 through positive offsets, multiplying optimal masses gives an improvement of (3π² + o(1))b². A linear gain would require information beyond this product bound. The [quartic remainder](Mhd/Kyp/Hall/Locality/SampledMultiplierQuartic.lean) controls the small multiplier at b near zero, leaving the slope at α open.

At zero contrast a [finite rate obstruction](Mhd/Kyp/Hall/Locality/SampledEndpoint.lean) controls how close the signed mass can come to six. Set N = ⌊R/2⌋ + 2. Every rule of degree N − 1 reproducing evaluation at one has mass M satisfying 75N⁴ ≤ 16λ²(M + 1)(M − 6) under weak performance and live symmetry at radius R. The [Fejér test](Mhd/Kyp/Hall/Locality/SampledConcentration.lean) forces low-frequency mass, where the transfer cost is high. Consequently λ/m² diverges along positive feasible rates if there are such rules with mass tending to six.

At zero contrast and m ≥ 3, fix the physical radius R. If the weak live-symmetric positive rate set is nonempty, it is a [closed upper ray](Mhd/Kyp/Hall/Locality/LocalIntervals.lean) with minimum ρ. The strict set at R is then exactly (ρ, ∞). The weak set alone need not be assumed to have a preserving witness. [Translation averaging](Mhd/Kyp/Hall/Locality/LiveAverage.lean) supplies one without changing the radius or rate. For [attainment](Mhd/Kyp/Hall/Locality/LocalAttainment.lean) it suffices to bound the action on live inputs. The ambient storage can be unbounded on the complementary subspace.

Under these hypotheses a positive weak live-symmetric rate λ at R gives [strict admissible storage](Mhd/Kyp/Hall/Locality/PhysicalRecovery.lean) at every L > λ at R itself. After [reflection and parity averaging](Mhd/Kyp/Hall/Locality/PhysicalProjection.lean), the four retained couplings act [exactly on each wave](Mhd/Kyp/Hall/Locality/PhysicalAction.lean). A single [on-site correction](Mhd/Kyp/Hall/Locality/PhysicalPerturbation.lean) works for all live modes at 2λ. [Mixing the two matrices](Mhd/Kyp/Hall/Locality/LocalMix.lean) uses the same [squared-rate budget](Mhd/Kyp/Hall/Locality/RateMix.lean) as the modal argument. A positive share of the strict trial suffices however small L − λ is.

The [critical fraction is excluded](Mhd/Kyp/Hall/Locality/SampledOpen.lean) at quadratic rate scale. At zero contrast, along any sequence with m tending to infinity and R/m tending to α, weak live-symmetric performance forces |λ|/m² to diverge. In fact every fixed bound on |λ|/m² gives a [uniform radius gap](Mhd/Kyp/Hall/Locality/SampledCritical.lean) of δm − 5 above αm for some δ > 0.

The proof uses finite grids. A bounded rate coefficient gives a uniform [sampled margin](Mhd/Kyp/Hall/Locality/SampledMargin.lean). A [bounded sine companion](Mhd/Kyp/Hall/Locality/SampledQuadrature.lean) shifts the highest frequencies inward. [Averaging the shifts](Mhd/Kyp/Hall/Locality/SampledShift.lean) over r dyadic scales bounds the sine multiplier by 9/r. This [reduces the degree](Mhd/Kyp/Hall/Locality/SampledTrim.lean) by h at a cost of at most 36/r in sampled tolerance for m/4 ≤ d ≤ 15m/32 and positive integers h,r with 128·2^r·h ≤ m.

The [finite cost of approaching α](Mhd/Kyp/Hall/Locality/SampledLog.lean) can be expressed using b = R + 5 − αm. For weak live-symmetric storage at zero contrast and m ≥ 3, b is positive and log(m/(64b)) ≤ (216001 + 216000(λ/m²)²) log 2. Within any fixed number of sites above the minimum strict radius or below it, (λ/m²)² is eventually at least log(m)/432000. These constants are conservative.

Conversely, at zero contrast the [extra-degree construction](Mhd/Kyp/Hall/Locality/SampledBoost.lean) gives strict admissible storage at radius 2(d+h), where d is the least passing degree. For 1 ≤ h ≤ m/6 every rate at least m³/(8h) works. For 1 ≤ h ≤ m/2 the rate m³/(4h) works. In particular 0 < δ ≤ 1/3 and δm ≥ 8 suffice for rate m²/(2δ) at radius at most (α+δ)m.

At every real contrast, [weak performance and live symmetry](Mhd/Kyp/Hall/Locality/ModeRate.lean) force 147m⁴ < 32λ²π⁴ on 2m sites for m ≥ 3. The [odd-site cosine](Mhd/Kyp/Hall/Locality/DarkWave.lean) has zero centered difference at both modified sites. Mixing its first magnetic channel with the last velocity channel lets the [square penalty](Mhd/Kyp/Hall/Model/ApproximateRotation.lean) control the residuals. This lower bound uses neither a radius restriction nor a storage norm bound.

This coefficient is [asymptotically sharp](Mhd/Kyp/Hall/Locality/SharpRate.lean). Write r = sin(π/m) and h = r². The [weighted mode test](Mhd/Kyp/Hall/Locality/ModeRate.lean) gives 147(7 − h) ≤ 8(28 + 3h)(λh)². At zero contrast the [trial rate](Mhd/Kyp/Hall/Locality/RateLimit.lean) √((147/32)(1 + 3r))/r² admits [strict performance](Mhd/Kyp/Hall/Locality/Construction.lean), preservation of live inputs, live symmetry and the open storage window I/2 < U < 2I on nonzero live inputs. The proof combines the [Fourier gap](Mhd/Kyp/Hall/Locality/Poincare.lean) with a [constrained inverse](Mhd/Kyp/Hall/Locality/Poisson.lean). The matrix acts by four global solves and centered differences, with no local radius claim.

In fact, the two [rate sets](Mhd/Kyp/Hall/Locality/RateClassification.lean) have exactly the same positive threshold ρ at every m ≥ 3. Weak live-symmetric performance with free contrast gives [ρ, ∞). At ρ a zero-contrast witness preserves live inputs and satisfies the open storage window. Strict admissible performance at zero contrast gives (ρ, ∞). Even without a storage window, no strict live-symmetric witness at any contrast attains ρ.

Both tests reduce to [one real four-channel block](Mhd/Kyp/Hall/Locality/Fundamental.lean) at r = sin(π/m). [Compression](Mhd/Kyp/Hall/Locality/DarkCompression.lean) onto the unaffected wave works at every contrast. A [sign average](Mhd/Kyp/Hall/Locality/ModeRecovery.lean) restores the storage window, and [mixing at a larger rate](Mhd/Kyp/Hall/Locality/ModeRecoveryMix.lean) restores strictness. Every higher squared frequency is at least 2r², enough for a strict trial at the threshold. [Compactness](Mhd/Kyp/Hall/Locality/ModeClosure.lean) is needed only in the four-channel problem.

The [scalar test](Mhd/Kyp/Hall/Locality/FirstMode.lean) for weak feasibility uses just four real storage entries, 01, 02, 13 and 23. Check both diagonals and the determinant of each of two order-two blocks. This includes singular blocks at the threshold. On [twelve sites](Mhd/Kyp/Hall/Locality/TwelveRate.lean), r = 1/2. A rational harmonic obstruction and a rational storage realization give 8.328267938548395938803412572795 < ρ < 8.328267938548395938803412572796.

There is also an [exact scalar quartic test](Mhd/Kyp/Hall/Locality/QuarticRate.lean). Put s = sin(π/m) and g = 32(λs²)²/147. For m ≥ 3 and λ > 0, the [frequency quartic](Mhd/Kyp/Hall/Locality/Envelope.lean) P(s,t,g) is nonnegative for every real t exactly at weak live-symmetric feasibility with free contrast. Strict positivity everywhere characterizes strict admissible feasibility at zero contrast. At the common threshold, P and its derivative in t vanish at a unique harmonic satisfying g > 4/(4+s²) and t > −s/2+s/(7g).

[Completing a square](Mhd/Kyp/Hall/Locality/Envelope.lean) eliminates the last harmonic coordinate. Above the balanced budget a [quartic difference identity](Mhd/Kyp/Hall/Locality/EnvelopeBranch.lean) forces a unique global minimum with st < 1. [Compactness](Mhd/Kyp/Hall/Locality/EnvelopeMinimum.lean) places a double root at or below every passing budget. At that root, [balancing the complementary diagonals](Mhd/Kyp/Hall/Locality/ContactAlgebra.lean) gives two positive margins. The [rational lift](Mhd/Kyp/Hall/Locality/ContactLift.lean) supplies a physical feasibility certificate through the four-entry test.

The [modal threshold](Mhd/Kyp/Hall/Locality/ModalContact.lean) exists at every real spatial frequency 0 < s ≤ 1. The minimizing harmonic is unique. Optimal storage is not unique. At contact a [sum of two evaluations and two squares](Mhd/Kyp/Hall/Locality/ContactCost.lean) vanishes. This fixes three of the four entries as affine functions of entry 23. The [complete set of four-entry solutions](Mhd/Kyp/Hall/Locality/ContactInterval.lean) is a closed segment of positive length. At either end one complementary diagonal vanishes and the other stays positive.

For m ≥ 7 the [seventh-order expansion](Mhd/Kyp/Hall/Locality/PhysicalExpansion.lean) sharpens this result. With x = π/m the normalized threshold ρ/√(147/32) differs by at most x⁸/10 from
`1/x² + 5/24 + 9977x²/94080 + 25√21 x³/10976 − 78541x⁴/9483264 − 425√21 x⁵/230496 + 59342519x⁶/7586611200 + 19455√21 x⁷/17210368`.
A [fourth-order trial harmonic](Mhd/Kyp/Hall/Locality/JetCertificate.lean) bounds the normalized squared rate through degree nine on the entire frequency range 0 < s ≤ 1. A [square completion](Mhd/Kyp/Hall/Locality/EnvelopeJet.lean) absorbs the slope error at this approximate critical point. The [angle conversion](Mhd/Kyp/Hall/Locality/AngleBound.lean) uses an explicit sine remainder.

At contact the [full symmetric modal family](Mhd/Kyp/Hall/Locality/ContactFull.lean) has three parameters and a single order-two positive semidefinite test. The four-entry segment sets two of the parameters to zero. The [least and greatest witnesses](Mhd/Kyp/Hall/Locality/ContactFullExtrema.lean) in Loewner order have zero performance on every vector. Their quadratic forms agree exactly on the two-dimensional harmonic plane. These are single-mode results. Couplings between repeated modes are outside this classification.

The [finite correction](Mhd/Kyp/Hall/Locality/RateCorrection.lean) applies to both positive rate infima and every intermediate rate set. For x = π/m and m ≥ 4, divide the infimum by √(147/32) and subtract
`1/x² + 5/24 + 9977x²/94080 + 25√21 x³/10976`.
The remainder lies in [−x⁴/4, 17x⁴/16]. The positive cubic coefficient rules out an expansion in even powers alone through this order.

For the lower bound a [moving rotation](Mhd/Kyp/Hall/Locality/HarmonicRate.lean) on the surviving mode leaves errors only in the two penalized channels. For the upper bound a single [modal budget](Mhd/Kyp/Hall/Locality/ModalTrial.lean) works at every frequency from r through one, with a separate real block for each frequency. The [two positive blocks](Mhd/Kyp/Hall/Locality/ModalBlocks.lean) certify the residual after the change of variable s/√21. The [inverse gap estimate](Mhd/Kyp/Hall/Locality/GapExpansion.lean) converts the enclosure in r into the formula in x.

A separate [real two-block KYP theorem](Mhd/Kyp/Hall/Locality/Dual.lean) handles arbitrary finite rectangular maps and diagonal costs. For states Ax and Dy and velocities Cy and Bx, test Bx = ωDy and Cy = −ωAx at all real ω, together with Ax = Dy = 0 at infinity. Strictly positive cost on all nonzero test pairs is equivalent to a common rectangular storage S making the cost plus (Ax)ᵀS(Bx)+(Cy)ᵀS(Dy) positive definite. The proof separates a compact convex hull of unit tests and diagonalizes a [symmetric map on the state span](Mhd/Kyp/Hall/Locality/DualSpectrum.lean).

[Nonnegative tests](Mhd/Kyp/Hall/Locality/DualWeak.lean) characterize strict storage after every positive diagonal regularization. Exact weak storage follows if every nonzero storage variation is negative somewhere. With [surjective maps](Mhd/Kyp/Hall/Locality/DualExample.lean), all harmonic costs can vanish while no weak storage exists. In the example the strict regularized problem requires 2ε S > 1−ε², so the witness diverges as ε decreases to zero.

The [open storage bounds](Mhd/Kyp/Hall/Locality/AutomaticWindow.lean) follow from weak performance and live symmetry at any real contrast and rate. Every eigenvalue b of the compression to the live subspace satisfies (b − 6/5)² ≤ 28/75. The generator is live and skew, so its term vanishes on a compressed eigenvector. Leakage out of the subspace can only increase the square penalty. The [Rayleigh bounds](Mhd/Kyp/Hall/Locality/RayleighWindow.lean) therefore apply to the original storage on all nonzero live inputs. Admissibility still requires preservation.

Live symmetry is essential. [Without that requirement](Mhd/Kyp/Hall/Locality/NoSymmetry.lean) and with no storage window, the homogeneous strict performance test alone admits every positive rate. The counterexample changes only the two unpenalized rows relative to 6I/5.

The infimum of positive rates divided by m² tends to √(147/32)/π² both for the strict admissible homogeneous class and for weak live-symmetric storage with contrast chosen freely at every size. The homogeneous upper bounds leave feasibility at a prescribed nonzero contrast open.

The [rank-one budget](Mhd/Certificates/RankOneBudget.lean) compares a squared linear functional with a two-variable quadratic form. At positive budget its division-free inequalities are equivalent to a lifted affine three-variable test. If some positive budget works, the maximum of the two diagonal ratios and the determinant ratio gives the exact weak threshold. [Singular examples](Mhd/Certificates/RankOneBudgetTests.lean) show why the diagonal ratios matter.

[Signed moments](Mhd/Certificates/Polynomial/SignedMoments.lean) reproduce polynomial evaluation at one from finitely many samples. A matching primal polynomial and dual mass certify the exact optimum. The [sixteen-site samples](Mhd/Kyp/Hall/Locality/SixteenSamples.lean) give quadratic error (3 + 4√2)/23 and cubic error 1/7. Three is the least degree giving strict error below 1/6. The radius-four scalar symbol satisfies the magnetic inequalities on all fourteen live modes.

[One-node exchange](Mhd/Certificates/Polynomial/LagrangeExchange.lean) minimizes weighted Lagrange mass on a grid of distinct real nodes avoiding one. A violating sample gives a strict descent pivot. Every local minimum under single swaps is global, and every finite grid admits a terminating path from any nonempty support. A degree-d moment rule compresses to d+1 of its original nodes without increasing weighted mass. For nodes below one, the [same extremal profile](Mhd/Certificates/Polynomial/ExteriorEnvelope.lean) maximizes every absolute derivative at every point at or above the largest node.

On d+r+1 distinct nodes different from one, [every degree d rule](Mhd/Certificates/Polynomial/ComplementRule.lean) factors uniquely as the full rule times a polynomial of degree at most r normalized at one. For nonnegative sample caps, [weighted minimization](Mhd/Certificates/Polynomial/ComplementOptimum.lean) admits a multiplier vanishing at exactly r nodes. Signed contacts determine the unique extremal polynomial even when some caps are zero.

For [products of n nontrivial alphabets](Mhd/Certificates/Polynomial/Product.lean), let each term of a finite sum depend on at most k coordinates. To equal one at a chosen point with strict absolute error below η elsewhere, it is necessary and sufficient that a degree ≤ k polynomial equal one at one with the same error bound at 0, −1, …, 1−n. Average on Hamming shells of a binary subgrid in one direction and evaluate on the number of changes in the other.

At η = 1/6 and n ≥ 1 the [interaction bounds](Mhd/Certificates/Polynomial/ProductBounds.lean) require 5n < 12k² and suffice when 5(n−1) < 2k². More generally, for values in [0,1], at most k² pairwise disjoint blocks can individually change a value from one to zero. Interaction order counts coordinates in each term, independently of their spatial separation.

For a finite family of blocks with nontrivial alphabets and separate interaction budgets, [the exact error for a pattern of changed blocks](Mhd/Certificates/Polynomial/Tensor.lean) is the product of their individual optimal errors. One product function attains the bounds for all possible patterns. The lower bound allows arbitrary coupling between blocks. For identical positive block sizes and budgets, requiring suppression when at least r blocks change gives error Eʳ, where E is the single-block optimum and r does not exceed the block count.

[Selected shells of a binary subgrid](Mhd/Certificates/Polynomial/TensorSupport.lean) suffice to test existence under downward-closed pattern caps. Use minimum-mass supports, keeping all nonzero shells when the budget covers a block. The realizing function may change when extending the caps to the whole grid. On nontrivial alphabets, if each nonempty block of size n has budget n−1, its [optimal error](Mhd/Certificates/Polynomial/TensorBinomial.lean) is 1/(2ⁿ−1). When every block is nonempty, imposing the sharp product cap only where all blocks change gives global uniqueness.

On the [cosine grid](Mhd/Kyp/Hall/Locality/CosineExchange.lean), strict scalar error below 1/6 is equivalent to mass above six on every d+1 subset. At or above the sample count a normalized polynomial can vanish on the entire grid. The proofs use real arithmetic. They give no polynomial bound on the number of pivots and make no matrix sufficiency claim.

For [sixteen-site matrix storage](Mhd/Kyp/Hall/Locality/SixteenSite.lean) at zero contrast, the same quadratic dual cancels the exchange of every radius-four stencil, including variable coefficients. The channel bounds contradict this cancellation. Live symmetry and weak finite performance therefore require radius at least five. The [cubic construction](Mhd/Kyp/Hall/Locality/PhysicalExamples.lean) attains five.

On [eighteen sites](Mhd/Kyp/Hall/Locality/DefectResonance.lean) an algebraic contrast strictly between 1.0209803 and 1.0209804 excludes even dense live-symmetric storage. Two explicit live states rotate into each other under the defect generator. A positive weighted sum cancels the storage terms and has strictly negative supply. This rules out both affine and weak finite performance at that contrast, without a radius or storage norm bound. The isolating interval locates the contrast. It does not assert exclusion throughout the interval.

At a fixed rate budget L > 0, the [excluded band](Mhd/Kyp/Hall/Locality/ResonanceBand.lean) has half-width 3.7/L about that same resonance, restricted to contrasts c ≥ 1. The [deformed tests](Mhd/Kyp/Hall/Locality/ResonanceRate.lean) keep the unpenalized rotation equations exact. They give |λ| |c − c★| > 3.7 even if each contrast gets its own storage. In particular |λ| > 176 at c = 1. A [single storage](Mhd/Kyp/Hall/Locality/CommonStorage.lean) cannot work on opposite sides of the resonance at any two nonnegative rates. These are necessary conditions for weak performance under live symmetry.

## Checkpoint admission

[Checkpoint](Mhd/Restart/Checkpoint.lean) verifies the [extracted word
checks](Mhd/Generated/Checkpoint.lean) used by the model-bound v1 reader.
The division test is equivalent to an unbounded natural-number size
check even if the corresponding machine multiplication would overflow.
The binary64 tests cover nonfinite encodings, either zero at the periodic
pressure anchor, and nonnegative limits. Integer counts in units of
2⁻¹⁰⁷⁴ increase strictly with magnitude through exponent transitions.

The [audit](Mhd/Restart/CheckpointAudit.lean) covers the size and scalar
decisions. It assumes the supplied stride and header layout. Byte assembly,
model identity, checksum, native divergence measurement, field traversal
and state installation remain Rust responsibilities.

### Coupled pressure gauge

[Dyadic](Mhd/Restart/Dyadic.lean) connects the [captured binary64
split](Mhd/Generated/Dyadic.lean) in the shared accumulator to the real
decoder used for Hall energy. For a nonempty field, comparing the exact
absolute sum with the number of cells times the tolerance checks the
mean without rounding. Every partial sum fits the 36-limb signed range,
even for a field of 2⁶⁴ finite words. See the [audit](Mhd/Restart/DyadicAudit.lean).

### Fixed-width signed accumulation

[Carry](Mhd/Restart/Carry.lean) proves termination and modular arithmetic
for the [extracted update](Mhd/Generated/WordSum.lean). Each significand
fits in two adjacent limbs after alignment. The remaining carry or borrow
propagates up to the highest limb.
[WordSum](Mhd/Restart/WordSum.lean) combines the split, placement and
update with the range theorem to recover the exact real total and check
the pressure bound. The [audit](Mhd/Restart/WordSumAudit.lean) assumes
the Rust traversal supplies the stated words in order. Export to BigInt
and subsequent library arithmetic remain trusted.

## Driven ring and free decay

[Pulse](Mhd/Eddy/Pulse.lean) iterates the extracted one-loop arithmetic.
For positive R, L and Δt it proves a closed endpoint for any number of
driven and unforced steps and a telescoping energy identity through
switch-off. The decay factor has magnitude below one but becomes
negative when Δt R exceeds 2 L. The [audit](Mhd/Eddy/PulseAudit.lean)
uses rational arithmetic. Circuit reduction to R, the scalar backend,
runtime bit limits, voltage schedule and output conversion are trusted.

## Damped Hall waves

[Waves](Mhd/Hall/Waves.lean) specializes the extracted block inverse to a
circular eigenmode when viscosity and magnetic diffusivity agree. For
both signed roots it gives the complex midpoint, and reflection gives
the damped endpoint. The normalized squared amplitude decreases by
four times the half-step damping times the squared midpoint amplitude.
A separate layer identity explains the sign of the axial helicity.

The [audit](Mhd/Hall/WavesAudit.lean) treats exact real algebra. Mode
selection, the grid symbols, black-box FFT, finite solver tolerances
and floating-point evaluation remain outside this proof. The example
compares the installed magnetic flux and velocity components to the
discrete model. Coupled pressure is exported without an analytic comparison.

## Full periodic magnetic helicity

[Periodic](Mhd/Helicity/Periodic.lean) interprets the [extracted line,
curl and pairing operations](Mhd/Generated/PeriodicHelicity.lean) over
integers. The 12 parallel-edge contributions give 72 times the Whitney
helicity. The independent reference uses all six oriented tetrahedra
with edge integrals scaled by six and a denominator of 108.

[Primitive](Mhd/Helicity/Primitive.lean) constructs the periodic potential.
Two offsets close the cuts of the torus. For an exactly divergence-free
field its curl recovers every centered face, including singleton axes.
The [audit](Mhd/Helicity/PeriodicAudit.lean) covers the exact mathematics.
The Rust traversal, common-scale reduction, integer backend, discrepancy
bound and rounding are trusted. With a nonzero correction the pairing
refers to the reconstructed curl.

[Gauge](Mhd/Helicity/Gauge.lean) proves a local discrete Stokes identity.
Opposite faces cancel on the periodic grid. This makes the mixed pairing
symmetric and the total independent of the choice of edge potential,
including a harmonic shift. For solenoidal input the interpreted stencil
on the primitive therefore agrees with a six-tetrahedron sum on any
potential for the centered field in the same integer units.
The [audit](Mhd/Helicity/GaugeAudit.lean) has the same trust boundary.

### Oblique restart reference

[Oblique](Mhd/Helicity/Oblique.lean) uses the four phases of the
[restart example](../examples/oblique_restart.rs). In units of 1/32 Wb
the flux has a backward curl of six times the original edge potential.
Every four consecutive phases cancel. The interpreted captured stencil
returns −36 per cube, giving −1/32 Wb² on the 4³ grid. The fluctuation
energy is 3/8 J before decay.

The [audit](Mhd/Helicity/ObliqueAudit.lean) includes the real midpoint
amplitude law for a constant drive, its two special cases and the work
balance. The embedding of that scalar equation in the numerical solver,
step acceptance, restart, time comparison and floating-point diagnostics
are tested in Rust.

## Axial magnetic helicity

[Axial](Mhd/Helicity/Axial.lean) composes the [extracted integer kernels](Mhd/Generated/AxialHelicity.lean)
on a list of plane totals. Centering closes the periodic potential and
removes dependence on its two constants. At each layer the six oriented
Kuhn tetrahedra contribute 108 times the transverse pairing with the
lower potential, with edge integrals scaled by six. Repeating a layer
over m identical cubes cancels one factor of m in the denominator.

The [audit](Mhd/Helicity/AxialAudit.lean) covers integer and rational laws.
The Rust plane traversal, binary64 decoding, arbitrary-precision backend,
layout of the oriented edge vectors and final rounding remain trusted.
The Rust property test compares against the integer Kuhn bridge on each axis.

## Periodic magnetic shear response

The [shear response](Mhd/Joule/ShearMode.lean) and its
[audit](Mhd/Joule/ShearAudit.lean) extend the unit-spacing transverse
shear model. The captured signed taps recover the real quadratic gather
for supplied neighbours. On a finite grid with commuting shifts, a mode
with second-difference eigenvalues a, b and a + b ≠ 0 admits a closing
potential. All closing potentials produce the same x current. The normalized
drag and heat carry a common factor b/(a+b) and the squared transfer gains
`1 − a/4` or `1 − 3(a/4)²/4`. These physical-space results assume the
mode equations. They do not certify the example's trigonometric samples,
the binary64 solve, the grid mapping or its convergence rate.

## Physical scales

The [scaling bridge](Mhd/Bridges/CaseScaling.lean) interprets the live
products and quotients over rational inputs. For positive scales and
dimensionless groups it recovers the shear and wave groups using squared
fields, including the zero Hall limit, and links conductivity to magnetic
diffusivity. The [reference laws](Mhd/Case/Laws.lean) give a uniform
transverse backward-Euler energy split and invariance of the ideal series
ring step under subdivision. The [audit](Mhd/Case/Audit.lean) runs in
the default build and the `case-scaling` suite.

These are identities before rounding. Input validation, the rational backend,
square roots, binary64 projection, geometry, circuit assembly and measured
solver behavior remain outside the proofs.

## Closed eddy-current windings

The [eddy midpoint audit](Mhd/Eddy/Audit.lean) is in the default build and
the focused `eddy-midpoint` suite. The [bridge](Mhd/Bridges/EddyMidpoint.lean)
interprets the captured scalar operations as rational arithmetic. It checks
the system entries, midpoint reflection, one-loop solve, restored physical
current, signed flux law, Joule loss and ledger acceptance.

[Balance](Mhd/Eddy/Balance.lean) assumes closed winding columns, positive
duration and conductances, reciprocal inductance, midpoint currents and
the accepted local Ohm and Faraday rows. These imply continuity, the
magnetic work identity and the global energy check. Allocating half of
each face loss to its endpoints counts heat once. With passive inductance,
[uniqueness](Mhd/Eddy/Uniqueness.lean) holds for physical currents even when
loop coordinates are redundant. The [fixture](Mhd/Eddy/Fixture.lean) checks
both signs of a prescribed rational two-cell interval and an open return
at rest. A separate [Rust test](../src/eddy/tests.rs) compares potentials
and bias-restored currents with Max's steady solve.

The Max geometry, exact decoding of binary64 inputs, rational backend,
winding and matrix assembly, passivity check, elimination, forest gauge,
resource limits and publication remain outside extraction. The equations
model the specified winding span, which need not include all graph cycles.

## Coupled fixed-guide Hall-Alfven step

The [coupled audit](Mhd/Hall/CoupledAudit.lean) is part of the default build and
the focused `hall-coupled` suite. The [arithmetic bridge](Mhd/Bridges/CoupledArithmetic.lean)
interprets the extracted scalar operations over the reals. It checks the doubled
edge gather, the transverse inverse and its positive denominator. The circular
frequencies use the discrete Alfven and signed Hall symbols as inputs. Their
midpoint rotation preserves amplitude at angle `2 atan(omega dt / 2)`. For
nonzero Alfven coupling the extracted lossless inverse gives this phase on
both components of the circular mode.

The [exact step](Mhd/Hall/CoupledStep.lean) preserves divergence and every cut
flux for an integrated edge circulation. Energy balance requires the two
midpoint work equations, a shared exchange scale and zero midpoint velocity
divergence. The [binder](Mhd/Bridges/CoupledBinder.lean) checks the work predicate
against `NativeCtReplay.Balanced` on the quantized fields. The
[quantizer](Mhd/Bridges/CoupledWords.lean) starts from the finite source
and positive unit words. It proves the signed count minimizes absolute
error over all integers, with ties to even. The admissible ratio is
`[-32768.5, 32767.5)`. The exact error is a dyadic with at most 53
significand bits. The proof covers the extracted splits, alignment,
truncating division, signed remainder, correction and narrowing.
The [residual encoder](Mhd/Bridges/CoupledResidual.lean) uses the
leading zero count to normalize the residual without rounding. The
returned binary64 word decodes to the exact absolute distance between
the source and the integer multiple of the unit, including at subnormals.

The binder also rejects nonfinite floating reconstruction. This check,
spacing and auto-unit selection, row assembly, Fourier transforms and
the runtime acceptance loop remain outside these theorems. Integer
replay does not certify the floating-point trajectory.

### Cumulative coupled drift

The [trajectory theorem](Mhd/Hall/Drift.lean) allows a nonzero residual
on every face at every step. Each cut mean changes by at most the sum
of these per-step maxima. Each cell divergence changes by at most six
times that sum. The interpreted energy balance telescopes with the two
unrounded losses. These are bounds on conservation drift over any
contiguous segment, including a fresh segment after restart.

The [rounding proof](Mhd/Hall/DriftUpper.lean) interprets the captured
`drift-upper` encoder in units of the least subnormal. Each total gets
the least finite covering word, or a refusal on overflow. The
[`coupled-drift` audit](Mhd/Hall/DriftAudit.lean) assumes sound receipt
enclosures, trajectory order, exact accumulation, conversion to BigInt
and extraction of the leading bits and sticky bit. Scaling by six
precedes rounding. The separate [`word-sum` audit](Mhd/Restart/WordSumAudit.lean)
verifies the fixed-width updates for up to `u64::MAX` finite words.

## Exact Hall-CT energy balance

The energy gate combines two outward-enclosed totals for net work and Ohmic loss. [`work_summary_injective`](Mhd/Hall/ExactEnergyBalance.lean) and its dissipation counterpart prove that a sound and complete tolerance test on independently varying integer totals must preserve each total in its summary. The nearby two-scale example gives the same 106-bit prefix and a fixed common error bound for two totals separated by eight. Fixing the other channel makes one balance exact and the other nonzero. The example models the information loss at the summary boundary.

[`sum_eq_zero_of_residue_checks`](Mhd/Hall/ExactEnergyBalance.lean) gives a sufficient exact replay condition for mixed rational terms. Given a positive common denominator `D`, an enclosure `B` of the absolute signed residual, and pairwise coprime moduli with product greater than `D * B`, verify each term by modular multiplication and require the signed residue sum to vanish at each modulus. The converse supplies the residue witnesses for a balanced sum when `D` is coprime to the modulus. Exact counterexamples cover equality at the product boundary, noncoprime moduli and noninvertible denominators.

The [solver replay](../src/hall_ct/energy_replay.rs) uses the same stored endpoints, periodic backward neighbors, spacings, and four signed external-curl terms as the energy ledger. It is an allocation-free fallback for the terminal energy refusal, after ordinary iterations finish. It reserves receipt credits for the initial and first band scans of the receipt reductions and the field readouts. Additional rounding scans are billed as needed. Replay bills a pass to find a common binary grid and another to replay the signed terms when the bound fits. The grid denominator `Q` is a power of two. The [solver model](Mhd/Hall/ExactBalanceSolverModel.lean) clears the spacing quotients and midpoint halves to give the integer `4 Q^11 V^3 defect`, where `V` is cell volume. The runtime evaluates this integer modulo `2^128` and uses the existing outward defect enclosure to bound its absolute value strictly below the modulus.

[`solver_acceptance_implies_balance`](Mhd/Bridges/HallCtExactBalanceBridge.lean) proves zero exact defect for a Lean model of the site traversal using the extracted decoding, signed residue operations, and exponent guard. Applying the theorem to the solver uses the Rust traversal's correspondence to this model and the floating-point reducer's outwardness guarantee on the same signed inputs. The finite modulus and chosen lattice can conservatively refuse a balanced trial when the enclosure exceeds the supported range.

## Verify

Run `merci verify run hygiene --repo-root .` before an expensive build. It audits
`Cargo.toml` and Cargo configuration, the Rust sources under `src/` with their doctests,
and stray scripts, without building Lean. It also rejects research-query IDs in text
files. It does not check the dependencies in `Cargo.lock`. Use
`merci verify list --repo-root .` for the suites and
`merci verify plan SUITE --repo-root .` for the steps one of them runs. The plan does not
list Lean modules, because these suites build through Lake. Their Lake targets are in
[verify.toml](verify.toml). A suite that names none builds the default targets of the
`lakefile.toml` in its directory.

No current suite checks that every module under `proofs/Mhd/` belongs to a suite, that
each suite checks every capture it imports, or that the two rank-one text fixtures
(`rank_one_moment_cover.txt` and `rank_one_separators.txt`) match their Lean data. A
capture checked only by another suite does not show that the Rust and Lean used by this
one agree. The `default` suite does compare the generated terminal cover with its Lean
certificate.

Some generated Lean files name the script that wrote them. Those scripts have been
removed, and the checked-in files are now the source.

### Refreshing a capture

A generated file records the path and line numbers of its Rust source, and `merci`
compares captures byte for byte. Moving a captured kernel therefore makes its capture
stale even when the code is the same. Suites that include a stale capture stop at the
comparison, before their Lean build. To refresh one and compare them all:

```sh
merci capture write NAME --repo-root .
merci capture check --all --repo-root .
```

Then rebuild the Lean modules that import it.

Both commands need the tools pinned in [`capture.toml`](capture.toml). The `aeneas` binary
also loads Homebrew's `libzstd.1.dylib` and `libgmp.10.dylib`, which must match the pins
there. The zstd pin is for 1.5.7. With 1.6.0 installed, `merci` refuses to extract.

### Guarantee index

The [guarantee index](guarantees.toml) is a reviewed list. It includes exact
counterexamples to common simplifications. No tool validates it now. Indexed audit
files contain imports, a one-line module comment and standalone `#guard_msgs` blocks,
so building an audit still checks the axioms of the theorems it names. A suite can
check several captures. Where a table has a `captures` field, it lists the captures its
audit imports, without asserting that each theorem uses every capture.

The labels describe the claim. A theorem concerns the mathematical model,
correspondence relates an extracted computation to its specification, and an
end-to-end result takes acceptance to a physical guarantee. The descriptions
are reviewed prose. Building the suite checks the actual declarations and
compares any captures with current Rust. Research arguments and independent
numerical replays alone do not qualify for this index.

The integrated `hall-layer` suite retains all four [audits](Mhd/Hall/Layer/Audit.lean).
For a focused run, use `merci verify run SUITE --repo-root .`.

| Suite | Checked boundary |
| --- | --- |
| `hall-layer-math` | Pure layer mathematics and obstructions, independent of captures and bridges |
| `hall-layer-evolution` | Resistance scans, registered graphs, physical wave comparisons and executable wave tests |
| `hall-layer-profiles` | Profile construction, material traversal and fractional rounding |
| `hall-layer-endpoint` | Integer line producer, binary64 binding and discrete uniqueness |

Use `certificates` for [FFT arithmetic](Mhd/Certificates/FFT/Audit.lean) independent of Hall.
For length 2^k and scale u > 0, integer square roots enclose half-angle
cosines. Reflection and a quarter shift give the sine and cosine tables.
Each stage uses the maximum component width w of its own table. With input
ℓ¹ mass S, the component error starts at zero and advances to 3E + 2wS + 1.
The [butterfly](Mhd/Certificates/FFT/Butterfly.lean) rounds signed products
down after combining them. The [direct Fourier sums](Mhd/Certificates/FFT/Fourier.lean)
split into disjoint even and odd inputs, so S bounds every partial sum.
The plan uses linear space and O(k·2^k) arithmetic operations.

Use `hall-sampling` to verify degree certificates, changes of grid,
concentration and frequency trimming without the physical Hall model.
Use `hall-locality` for the physical implications and `kyp` for integration.

The optional [large-grid replay](hall-sampling/Replay.lean) reads 8,388,624 bytes
of signed little-endian 64-bit coefficients, primal first. From `proofs/` in a
prepared checkout, build its dependencies first.

```sh
lake --no-cache build Mhd.Kyp.Hall.Audit.Sampling
```

For the full replay, set `RADIUS_FILE` to the external `Radius.i64.gz` archive
(SHA-256 `42325159087a7e43023e2605ccee29928b7e5ec90bde84762c29ee321e96772f`).

```sh
gzip -dc "$RADIUS_FILE" | lake env lean --run hall-sampling/Replay.lean
```

[`LargeGrid.sound`](Mhd/Kyp/Hall/Locality/SampledFFTReplay.lean) proves that
any accepted byte string yields degree 772451 at 2097152 samples and
0.7366657257080078125 ≤ α ≤ 0.736667156219482421875. The archive stays outside
the build. Its acceptance is evaluated by the Lean runtime. The kernel checks
the implication and the small examples. It does not reduce the large replay.

[Signed rational intervals](Mhd/Certificates/Arithmetic/Band.lean) carry two integer
numerators and a common denominator. A real membership proof entails a positive
denominator and ordered endpoints. Products test all four signed corners.
[Outward rounding](Mhd/Certificates/Arithmetic/Enclosure.lean) uses floor for the
lower endpoint and negated floor for the upper, on any positive grid.
[Subdivision](Mhd/Certificates/Coverage/Bisection.lean) checks both closed halves
at each supplied split. A malformed root is rejected. A failed leaf check or
exhausted depth is inconclusive. Only certified coverage with a sound leaf
test yields a universal statement.

In a prepared checkout, pass any of these suites to `merci verify run` with
`--repo-root .`. They reuse the main project's Lake cache. Run one writer per
checkout. Put temporary extraction and staging files on a volume with space
for the pinned toolchain via `TMPDIR`. For Helen, set `ELENCHUS_CARGO_TARGET_PARENT`
to a writable directory with room for a fresh Cargo build. Helen owns the
per-run target beneath it.

| Suite | Checked boundary | Captures |
|---|---|---|
| `hall-contact` | Common and split contacts, support and optimality | None |
| `hall-continuation` | Split contact continuation, global optimality and uniform error | None |
| `hall-rates` | Six-layer reductions, thresholds and finite rates | None |
| `hall-cycle-rates` | Real mode equivalence, physical stencils and finite rate corrections | None |
| `hall-sampling` | Scalar grid, signed moments, degree certificates and tolerance bounds | None |
| `hall-residual` | Weighted Rust charges and the four-sample physical radius | `hall-residual` |
| `hall-obstructions` | Coupled polynomial tests and physical radius exclusions | None |
| `hall-locality` | Long-cycle symmetry, modal bounds, radius exclusions and defect resonance | None |
| `hall-extraction` | Common and split Rust tests, replay and physical guarantees | `hall-contrast` |
| `rank-one-storage` | Fixed-direction storage enrichment and strict cost slopes | None |
| `rank-one-moments` | Rust cover tests, packing, pilot and separator replay | `rank-one-moment-cover`, `rank-one-moment-layout` |
| `polynomial-sampling` | Polynomial exchange, product grids and sensitivity | None |
| `certificates` | Signed words, rational intervals, subdivision, signed moments, FFT enclosures, Bernstein, congruence and positivity arithmetic and tests | None |

Run `merci verify run --all --repo-root .` for comprehensive verification. The
[pressure package](pressure-check/README.md) is available as `pressure`. The
`frontiers` suite builds independent mathematics modules as separate targets in
the main project. Both can run together with
`merci verify run pressure frontiers --repo-root .`. Keep new modules in an existing
domain's import graph when appropriate. For independent results, add explicit targets
to [verify.toml](verify.toml) and include any new Mathlib cache requirements.

Use Lean `v4.31.0`, Charon `0.1.232` at `340b1af4df92608d0911fc2ba26eef3fd3a30ab4` on Rust `nightly-2026-06-01`, and Aeneas at `daa85d7e89400fa978be83fedbc7e475a83f0889`. The Lake package pins the matching Aeneas Lean backend. Keep `charon-driver` beside `charon`.

From the repository root, run `merci verify run default --repo-root .` with `MERCI_AENEAS_ROOT` pointing at the pinned Charon/Aeneas bundle. `merci` runs workspace hygiene and Rust checks, compares the captures selected in [verify.toml](verify.toml) with their checked-in Lean files, and builds the [default `Mhd` roots](lakefile.toml), including the certificate bridges and the critical-endpoint capture. It copies the proof sources and manifest to a fresh directory, selects the toolchain from `proofs/lean-toolchain`, and materializes the pinned dependencies with isolated Git and Lake settings. It fetches the Mathlib cache for the pinned sources before building.

`merci capture` starts Charon at the items selected in [capture.toml](capture.toml). The [certificate capture entry point](capture_certificates.rs) imports the production kernels in place and preserves the module names used by the Lean bridges. The LLBC stays in temporary storage. Aeneas produces Lean files for comparison with the checked-in captures. After an intentional change to a kernel, use `merci capture write TARGET` to refresh its capture, then check and build again.

From the repository root, run `merci verify run replay helicity-replay restart-replay --repo-root .` (or `merci verify run --all --repo-root .`) for the signed-current, helicity, and restart replay suites. Those suites check the captures and build their Lean correspondence proofs alongside the other replay targets. [Signed-current replay guide](replay-check/README.md)

For a focused run in a prepared Lean checkout, use `merci verify run kyp --repo-root .`. This runs the KYP library tests including the full moment cover replay, checks both Hall captures (contrast and residual) plus eight rank-one captures and builds the [Hall target](Mhd/HallContrast.lean), the [rank-one target](Mhd/RankOneKyp.lean) and the standalone local exclusion and terminal cover bridges in place. Their generated discriminant instances clash with the rotation and moment captures in a shared import. The default suite also builds these four roots. Add new rank-one entry points to the rank-one target. Keep imports within the proofs specific to their dependencies.

The [feasibility criteria](Mhd/Frontiers/RankOneKypFeasibility.lean) and
[exact pencil entries](Mhd/Frontiers/RankOneKypPencilEntries.lean) are independent
of [grid rounding](Mhd/Frontiers/RankOneKypWitness.lean). Share
[scalar success equations](Mhd/Bridges/RankOneKypScalarArithmetic.lean) across
extractions. The wide witness, terminal cover, moment replay and optimality argument
can each build without the generated grid checker. The final sharp price theorem
imports both witness bridges to establish their cost bounds.

The [exact zero-pencil collision](Mhd/Frontiers/RankOneKypCollisionBase.lean) reconstructs the physical point from its uniquely isolated sextic root and checks both endpoint identities, strict storage, and the objective bracket. Its [joint first-order dual certificate](Mhd/Frontiers/RankOneKypJointDual.lean) uses the full symmetric storage variation and allows both scaled rotations, frequency, and ratio to vary. In units of the objective derivative divided by `128 W`, each matrix weight is at least `I/200` in PSD order and the ratio weight is at least `1/20`. A feasible direction can have zero cost derivative only if its ratio and both pencil derivatives vanish.

The [local growth theorem](Mhd/Frontiers/RankOneKypLocalGrowth.lean) proves strict local minimality of that collision. The augmented half-Hessian certificate uses a checked rational Gram factor and an entrywise error bound. The sparse inequality uses both endpoint weights. The full estimate uses the [storage rigidity bound](Mhd/Frontiers/RankOneKypStorageRigidity.lean) to control the discarded entries by the projected trace. On the scaled-coordinate radius `1/1000` it gives `J - J* ≥ 3τ + 6(ρ - 1) + D²/32`. On the physical radius `1/10000` the corresponding distance coefficient is `1/160`. The original strict domain uses the same terminal trace bound.

## Global exclusion

[The two-pencil theorem](Mhd/Frontiers/RankOneKypGlobal.lean) proves **`32 W² ρ (7 − 5ρ) > 220`** for real symmetric storage, `W > 0`, `ρ ≥ 1`, `1 < t ≤ 4/3` and positive semidefinite pencils at `W` and `ρ W`. This includes collision, singular blocks and the terminal endpoint. Separate storage bounds and a rotation guard are unnecessary. The argument below strengthens this bound to 227.

The [sparse chart](Mhd/Frontiers/RankOneKypSparseChart.lean) proves terminal existence equivalent to the scalar frequency guards and both pairs of block tests at fixed rotations. One endpoint forces the sum of the four retained squares to be at most `16/75`, giving strict storage for the reconstructed point. [Exact controls](Mhd/Frontiers/RankOneKypInteriorObstructions.lean) distinguish a cost-200 tolerance false positive from a valid zero pencil at cost 245.

The [local exclusion checker](../src/certs/kyp_stein/rank_one/local_exclusion/kernel.rs) takes an upper ratio in thousandths and an integer cost cap. The [fixed dual](Mhd/Frontiers/RankOneKypInteriorExclusion.lean) applies throughout the closed rotation square `[37/50, 19/25]²`. The [extracted comparison](Mhd/Bridges/RankOneKypExclusionBridge.lean) is total on both input words. Acceptance excludes every terminal and strict point at or below the cap from ratio one through the supplied ceiling. At 1030 it excludes 201 and is inconclusive at 202.

The [five-variable lift](Mhd/Frontiers/RankOneKypSparseLift.lean) uses four affine order-three PSD blocks in `(X,Z,V,T,q) = (Wx,Wz,Ww,Wy,W²)` at fixed rotations and ratio. The two lower-frequency blocks imply `q ≥ 15/8` before division. Their Schur complements allow singular physical blocks. [Cost saturation](Mhd/Frontiers/RankOneKypCostSaturation.lean) raises only `q`, preserving scaled storage. The [zero-pencil example](Mhd/Frontiers/RankOneKypInteriorObstructions.lean) shows why raising frequency at fixed physical storage can fail for every larger frequency.

The [bounded decision theorem](Mhd/Frontiers/RankOneKypThreshold.lean) equates full terminal feasibility at cost at most 200 with twelve polynomial inequalities on a closed box. After sign folding the rotation intervals are `[5/18,2]` and `[3/10,2]`. Scaled storage lies in `[1/8,9/10] × [1/2,7/10] × [−7/16,7/16] × [−1/2,−3/40]`. The ratio runs from one to the tightened ceiling above. The global cover below proves emptiness. Recovery of a terminal equality alone only gives convergence of strict costs.

The [terminal cover checker](../src/certs/kyp_stein/rank_one/terminal_cover.rs) replays a preorder slice on a grid of 1/10,000. A split inherits all seven spans and shares its cut between both closed children. Leaves can use either block at either frequency, the transverse cost bound, or the archived dual. The [interval proof](Mhd/Bridges/RankOneKypCoverInterval.lean) and [leaf proof](Mhd/Bridges/RankOneKypCoverLeaves.lean) bound real values throughout each cell. The cost bound survives rounding the ratio ceiling up to 7/5, where the penalty vanishes and the polynomial tests alone admit spurious points.

The [replay bridge](Mhd/Bridges/RankOneKypCoverBridge.lean) covers both scopes. `verify_cell_at` excludes terminal and strict points through the supplied inclusive `CostCap` on the requested cell. `verify_global_at` uses the common sign-folded root `CAP_SEARCH` for caps 1 through 220. The [coupled bounds](Mhd/Frontiers/RankOneKypCapped.lean) add corresponding diagonals to cancel both rotations. Each feasible diagonal lies between zero and that sum, so an empty range excludes the cell. The archived dual applies only through 201. The original `verify_cell` and `verify_global` retain independent block tests at cost 200 and the original global root `SEARCH`. Replay rejects incomplete trees, unused instructions, more than 48 nested splits or more than 1,048,575 nodes.

The [adaptive search](../examples/rank_one_terminal_cover.rs) tries midpoint cuts on all seven coordinates. It scores each cut by weighted width times `1 + 6n`, where `n` counts children closed immediately. The cost-220 tree has 148,591 nodes, 74,296 leaves and depth 48. Four endpoint block tests and the cost bound suffice. The search calls `verify_global_at` before emitting the [certificate](Mhd/Frontiers/RankOneKypCoverData.lean).

Lean checks that certificate independently. [Replay](Mhd/Frontiers/RankOneKypReplay.lean) consumes the low digit first in each hexadecimal word, with a leading one as the end marker. It uses arbitrary-precision naturals, [signed differences](Mhd/Frontiers/RankOneKypReplayBounds.lean) and 269 sequential kernel reductions to limit working memory. [Soundness](Mhd/Frontiers/RankOneKypReplaySound.lean) holds for every real candidate in each cell, including cut faces. The theorem `root_covered` uses no axioms. The real inequality requires no generator, Rust execution or native computation assumption.

Reproduce the certificate and compare it from the repository root.

```sh
cargo run --locked --release --features cert --example rank_one_terminal_cover |
    cmp - proofs/Mhd/Frontiers/RankOneKypCoverData.lean
(cd proofs && lake build Mhd.Bridges.RankOneKypGlobalBridge)
```

## Rotation compatibility

The [transverse bound](Mhd/Frontiers/RankOneKypTransverse.lean) uses the lower 14 block and the upper 23 diagonal. Write `t = V/Z` and `Y = −T` in the positive rotation chart. For `J ≤ 245` it gives `245 − J + 147t² ≤ 420 aYt`. The nonpositive branch attains its minimum 245 at a unique reduced point. For `J ≤ 231` one has `t > 1/12`. The exact example at 243 has `t = 1/16`.

The [opening bound](Mhd/Frontiers/RankOneKypOpening.lean) combines the two lower-frequency off-diagonals with weights 1 and `t`. Keeping the transverse square in the top diagonal sum yields, on the positive chart through cost 231,

```text
J ≥ 113061/500 + (1239/10)(t − 5/14)² + (1053/125)t².
```

The earlier 220 certificate bounds the normalized frequency term. The quadratic then gives **`J > 227`** under the same full two-pencil hypotheses, without another cover. The [witness corollaries](Mhd/Bridges/RankOneKypGlobalBridge.lean) transfer it to the objective returned by the grid checker and the frequencies accepted by the wide checker. Through cost 231, `ρ < 59/50` and `W < 12/5`. Through 229.3, the [localized bracket theorem](Mhd/Frontiers/RankOneKypRotationBracket.lean) restricts the search to `ρ < 11/10` and `1/5 < t < 7/15` without changing terminal existence.

Fix `Z > |V|`, positive products `P = aX`, `B = bY`, and cross terms `H = bZ − aV − Y`, `K = aZ − bV − X`. The [product equations](Mhd/Frontiers/RankOneKypRotation.lean) determine exactly one positive pair `(X,Y)`. First solve for the positive X at a trial Y. A secant estimate guarantees that the second residual crosses zero exactly once. The [bracket theorem](Mhd/Frontiers/RankOneKypRotationBracket.lean) checks the four affine matrices at two cuts enclosing the crossing. Convexity in Y then gives a common feasible storage. The equivalence for costs below 245 permits real cuts, including a singleton. It gives no grid resolution guarantee.

The [Rust locator](../src/certs/kyp_stein/rank_one/rotation/kernel.rs) takes signed 16-bit coefficients and a cut in any common positive unit. `locate` returns the cut's position relative to Y. The [arithmetic proof](Mhd/Bridges/RankOneKypRotationArithmetic.lean) bounds every intermediate. The [Aeneas bridge](Mhd/Bridges/RankOneKypRotationBridge.lean) proves the sign, exact hits and guard errors. The caller still needs the PSD checks at both cuts.

The [worked certificate](Mhd/Bridges/RankOneKypRotationExample.lean) uses adjacent cuts 22263 and 22264 in units of 1/53052. It proves terminal cost 229.29 at ratio 1.00001 and strict feasibility below 229.3 with ratio greater than 1.000005. At the same terminal cost and ratio, two compatible points with equal Z and V have a midpoint passing every matrix test but admitting no X at the averaged Y. This rules out convexity of that projection. Whether a convex relaxation preserves the optimum remains open.

For a closed box with `0 ≤ V < Z` and positive products throughout, [two mixed corners](Mhd/Frontiers/RankOneKypRotationCell.lean) give the exact range of compatible Y. Minimize Z and B and maximize V, P, H and K for the lower endpoint. Reverse those choices for the upper endpoint. The residual at a fixed cut varies continuously along the segment between them. The [extracted cell checker](Mhd/Bridges/RankOneKypRotationCellBridge.lean) therefore decides attainment over the real box, including values reached only between grid points. The [Rust API](../src/certs/kyp_stein/rank_one/rotation/cell.rs) rejects negative V because the product direction can reverse there.

In the [six-dimensional counterexample](Mhd/Bridges/RankOneKypRotationCellExample.lean) at the same cost and ratio, every tuple lies inside the localized ratio intervals and passes all four PSD tests at `Y = 0.38`. The checker places `0.40` below the entire compatible range. At that cut the first block's bottom Schur diagonal is already negative throughout the box. No tuple has a compatible PSD witness at any Y.

The [cell exclusion checker](../src/certs/kyp_stein/rank_one/rotation/exclusion.rs) strengthens this example to every ratio in `[1,11/10]` through cost 229.3 using block 14, vector `(0,9,1)` and cut 400 in units of 1/1000. For an arbitrary cap in tenths, `verify_cell_exclusion` tests an upper-frequency block against a proposed integer vector. The sign of the product of the last two components determines which side of the compatible range is needed. Collecting the repeated Z terms before maximizing preserves cancellation.

The [chord inequality](Mhd/Frontiers/RankOneKypRotationProbe.lean) bounds squared frequency by interpolation between `cap/640` and `cap/528`. Each form at fixed coefficients is then bounded above by an affine function of the ratio. Two strictly negative endpoint maxima exclude the whole closed cell. The [arithmetic proof](Mhd/Bridges/RankOneKypRotationProbeArithmetic.lean) and [acceptance theorem](Mhd/Bridges/RankOneKypRotationProbeBridge.lean) connect the extracted comparison to absence of a localized bracket. Inconclusive probes leave feasibility open.

## Collision, extraction and competitor reduction

The [zero-face theorem](Mhd/Frontiers/RankOneKypZeroFace.lean) uses the projected trace `τ = 4/5 − (15/4)(z² + w² + 2y²)` in physical storage coordinates. The two sets of diagonals give `|ρ − 1| ≤ τ/2`. At `τ = 0`, both lower determinants and the upper diagonals imply
`J ≥ J★ + 1024(75y²/16 − θ)²`, where θ is the isolated sextic root of the collision. In the nonnegative rotation chart, the only terminal point on this face at or below the collision price is the center, including all storage entries. The exceptional branch `w = 0` costs 245. [Three counterexamples](Mhd/Frontiers/RankOneKypZeroFaceControls.lean) give prices 147, 169 and 225 upon dropping the upper diagonals, determinant 14 or determinant 23 respectively.

At the [exact candidate rotations](Mhd/Frontiers/RankOneKypFixedRotations.lean) and ratio one, perspective interpolation extends the local bound to every terminal point. Away from the center, `7τ < J − J★`. Thus through the rational ceiling 229.268907503 one has `τ < 1/2500000000` throughout this fiber. The argument uses fixed rotations throughout the segment.

The [tangent theorem](Mhd/Frontiers/RankOneKypCollisionGrowth.lean) identifies both strict and terminal tangent cones with the joint linearized cone in scaled coordinates. Every tangent admits a strict quadratic correction. Two free storage entries generate nonzero directions that fail along every straight line but admit strict arcs at fixed physical rotations. Along suitable arcs, with full physical distance D, `D²/160 ≤ J − J★ ≤ C D²` for a fixed positive C. This rules out every smaller growth exponent.

### Remote competitor reduction

Fix Z, V, Y, P and B in scaled coordinates. Each endpoint pair clips H and K to closed [Schur intervals](Mhd/Frontiers/RankOneKypRotationWindow.lean). A negative diagonal makes the interval empty. At `a > 0`, put `b = B/Y` and `X = P/a`. Invert the strictly increasing `K(a) = aZ − bV − P/a` at the K endpoints. The affine image `H(a) = bZ − aV − Y` must meet the H interval. This scalar test is exact, including zero pivots and either sign of V. The example `incompatible_windows` has separate nonempty intervals, yet no common rotation.

The [scalar inverse](Mhd/Frontiers/RankOneKypScalarInverse.lean) keeps the signs of the [polynomial residuals](Mhd/Frontiers/RankOneKypScalarInverseResiduals.lean). For `J★ ≤ J ≤ 230` and `τ ≤ 1/1000`, it gives `(75y²/16 − θ)² ≤ τ + (J − J★)/1000`. The [coordinate inverse](Mhd/Frontiers/RankOneKypInverseCoordinates.lean) combines the product Ax with the second off-diagonal. Their opposite x coefficients give a stable two-variable solve.

At `J = J★` in the positive chart, the [moving-rotation inverse](Mhd/Frontiers/RankOneKypMovingInverse.lean) gives `s² ≤ 49τ` for `τ ≤ 10⁻⁶`, where s measures the seven retained coordinates. Through the rational ceiling 229.268907503, every point at or above J★ satisfies either `7τ ≤ J − J★` or `τ > 1/50000000`. Thus the closed trace cutoff is safe even at the rounded price.

At fixed ρ in the nonnegative chart, [competitor_iff_remote](Mhd/Frontiers/RankOneKypCompetitor.lean) equates a cheaper terminal point or distinct tie with the window test at `J★`, subject to `1 ≤ ρ < 11/10`, `1/5 < V/Z < 7/15`, the chart guards and
`(15/4)(Z² + V² + 2Y²) ≤ (4/5 − 1/50000000)q` for `q = J★/(32ρ(7 − 5ρ))`. Increasing the price preserves every such witness, so exclusion at the rational ceiling suffices. The control `rounded_center` shows why merely requiring positive trace there would retain the saturated center.

### Moment rigidity

The [degree-two model](Mhd/Frontiers/RankOneKypMomentRigidity.lean) represents every normalized PSD moment matrix by eight Gram vectors. At ρ = 1 the [full relaxation](Mhd/Frontiers/RankOneKypMomentSurvivorsModel.lean) uses the fifteen affine slacks, the constant and the two distinct pencils with pivot `β = 4q/15`. The endpoint pairs coincide. Products are formed before taking expectations.

At `t = t★ = w★/z★` and `q = W★²`, the two self tensors, the mixed tensor and both Y-weighted pencils imply the [supporting inequality](Mhd/Frontiers/RankOneKypMomentSurvivors.lean)
`error/8 ≤ E[g₁] − μ E[g₂]`, with `5.27 ≤ μ ≤ 5.28`. The error sums the seven squared Gram displacements from the collision. The [dual weights](Mhd/Frontiers/RankOneKypMomentSurvivorsData.lean) cancel the first variation. [Kernel and minor tests](Mhd/Frontiers/RankOneKypMomentSurvivorsTests.lean) control the remaining quadratic form. Even the one-sided conditions `E[g₁] ≤ 0 ≤ E[g₂]` force the benchmark matrix with no conditions on either mean.

[Increasing the pivot](Mhd/Frontiers/RankOneKypMomentSurvivorsPivot.lean) preserves those five PSD tests. Raising any cheaper witness to the benchmark forces equality of the moments, contradicting the original smaller pivot. The point mass attains the full relaxation. Thus `full_minimum` gives the exact price and unique minimizing matrix at these **two fixed ratios**. The [window transfer](Mhd/Frontiers/RankOneKypMomentWindow.lean) uses the diagonal congruence with final entry 4/15. Every surviving exact-price remote window must have `ρ > 1` or `V/Z ≠ t★`.

The [rank-two controls](Mhd/Frontiers/RankOneKypMomentControls.lean) test reflection and zero transverse ratio. [Independent perturbations](Mhd/Frontiers/RankOneKypMomentIndependence.lean) show that dropping the mixed tensor or either product sign breaks the five-test argument. P variance can preserve all means and both products. X variance can preserve all means and the second product. Reducing the X mean and adding compensating variance preserves the first product and makes the second negative. These controls concern weakened systems.

### Common storage and tagged covariance

The [two-speed pairing](Mhd/Frontiers/RankOneKypTagged.lean) uses four PSD parity blocks. The four drift coefficients vanish on the sum of the tags. Negative total supply then excludes even singular terminal storage. [Harmonic factors](Mhd/Frontiers/RankOneKypTaggedModes.lean) preserve this sum under shared allocation. The two projections with denominator 13 mix frequencies within each parity. Separate balance fails for both tags in the example below.

At `a = 56/75`, `b = 21/29`, `W = 19/10`, `ρ = 101/100`, [Controls.separation](Mhd/Frontiers/RankOneKypTaggedControls.lean) proves strict positivity for every nonzero [single harmonic](Mhd/Frontiers/RankOneKypTaggedDynamics.lean) and every real PSD contraction splitting its quadratures. [Four shifted determinants](Mhd/Frontiers/RankOneKypTaggedSingle.lean) give a margin of `tr(F Fᵀ)/10000` in amplitude parameters. The coupled frequencies `12/25` and `61/50` give negative supply and rule out common storage. This rational instance is distinct from the algebraic collision. It makes no assertion about a switched trajectory.

The [support checker](../src/certs/kyp_stein/rank_one/trace_support/kernel.rs) decides strict negativity of an integer affine form on `Z² + V² + 2T² ≤ R²` with X free. The [extracted replay](Mhd/Bridges/RankOneKypSupportBridge.lean) is total on all inputs. The [real test](Mhd/Frontiers/RankOneKypSupport.lean) includes tangency and zero radius. To exclude a remote storage the caller must also supply PSD tags, prove exact cancellation in X, and bound the intercept, squared dual norm and squared radius from above. In WQ units the drift multiplier is four and `R² = (4q/15)(4/5 − 1/50000000)`.

The [worked cut](Mhd/Bridges/RankOneKypSupportExample.lean) excludes remote storage at `b² = 5/14` for every first rotation and `q ≤ 245/64`. At equality the uncut problem admits `a² = 3/7`, `ρ = 1`. The bridge reduces competitor exclusion at each ratio to a cover by such bounds. Coverage of the remaining rotation domain is open.

### Moving ratios and higher-price moments

The [nine tests](Mhd/Frontiers/RankOneKypMomentSplit.lean) keep both self tensors and both Y-weighted pencils at each speed, with only the lower mixed tensor. They use the one-sided product signs. [Pivot transport](Mhd/Frontiers/RankOneKypMomentSurvivorsPivot.lean) preserves all nine. The [two-speed trace inequality](Mhd/Frontiers/RankOneKypMomentTrace.lean) gives `E[τ] ≥ 4(ρ−1) E[Z] ≥ 2(ρ−1)` for `ρ ≥ 1`. At fixed transverse ratio `t★`, attaining the minimum pivot forces equal speeds. The pivot contains the speed-dependent price denominator. This result alone does not minimize price over speeds. [window_nine](Mhd/Frontiers/RankOneKypMomentWindow.lean) sends both speeds to one point mass and preserves the closed trace cutoff exactly.

[Higher-price control](Mhd/Frontiers/RankOneKypMomentCeiling.lean) at the collision ratios lowers the X mean by d and raises H by `t★ d`. This keeps the second product fixed. Adding X variance restores the first. At every `J★ < C < 240`, [Ceiling.sharp](Mhd/Frontiers/RankOneKypMomentCeilingCut.lean) gives a rank-two matrix satisfying the full relaxation with variance at least a fixed positive multiple of `C − J★`. One linear inequality valid on the closed convex hull of **all** real atoms satisfying both product equations separates these matrices. At 229.268907503 the witness has positive trace strictly below the remote cutoff. This disproves extraction from higher-price moments. The raised anchor still gives a genuine feasible point on the same slice.

[Split weights](Mhd/Frontiers/RankOneKypMomentSplitWeights.lean) reserve 1/50 of the expected trace for `|t − t★| ≤ 1/25`, and 1/25 for `|t − t★| ≤ 1/1000`. [Weak duality](Mhd/Frontiers/RankOneKypMomentSplitDual.lean) keeps the Y factors inside the expectations. The [transverse derivative](Mhd/Frontiers/RankOneKypMomentSplitSlope.lean) at the anchor vanishes exactly.

The [continuation](Mhd/Frontiers/RankOneKypMomentContinuation.lean) separates the remaining numerical obligations. A `Floor` bounds the residual less the error penalty on **all** real tuples. [Quadrature](Mhd/Frontiers/RankOneKypMomentQuadrature.lean) transfers it to any normalized Gram realization by fourteen equal-weight samples. These samples need not satisfy the product equations. [Profile.column](Mhd/Frontiers/RankOneKypMomentProfile.lean) integrates strip bounds in one fixed transverse interval, allowing negative slopes. The 3,840 interval enclosures remain external to Lean. The direct quadratic proof below bypasses them for the large estimate.

With the large scalar bound, `rigidity` rules out improvements and identifies ties, and `no_remote` excludes the closed cutoff at the rational ceiling. With both scalar bounds, `refine_bounds` gives `ρ − 1 < 75 / 10^12`, `|t − t★| < 5 / 10^6` and `E[τ] < 3 / 10^10`. These implications require the corresponding bounds at the queried ratios and prices.

### A checked neighborhood and an alternative cover

There is a [direct local exclusion](Mhd/Frontiers/RankOneKypMomentNeighborhood.lean) independent of the interval tables. For every positive price through 229.268907503, the nine tests force `E[τ] < 1/50000000` throughout the closed rectangle
`1 ≤ ρ ≤ 1 + 5/10^11`, `|t − t★| ≤ 2/10^8`.
At fixed t★ the [lower endpoint](Mhd/Frontiers/RankOneKypMomentSplitPrice.lean) pays for both the error and one fifth of the trace. [Moving the compression](Mhd/Frontiers/RankOneKypMomentThaw.lean) costs at most `1/10^10` after using the quadratic error penalty. This narrower proof excludes remote windows. It does not establish uniqueness on its own.

[no_competitor_of_local_cover](Mhd/Bridges/RankOneKypLocalCover.lean) combines the two results. For each positive rotation pair, either bound the ratio of every feasible remote storage in this neighborhood or provide a checked support cut. The transfer preserves V/Z for the same storage at both speeds. The global proof below uses a moment certificate outside a larger central patch.

### Outer moment exclusion

At price `229268907503/10^9`, the [Rust verifier](../src/certs/kyp_stein/rank_one/moment_cover.rs) derives closed boxes from fixed roots and preorder bisections. A leaf supplies at most 32 positive weights in units of `10⁻²⁴` and directions for the original nine tests or the two product signs. Each product uses the same eight homogeneous coordinates. [Homogeneous Bernstein expansion](../src/certs/kyp_stein/rank_one/moment_cover/bernstein.rs) clears the moving pivot and tests the 21 shifted coefficient matrices by fraction-free symmetric elimination. The outer shift is `10⁻⁸ I`. The independent pilot and slice use `10⁻⁷ I` and `10⁻⁵ I`.

Run `cargo test --locked --lib rank_one::moment_cover` for the 22-row singleton certificate, negative controls and [full replay](../src/certs/kyp_stein/rank_one/moment_cover/fixture.rs). The [fixture](../tests/fixtures/rank_one_moment_cover.txt) has 14 pilot leaves, 166 fast leaves and 100 lower and 68 upper wing leaves. Blank lines separate preorder instructions. Each leaf records the integer numerator, contraction tag and direction per row. The verifier derives every box and margin.

The script that transcribed the fixture from the original certificate archive is no longer in the repository. The tracked fixture is now the source. It stores no boxes or margins for the verifier to trust.

[Dual.exclude](Mhd/Frontiers/RankOneKypMomentDual.lean) transfers a uniform scalar inequality on all real tuples to any normalized Gram realization. The [named point](Mhd/Frontiers/RankOneKypMomentSlice.lean) at `(51/50,17/50)` has a separate split residual of at least `1/2000`. The [chart trace](Mhd/Bridges/RankOneKypMomentChart.lean) is at most `18263/5800` through the ceiling. [Removing either the first sign or the mixed tensor](Mhd/Frontiers/RankOneKypMomentBound.lean) allows unbounded trace at rank two.

#### Independent exact checker

- [Rows](Mhd/Bridges/RankOneKypMomentRows.lean) compile integer contractions to products of [linear forms](Mhd/Bridges/RankOneKypMomentForm.lean) in the eight coordinates, with factors `(1,ρ,t,β)`. The pencil scale contributes 25 and symmetric storage contributes 2. [Replay.shifted_eval](Mhd/Bridges/RankOneKypMomentChecker.lean) proves the resulting factor of 50, including the subtracted shift.
- [Homogeneous convolution](Mhd/Certificates/Bernstein.lean) gives the [exact coefficient identity](Mhd/Bridges/RankOneKypMomentBernstein.lean) on positive-width boxes. [PositiveDefinite.check_iff](Mhd/Certificates/PositiveDefinite.lean) characterizes strict positivity on every nonzero real vector by a division-free Schur recursion on the integer upper triangle.
- [Traversal.sound](Mhd/Bridges/RankOneKypMomentTraversal.lean) proves exact consumption and coverage using the extracted roots and splits. [Replay.sound](Mhd/Bridges/RankOneKypMomentChecker.lean) instantiates it with the 21 coefficient checks. This Lean checker accepts mathematical integer directions and natural weights. It is independent of the Rust integer representation, parsing and fraction-free division. Charon extracts the geometry and [packed indexing](Mhd/Bridges/RankOneKypMomentLayout.lean). For the four factors and eight coordinates the two Rust slot functions are injective up to exchange, with indices below 10 and 36 respectively. Tensor contraction still respects the order of the pencils.
- [Regression tests](Mhd/Certificates/PositiveDefiniteTests.lean) check a real pilot corner matrix and reject singular and indefinite controls.

From `proofs/`, run `lake env lean --run ../tests/fixtures/rank_one_moment_cover.lean` after building the rank-one target for the [full-leaf regression](../tests/fixtures/rank_one_moment_cover.lean). It reads the first pilot leaf from the tracked fixture, derives its box by four extracted splits, checks all 21 matrices, then removes the first sign and requires rejection. This executable check exercises parsing and the original dense checker separately from the kernel proof.

#### Pilot replay

[The sparse compiler](Mhd/Bridges/RankOneKypMomentSparse.lean) enumerates the support of the two ordered pencil entries before collecting factor pairs. Its evaluation agrees with the original form for arbitrary rows, margins and vectors. [Pilot.bound](Mhd/Bridges/RankOneKypMomentPilot.lean) proves the negative weighted sum is at least `10⁻⁷ ‖x‖²` on the first closed box, including when the homogeneous coordinate vanishes. The kernel checks all entries of the proposed table against the 27 rows. [Pilot.excludes](Mhd/Bridges/RankOneKypMomentPilot.lean) transfers the result to normalized moments.

Two routes establish positivity independently on that box. The [congruence proof](Mhd/Bridges/RankOneKypMomentPilotCongruence.lean) applies the same triangular basis and positive weights to each of the 21 shifted matrices, checking strict diagonal dominance separately. The [full pilot](Mhd/Bridges/RankOneKypMomentPilotCover.lean) uses division-free elimination directly on all 294 matrices from the 14 leaves. [Fraction-free elimination](Mhd/Certificates/FractionFree.lean) also implies the same pivot test, either by recomputing quotients or checking a trace of 84 integers per order-eight matrix. Both variants check the multiplication identities and divisor signs.

The split stream, cells and 343 rows are tracked as [typed witnesses](Mhd/Bridges/RankOneKypMomentPilotCoverData.lean). No current check compares them with the text fixture. The first leaf reuses the [standalone data](Mhd/Bridges/RankOneKypMomentPilotData.lean). Lean checks the proposed boxes against the extracted traversal. The conclusion of `Pilot.covered` concerns these mathematical data. Neither the file parser nor Rust big-integer arithmetic is a premise.

#### Remote competitor reduction

[Central.large](Mhd/Frontiers/RankOneKypMomentCentral.lean) proves the large estimate for the entire closed patch `1 ≤ ρ ≤ 503/500`, `|t−t★| ≤ 1/25` and every price from the benchmark to the ceiling. The [first variation](Mhd/Frontiers/RankOneKypMomentCentralIdentity.lean) cancels exactly. Seven displacement variables, the two parameter offsets and the scaled price increase give a [ten-variable quadratic](Mhd/Frontiers/RankOneKypMomentCentralQuadratic.lean). Rational interval bounds and ten completed squares suffice on this single patch.

The [outer exclusion](Mhd/Bridges/RankOneKypMomentResults.lean) uses one affine combination of two [16-row controls](../tests/fixtures/rank_one_separators.txt). Divide each by its own trace budget before applying weights `(7 − 15t)/4` and `(15t − 3)/4`. The weights use the global transverse coordinate even on a subinterval. The [Bernstein identity](Mhd/Bridges/RankOneKypMomentAffine.lean) raises the bidegree from (6,2) to (6,3). [Extracted bisections](Mhd/Bridges/RankOneKypMomentAffineCover.lean) give eight fast strips, two lower strips and one upper strip. The [separator proof](Mhd/Bridges/RankOneKypMomentSeparatorChecks.lean) establishes positivity of all 308 matrices, giving a normalized lower bound of `‖x‖²/20000` throughout the closed union. Together with the central estimate this discharges [Outer.no_competitor](Mhd/Bridges/RankOneKypMomentDecision.lean). The older 334 outer leaves remain a Rust regression with a separate conditional Lean theorem.

The kernel checks **91 matrices** directly. Each speed coefficient has its own
transverse subdivision. A [cubic join](Mhd/Bridges/RankOneKypMomentJoin.lean)
recovers both copies of a shared endpoint from interior coefficients using opposite
interval widths. Three rows use five elevated controls each. These certify the
original cubic controls on both halves. A restriction must contain the whole
requested strip in a single certified piece.

At speed 503/500 the slow upper and fast lower coefficients coincide. The
[speed identity](Mhd/Bridges/RankOneKypMomentBernstein.lean) combines the
adjacent slow and fast rows with weights 47 and 3. In the unnormalized degree-six
basis their weighted sum is 300 times the common endpoint. Extending the slow
index-five tests to ticks 64000 and 70400 leaves just two direct interior checks
for the intervening fast index-zero piece. Lean checks the identity, all interval
inclusions and the remaining positive pivots. The original 308 conclusions remain
available under the same theorem.

An [independent Rust regression](../src/certs/kyp_stein/rank_one/moment_cover/bernstein/separators/adaptive.rs)
certifies the same field with 95 sign tests. It reconstructs shared endpoints using
opposite interval widths, elevates three rows to degree four and reuses the common
speed face at 503/500 on both slow wings. These operations certify field positivity.
Fast row 2 has a failing unsplit cubic coefficient even though its elevated controls
all pass. Keep coefficient claims specific to their degree and subdivision.

To measure just the separator checks with warm dependencies, run from `proofs/`
on macOS (use `/usr/bin/time -v` on Linux) and record wall time, CPU time and peak
resident memory. The second command rechecks the source even if Lake is up to date.

```sh
lake --no-cache build Mhd.Bridges.RankOneKypMomentSeparator Mhd.Bridges.RankOneKypMomentJoin
LEAN_NUM_THREADS=4 lake env /usr/bin/time -l lean -DwarningAsError=true \
  -DrelaxedAutoImplicit=false Mhd/Bridges/RankOneKypMomentSeparatorChecks.lean
```

The [rank-one target](Mhd/RankOneKyp.lean) also checks the reported axioms of
the normalized bound and the sharp price theorems against the standard Lean axioms.

[Mixed point masses](Mhd/Bridges/RankOneKypMomentMixtureChecks.lean) at one speed `ρ = 503/500` and two transverse values `1/5, 7/15` rule out every nonnegative finite combination of the same tests depending only on speed. Their quantitative obstruction is `1/50000` per unit trace and squared norm. The two nodes need only satisfy the tests in aggregate. A 13-row constant control achieves `1367/10⁸` on the pilot. At `29/100, 39/100` a second mixture already obstructs a constant on the widened pilot by `1/10⁶`.

The [tracked controls](../tests/fixtures/rank_one_separators.txt) and the Lean data are separate files. No current check compares them. The [Rust regression](../src/certs/kyp_stein/rank_one/moment_cover/bernstein/separators.rs) uses wider directions for these controls and checks a negative direction in the omitted center. The public replay format keeps signed 16-bit directions. Lean verifies its integer data independently of Rust arithmetic.

### Sharp equal-speed price

For positive squared magnitudes A and B and price parameter α, [sharp_iff](Mhd/Frontiers/RankOneKypQuarticSharp.lean) proves that half-line nonnegativity of the supply determinant at or below `T = 16 W★²/15` holds exactly at `((A★/W★)², (B★/W★)², T)`, where the starred coordinates are the scaled collision data. The physical price is `60 T`. No storage converse or prior lower price bound is required.

[Undriven resonances](Mhd/Frontiers/RankOneKypQuarticAttainment.lean) force a strict rotation guard and a compact competitive box. [Compactifying frequency](Mhd/Frontiers/RankOneKypQuarticPerturb.lean) makes the value at infinity α². A singleton positive contact at a minimum would force both design derivatives to vanish. [Polynomial elimination](Mhd/Frontiers/RankOneKypQuarticStationary.lean) then gives `d = A−s > 0` and `6gd = 1−g` with `g = 7/5`. The [static test](Mhd/Frontiers/RankOneKypQuarticStatic.lean) excludes zero frequency through α = 77/20.

[Two positive contacts](Mhd/Frontiers/RankOneKypQuartic.lean) force a square. [Eliminating A](Mhd/Frontiers/RankOneKypQuarticModel.lean) leaves a polynomial quadratic in price. Its sign at 2 and its [double root in B at the collision price](Mhd/Frontiers/RankOneKypQuarticEndpoint.lean) settle the full intervening price range. Either remainder equation alone admits a cheaper false positive passing the strict guard and three frequency tests. A genuine square also exists at the higher physical price 245.

[The terminal bridge](Mhd/Frontiers/RankOneKypEqualSpeed.lean) tests the first pencil with a balanced harmonic whose supply is `m₂₂ D`. Thus `64 W² ≥ J★` at every ratio. For nonnegative rotations, equality forces the entire benchmark storage and ratio one by fixed-rotation rigidity and the trace gap. In particular `no_equal_speed_competitor` excludes improvements and distinct ties at equal speeds. For distinct speeds the objective is `32 W² ρ (7−5ρ)`, so the joint price requires the additional comparison above.

[Both extracted witness checkers](Mhd/Bridges/RankOneKypEqualSpeedBridge.lean) now imply `W > W★` on acceptance. This follows by folding rotation signs, recovering terminal storage and using the strict speed ratio. The comparison refers to the exact rational input of each checker.

### Strict prices at fixed specifications

[Strict profiles](Mhd/Frontiers/RankOneKypStrictProfile.lean) fix the frequency
ratio `1 + δ`, the pencil parameter `4/3 − η` and a positive margin `m`. A storage
family can impose any predicate on the matrix. Strict feasibility persists near
the current frequency with the same storage and rotations. Hence the attainable
real costs have no least member, even within that family.

The [grid and wide bounds](Mhd/Bridges/RankOneKypStrictPrice.lean) require matching
decoded parameters, family membership and a certified margin at least `m`. For
the corresponding real infimum `V` and accepted cost `J` they give

```text
0 < m < 1/5
J★ < J★ ((9 − 15m)/(9 − 20m))² ≤ V < J.
```

Removing the penalties leaves a positive definite matrix of trace `4/5 − 4m`.
Its trace bounds the drift above by `(9/5 − 3m) I`. Reducing both frequencies by
the same fraction `m/(9/5 − 3m)` then preserves semidefinite feasibility, so the
global price theorem applies. This bound is finite and independent of a local
expansion. It gives no guarantee of finding a cheaper representable Rust witness.

### First-order cost of sparse storage

At the collision, use scaled rotations `A = Wa` and `B = Wb`. A
[direction](Mhd/Frontiers/RankOneKypStrictTangent.lean) varies those, the
frequency and symmetric storage. The two endpoint differentials share the
same matrix up to the speed drift. The unrestricted image is every symmetric
matrix. Fixing the diagonal and retaining only entries 01, 02, 13 and 23
restricts the image to two symmetric blocks in order (0,3 | 1,2).

For nonnegative speed opening δ the [full tangent minimum](Mhd/Frontiers/RankOneKypStrictTangentPrice.lean)
is `αδ + βη + γm`. The optimal endpoint differential is unique. Its preimage
can use the four entries above plus a single fixed diagonal mode for all rays.
The [sparse minimum](Mhd/Frontiers/RankOneKypStrictTangentBridge.lean) agrees
at η = 0. For δ = 0 and η > 0 the excess is `Pη`, where `P > 1225.94` is twice
the nuclear norm of the off-block penalty after congruence by a factor of the
stationary multiplier. The [completion proof](Mhd/Frontiers/RankOneKypSparsePremium.lean)
includes singular blocks. For δ, η > 0 the excess lies strictly between zero
and `Pη − 119.7 min(δ,η)`. Thus adding two axis prices overestimates the cost.

[Strict recovery](Mhd/Frontiers/RankOneKypStrictTangentRecovery.lean) uses
`(δs + s², ηs, ms + s²)` for δ, m ≥ 0 and η > 0. For storage, scaled rotations
and frequency affine in s, the two tangent minima are exactly the infima of
cost derivatives over eventually feasible paths. On `δ = m = 0, η = 1`, one
five-coordinate path eventually costs less than `J★ + 1778s`. Each fixed
four-coordinate path eventually costs more than `J★ + 3000s` when feasible.
The latter cutoff can depend on the direction.

### Sparse infimum with moving witnesses

Let `V₄(η)` be the real strict infimum over the four entries, at ratio
`1 + η²`, pencil parameter `4/3 − η` and margin `η²`. Both rotation signs
are free. The [nonlinear comparison](Mhd/Bridges/RankOneKypSparseAsymptotic.lean)
proves

```text
lim (η ↓ 0) (V₄(η) − J★) / η = β + P ≥ 3003.28.
```

For every `c < P`, one fixed five-coordinate direction gives strict trials
with cost below `V₄(η) − cη` for all sufficiently small positive η. The sparse
feasible set is nonempty there. In particular `c = 1225.94` works.

The proof [folds signs](Mhd/Frontiers/RankOneKypStrictSignFold.lean) by unitary
conjugation. The finite search box and terminal uniqueness then
[localize](Mhd/Bridges/RankOneKypSparseLocalization.lean) every near-optimal
sequence. Divide the actual terminal endpoint by η. Continuity makes this
matrix [tangent feasible](Mhd/Frontiers/RankOneKypSparseLimit.lean) after an
arbitrarily small relaxation of the margin. The [finite growth estimate](Mhd/Frontiers/RankOneKypSparseMoving.lean)
bounds the cost increment from below by the multiplier pairing minus
`40 trace(endpoint)² + 1024η²` on the local ball for small η. The proof
requires no bound on the design difference quotient.

The cutoff is existential. This argument leaves open a numerical cutoff,
a uniform second-order remainder and the matching nonlinear lower bound for
full storage. The slope is for real infima. Neither extracted checker needs
to represent an entire path.
