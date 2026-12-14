# Max research synthesis

Working synthesis, updated 2026-12-02. It draws on 49 and subsequent
circuit and remeshing proofs.

## Long-term aim

Make Max an electromagnetic material and accounting layer that coupled solvers can rely
on for a specific current, heat, work, or field claim. A caller should be able to
identify the physical model and units behind an accepted number, which loads or
histories it covers, and what the check costs. The current circuit model provides a
setting for testing that interface on steady continuity, heat, and signed work. The
changing-mesh work identifies the additional obligations for time-dependent fields.

The working architecture uses exact registrations of original coordinates, orientations,
metrics, and permitted model changes. Numerical methods can propose witnesses in their
own coordinates. A bounded checker relates those witnesses to the registered physical
claim. Lean states that claim and proves its mathematical conditions. Charon and Aeneas
connect selected Rust acceptance paths to those conditions.
[Current circuit contract](../README.md#constitutive-law-and-units) ·
[Existing proof coverage](../proofs/README.md)

## Decisions the evidence supports

### Certify the output in the original problem

Give load compatibility, uniqueness of the requested output, and error amplification
separate checks. A field inverse can lose its margin while a target remains recoverable.
A target inequality can also hold at a frequency where the original load has no
solution. The closed-band controls expose that case. At the right endpoint
of the supported-band control, the retained equation is solvable. The omitted original
row requires $0=1$ there, making the full system inconsistent. gives the
corresponding accounting lesson. On the reweighted circuit, the candidate has heat
error $65/544$ W and objective gap $1/1088$ W. Heat and signed work need evidence for
their own output on the replacement circuit.
[Band controls](../proofs/Max/Contact/BandResidualTargetRegressions.lean) ·
[Supported endpoint controls](../proofs/Max/Contact/SupportedBandTargetRegressions.lean) ·
[Heat and work controls](../proofs/Max/Heat/CandidateHeatRegressions.lean)

For a local claim, record the residual used by the correction, the coordinates the proof
reads, and the full residual used in the error bound. the root control checks exact
cancellation on two original rows. checks a positive attenuating prefix tail,
including original row and halo binding, with separate tail and evaluation gains.
These have captured Rust acceptance for their bounded models. Full-model admission,
original-load compatibility, and construction and norming of the full residual have
their own costs. [Exact cancellation](../proofs/README.md#common-targets-across-passive-exteriors)
· [Positive prefix tail](../proofs/README.md#positive-local-tails-on-attenuating-paths)

For a fixed steady replay on a registered layer path, sum `faceHeat` over
the registered internal faces. With nonnegative port inflows and zero
internal motional voltage, this heat lies in
$D^2/R\le H\le(a+b)D-Rab$ and the traces satisfy $a\le D/R\le b$ for
total resistance $R>0$ and voltage drop $D$. A newly constructed steady
series circuit with one or two positive layer resistors realizes any
rational tuple $(a,b,R,D,H)$ with $R>0$ satisfying the trace and heat bounds.
The two steady controls share their entire terminal current–voltage
relation and differ by 1 W on the layer.
[Replay bounds](../proofs/Max/Heat/CollapsingLayerHeat.lean)
· [Realization](../proofs/Max/Heat/CollapsingLayerHeatReplay.lean)
· [Terminal controls](../proofs/Max/Heat/CollapsingLayerHeatControls.lean)

### Preserve the original constraints when compressing

Use compression after establishing which seam equations and work rows describe the
original feasible fields. In and, signed incidence and connectivity of each
edge's patch occurrences govern gluing. The full three-wedge control has positive
minimum curl energy on its prescribed work fiber. Removing its seam closure admits a
zero-energy field for the same work. At fixed traces, the images of zero-trace work
determine what can be eliminated privately and what must be exchanged. The captured
Whitney verdict checks registered tables. A compact elimination front still needs an
argument that it preserves the original constraints and stays within fill and
coefficient budgets. [Cyclic controls](../proofs/Max/Whitney/WhitneyPatchGraphRegressions.lean)
· [Work exchange](../proofs/Max/Heat/PatchWorkExchange.lean) ·
[Captured verdict](../proofs/README.md#whitney-seam-verdicts)

For a fixed coarse space intended to work at arbitrary contrast, certify the base and
penalty forms on the same split. the two-slab control shows why the coupled coarse
direction matters. With it, Lean checks both form bounds on the declared finite model.
The next issue is whether a chosen coarse-space rule keeps its constants and size under
refinement. [Two-form control](../proofs/Max/Whitney/CoarseSplitSlabs.lean) ·
[Rank obstruction](../proofs/Max/Whitney/CoarseSplitRank.lean)

### Treat histories and representation as separate obligations

Register an outage receipt against a labeled terminal boundary and a
failure model. When patches meet exactly at their terminals, each realized
pair of partitions composes by ordinary join. Under independent outages,
the two boundary laws determine the glued law by summing products over
those joins. A small menu can retain the original receipt and join the
admitted wiring history into each query.
On a fixed four-terminal path, two original reads agree at $3/8$ while
their joined read differs by $1/40$. For a reduced tree, physical pair
wiring reads recover the effective edge retentions through a checked path
matrix. Choose the profile with both arithmetic and query-work bounds.
[Physical gluing and menu coverage](../proofs/Max/Heat/OutageReceipt.lean)
· [Exact collision controls](../proofs/Max/Heat/OutageReceiptControls.lean)
· [Tree decoder](../proofs/Max/Heat/OutageTreeReceipt.lean)

When patches share a failure environment, take products within each
conditionally independent state and average using the common prior.
The exterior's conditional wiring law, including its private failures,
must agree across all environment states with the same visible label.
A reusable receipt for this coverage must determine the prior-weighted
responses for each visible fiber. A table of those responses suffices.
Positive fully visible states already require one linear field per
state on a fixed one-edge patch.
The parity controls preserve every pair law but change three-patch
service, so pairwise checks leave a real integration gap.
[Conditional coverage](../proofs/Max/Heat/ConditionalOutageReceipt.lean)
· [Exact shared-failure controls](../proofs/Max/Heat/ConditionalOutageReceiptControls.lean)

Bind a finite block-chain replacement to its initial law, horizon and
observable. With detailed balance, subtracting the calibrated chain's
two-step return probability from the fine chain's gives the stationary
mean squared difference between hidden-to-block rows and their calibrated
block rows. For the registered stationary start, the verified whole-history
bound is quadratic in the horizon and linear in that defect. Equal
calibrated rows and identical two-transition
histories can give opposite three-transition decisions. For a specific
hitting target, backward killed propagation gives the exact event gap.
The eight-transition fixture passes its block-1 hitting tolerance from
stationarity conditioned on block 0. The same query exceeds the tolerance
from hidden state 0, and an adjacent-flip event separates the full
conditional histories.
[Return calibration](../proofs/Max/Arithmetic/FiniteReturnLumping.lean)
· [Stationary receipt](../proofs/Max/Arithmetic/FiniteReturnHistoryReceipt.lean)
· [Equal-evidence control](../proofs/Max/Arithmetic/FiniteReturnEvidenceControls.lean)
· [Target controls](../proofs/Max/Arithmetic/FiniteReturnHittingControls.lean)

An equilibrium receipt for signed stoichiometric monomials must bind the
coefficient domain. For positive rational constants, each input-prime
valuation gives an integer image condition. Cycle closure in the
mass-balanced control allows positive real activities, while the odd
$2$-adic valuation supplies an exact rational obstruction. Prescribing a
conserved total adds an independent feasibility constraint. The
fixed-total control forces $(4a+1)^2=17$ in a system whose monomial
equation alone admits rational activities.
[Valuation criterion](../proofs/Max/Arithmetic/RationalEquilibrium.lean)
· [Factorizing reference checker](../proofs/Max/Arithmetic/RationalEquilibriumPrimeReceipt.lean)
· [Cycle and conserved-total controls](../proofs/Max/Arithmetic/RationalEquilibriumControls.lean)

For factoring-free verification, bind a supplied coprime basis to the
reduced numerators and denominators with exact division. Each atom must
be greater than one and avoid proper perfect powers. Composite atoms
such as $72=2^3 3^2$ can supply exact exponent vectors, since their
prime multiplicities have gcd one. Reuse the validated basis for
integral image tables and modular obstructions. The controls refuse
an overlapping basis and a perfect-power atom that would otherwise
admit a false parity obstruction.
[Coprime-basis criterion](../proofs/Max/Arithmetic/RationalEquilibriumCoprime.lean)
· [Factoring-free receipt](../proofs/Max/Arithmetic/RationalEquilibriumCoprimeReceipt.lean)
· [Exact replay controls](../proofs/Max/Arithmetic/RationalEquilibriumCoprimeControls.lean)

For directed redistribution, separate graph-level reserve universality
from evidence for one named transfer. Exact reserved endpoints and
coordinatewise prefix minima certify a compact firing word. A checked
barrier binds reduced counts to the original endpoints and a registered
integral kernel generator. The first quota crossing excludes every
successful word, including count vectors with additional periods.
On amounts $(3,5)$, reserve $(0,5)$ leaves an enabled first move for
every nonzero canonical script, yet one legal prefix exhausts its
options. The recovered witness is a failed named transfer and a
counterexample to universality of that reserve.
[Compact schedule](../proofs/Max/Arithmetic/DirectedRedistributionSchedule.lean)
· [Count barrier](../proofs/Max/Arithmetic/DirectedRedistributionBarrier.lean)
· [Canonical controls](../proofs/Max/Arithmetic/DirectedRedistributionControls.lean)

On strongly connected support, check one positive kernel vector and a
Bézout row to validate the period for the integer kernel. With the actual
coordinate cap $R_v<d_v$, a failed reserved transfer between
lattice-equivalent endpoints yields a reduced remainder.
Repeatedly truncating by the period preserves the deficit
inequality and gives a witness in the period box. In the $(2,1,2)$
cycle, reserve $(1,0,0)$ fails and the same chip at vertex $2$ suffices.
[Period registration](../proofs/Max/Arithmetic/DirectedRedistributionPeriod.lean)
· [Capped phase criterion](../proofs/Max/Arithmetic/DirectedRedistributionCappedPhase.lean)

For collective fracture under prescribed scalar displacement, bind the
current spring identities and compare all new cracks at the same
input. A rational candidate supplies a feasible upper bound. A complete
binary cover with exact Dirichlet or balanced-stress leaves supplies a
global lower bound. Check both stress offsets on undecided springs and
authenticate the anchor box before clipping. On the two-spring control,
the best root stress bound is $3/16$ and a complete cover certifies
the optimum $7/32$. The three-spring control verifies improvement at
two parallel ruptures despite every singleton raising the energy.
The parallel-spring family proves a first improving group of any size.
[Stress leaf](../proofs/Max/Fracture/CollectiveFractureStress.lean)
· [Complete cover](../proofs/Max/Fracture/CollectiveFractureCover.lean)
· [Parallel-spring family](../proofs/Max/Fracture/CollectiveFractureParallelScore.lean)

For a rational affine planar motion, verify positive face determinants
and complete boundary incidence throughout the closed step. Reconstruct
every inherited pair scope and require the cross child when a group
splits. A positive boundary leaf verifies its strict predicate across
the whole slab. A replayed nonincident contact suffices to refute the
boundary condition. The 19-vertex ear control checks constant positive
face determinants alongside two contacts at $3/8$.
[Inherited cover](../proofs/Max/Remeshing/MovingPlanarCoverage.lean)
· [Rational contact replay](../proofs/Max/Remeshing/MovingPlanarContactReplay.lean)
· [Irrational first contact](../proofs/Max/Remeshing/MovingPlanarAlgebraicContact.lean)

An accepted boundary cover gives injectivity on registered vertices
and open edge parameters at every real step time. The disk-level claim
requires the complete reference boundary and its incidences to be
identified with the registered graph. The exact sign cover
adapter retains both endpoint sections using the polynomial guards
$t$ and $1-t$. It consumes supplied verified root counts for nonzero
polynomials and preserves the signs of identically zero predicates.
[Boundary embedding](../proofs/Max/Remeshing/MovingPlanarBoundaryEmbedding.lean)
· [Closed-step sign cover](../proofs/Max/Remeshing/MovingPlanarEventCover.lean)

Both the fracture and moving-boundary checkers enforce complete
inherited scopes. Fracture takes the minimum of competing branch
lower bounds and compares it with a feasible upper score. Boundary
replay conjoins the verified exclusions across pairs and times.
[Fracture cover](../proofs/Max/Fracture/CollectiveFractureCover.lean)
· [Boundary replay](../proofs/Max/Remeshing/MovingPlanarBoundary.lean)

For a changing mesh, certify the actual source step followed by the selected transfer on
each legal edge. A full-space gain must cover every allowed arrival, including modes
introduced by refinement and defects injected after a mesh change. and give
Lean phase and suffix bounds. also has a growing legal return with strict per-step
CFL, primal curl commutation, and mass-contractive transfers. Keep the signed work ledger
alongside the nonnegative error bound. The ledger retains terms that can cancel, and
each defect receives the suffix bound from its own arrival space.
[Recurrent metrics](../proofs/README.md#recurrent-phase-metrics) ·
[Typed remeshing and exact controls](../proofs/README.md#physical-energy-through-remeshing)
· [Signed defects](../proofs/README.md#signed-defects-on-a-transported-neutral-line)

Give scalar helicity its own coarsening check. Bind the signed potential–curl
form to the original registration, then test helicity on each declared mode
and each distinct pair sum. The periodic shear preserves signed integrated
curl and reduces the integral of the squared magnetic field. Each detail
preserves helicity alone, while the joint fine-minus-coarse helicity is $-2st$.
Even with the retained samples, one fixed rational linear read leaves that
term unresolved.
Once the first transfer has passed on its declared source modes, use its
target helicity form as the source form of the second check. Check the
actual image modes, or reuse an accepted check for the same second transfer
and forms if its checked span contains every image mode. The two-transfer
control shows why this span check matters.
[Scalar and composition certificates](../proofs/Max/Whitney/MagneticHelicityCoarsening.lean)
· [Periodic and composition controls](../proofs/Max/Whitney/MagneticHelicityCoarseningControls.lean)

Bind an exact dyadic steady replay to the original cell equations before
checking its word representation. A rational steady solution may have a
non-dyadic potential even when its current and heat are integers. A row
over an odd residue ring can prove that every dyadic precision fails.
A finite search budget supports a separate unresolved outcome. The
parallel-path family shows that a terminal conductance gives no uniform
fixed-grid error bound when the interior size can grow.
[Steady row and modular replay](../proofs/Max/Heat/SteadyDyadicReplay.lean)
· [Sharp grid controls](../proofs/Max/Heat/SteadyDyadicReplayControls.lean)

Allow a batch of ideal capacitor averages to replace the ordered stages
for endpoint and total-loss claims if its overlap masses pass the exact
cross-products. Retain the stages for per-stage accounting. Even with a
common endpoint, the stage that acts first can claim energy in a direction
both stages would remove. The checked difference is exactly that energy.
[Averaging and loss identities](../proofs/Max/Contact/ContactHeatBatchReset.lean)
· [Commuting stage controls](../proofs/Max/Contact/ContactHeatBatchResetControls.lean)

Register a thermal coupling law before certifying balance of parallel
temperature channels. Under the checked square-conductance law, symmetric
drives reveal the same electrical readings and common temperature rate
for every cross-cooling coefficient. An exact onset comparison decides
whether unequal equilibria exist, and a lane perturbation exposes the
opposite drifts hidden by that calibration. A finite-time gain claim needs
the transverse evolution along the admitted schedule.
[Onset decision](../proofs/Max/Heat/Electrothermal.lean)
· [Symmetric and perturbed controls](../proofs/Max/Heat/ElectrothermalControls.lean)

At neutral returns, a registered finite relay material can resume from
its ordered staircase of active relays. The current weighted sum can
hide distinct future outputs. Positive weights make the staircase a
minimal exact restart state in cardinality. Bind the checkpoint to
replay of the supplied prefix and to its registered thresholds and weights.
[Reachability and restart lower bound](../proofs/Max/BackwardEuler/RelayMemory.lean)
· [Equal-current-read controls](../proofs/Max/BackwardEuler/RelayMemoryControls.lean)

For convex material interpolation with uncertain gradients, verify one
common corrected table on the original drives. A rational acceptance
replays all ordered pairs and all original boxes. An exclusion can bind
an original duplicate-drive conflict or certify a positive box minimum
of a balanced cycle mixture. In the three-site control the mixture
rejects at $3/200$ and every simple cycle of length two or three admits
a correction that makes its weight negative. A separate boundary control
accepts at equality.
[Finite checker](../proofs/Max/Whitney/ConvexGradientInterpolation.lean)
· [Exact rational controls](../proofs/Max/Whitney/ConvexGradientInterpolationControls.lean)

A rational input can force an irrational interpolant at the sampled
gradients. The 29-site control uses a balanced zero-margin objective
whose positive edges to pinned sites force the cube-root correction.
Use an exact algebraic acceptance path when the supported input class
includes this case. If the evidence search reaches its resource bound,
report the input as unresolved. A general polynomial size bound for
rational rejection records remains open.
[Exact cubic control](../proofs/Max/Whitney/ConvexGradientInterpolationCubic.lean)

Check whether the requested guarantee fits the proposed witness language before
investing in a general checker. In the seven-completion fixture, attaining the
rational threshold requires an irrational common vector factor. realizes bounded
rotation and reset on assembled, genuinely changing Whitney meshes. A finite descending
quadratic maximum with a positive physical lower comparison is impossible on a finite
causal refinement retaining both choices at each reachable phase. That example mixes
disjoint mesh components. A radical expression gives a finite witness for the abstract
rotation-reset menu. uses registered unloaded synchronized Maxwell steps
followed by mass-contractive transfers with separate electric and magnetic blocks that
commute with primal curl. Every phase can reach every other phase by a legal path.
Each transfer preserves the magnetic observation in the anchor space, which resolves
every magnetic coordinate at the anchor. With the checked adjoint and Riesz identities,
each full edge evolves observed flux and circulation together by an invertible shear.
The theorem excludes a common fixed section from the span of future-product kernels
at any phase where the section is nonzero. The copied-edge control prices a locality
constraint that can already defeat norm-one coarsening.
[Exact vector threshold](../proofs/Max/Contact/VectorTargetRationalThreshold.lean) ·
[Assembled obstruction and gain](../proofs/README.md#rotation-and-reset-on-changing-whitney-meshes)
· [Recurrent observation theorem](../proofs/Max/Remeshing/RemeshingRecurrentObservations.lean)

 holds the sharp physical squared gain at $17/16$ while the number of
explicit quadratic pieces grows toward neutrality. At sharp comparison,
the active rows of every minimum-axis phase must cover separated pulled-back
reset directions. A large memory graph still faces that local count. A
bounded rational polygon replay and a compact radial rule serve different
registered action structures. The radial rule checks a full physical mass
split and a descending residual block. A sector lift alone can coexist with
unbounded growth. Count semantic pieces, encoded bytes, and replay work
separately. An exact continuation function can also need more pieces than
an outer envelope with the same sharp gain.
[Damped word gain](../proofs/Max/BackwardEuler/AttenuatedRotationReset.lean) ·
[Exact continuation](../proofs/Max/BackwardEuler/AttenuatedOrbitEnvelope.lean) ·
[Full-space structural witness](../proofs/Max/Remeshing/RemeshingRadialCertificate.lean)

 makes exact exterior copying a mesh-pair decision. First check that the
physical coarse and fine masses admit norm-one coarsening preserving every
coarse-cell flux and its induced circulation. Once the mass adjoint passes,
its projected detail rows decide which unchanged edges a feasible map can
copy. A connected tensor strip with one proper boundary split needs radius
$2N+3$ and has a positive copy gap proportional to $4^{-N}$. The additional
field input for its rank-one correction is local while its writes are global.
Record the write footprint separately from field reads, static preparation,
and replay. A relaxed gain contract needs its own physical bound and exact
copy and curl conditions.
[Exact halo criterion](../proofs/Max/Remeshing/RemeshingWriteHalo.lean) ·
[Assembled strip](../proofs/Max/Remeshing/RemeshingWhitneyWriteHaloStrip.lean) ·
[Restricted correction gain](../proofs/Max/Remeshing/RemeshingRelaxedCopy.lean)

An admitted tensor Whitney split on an annulus can give a fine midpoint
gradient nonzero coarse period while preserving every face circulation.
An exact period guarantee therefore has its own gain cost. Price it in the
original mass by adjoining the signed period row to the copied rows. When
the copied rows leave the period free, a harmonic component can strictly
lower the minimum lift energy. [Annulus control](../proofs/Max/Remeshing/RemeshingWhitneyAnnulusPeriod.lean)
· [Sharp lift criterion](../proofs/Max/Remeshing/RemeshingWriteHaloPeriod.lean)

In the vacuum midpoint time edge, harmonic amplitude persists through the
fine step, while literal inner-loop circulation can evolve. The nonclosed
annulus replay separates them exactly at `1` and `44/53`. Each typed coarse
return preserves its declared row and checks the same original curl, signed
flux, Gauss and gain contract. [Native admission](../src/whitney_remesh/annulus.rs)
· [Assembled proof](../proofs/Max/Remeshing/RemeshingWhitneyAnnulusTimeEdge.lean)

For the registered square-and-diamond fixture and successful reservations,
the captured public verifiers and typed returns give the assembled signed
fields and observation triples for both exact midpoint trajectories. The
laws apply to the decoded return at the submitted excess. [Source replay](../proofs/Max/Whitney/WhitneyAnnulusReplay.lean)

 composes complete section relations given condensed mean and
stiffness rows. An interior elimination proof must justify those inputs.
The singular projection control has positive stiffness. Matching outward
conormals with positive impedances forces the shared trace to vanish. In
the abstract Jordan chain with an affine source and passive exterior, the
squared first trace coordinate divided by `2⁻⁴ᴺ` equals `N²/4`. The
embedded endpoint remains open.
[Collar relations](../proofs/Max/Remeshing/RemeshingWhitneyCollarRelation.lean)

 derives the two Green identities from the finite midpoint incidence
and symmetric cell stiffness. The cutoff test uses all internal rows,
including those at zero trace. For dilation `s > 1`, once every cell's
restricted form passes its two-dimensional PSD check with a common
cutoff that is zero at entry and one at exit, the complete relation satisfies
`s⁴ S_out ≤ S_in`. Paths share the trace and conormal at a common section
index, and a passive terminal state propagates the bound back through
changing section widths. Physical assembly must bind each index to its
ordered midpoints. The signed energy estimate takes the grouped
directions as inputs. The captured checker replays a supplied rational
cell fixture, and the six supplied affine source equations have a checked
left-null inconsistency. An embedded application needs original-mass
projection, both curl columns, and compatible source and cap equations.
Bind the signed period to the grouped row and cap energy to terminal
supply to obtain the terminal observation bound. The quartic gain
bound also uses a source bound, the period-to-gain bound, and the size
comparison. Their combined prefactor must be uniformly bounded along
a shrinking family. An admitted family visible to the signed row
remains open.
[Cutoff](../proofs/Max/Remeshing/RemeshingWhitneyCollarCutoff.lean) ·
[Typed transfer and extracted PSD](../proofs/Max/Remeshing/RemeshingWhitneyCollarTransfer.lean) ·
[Exact controls](../proofs/Max/Remeshing/RemeshingWhitneyCollarObstructions.lean)

 characterizes when retained state can recover declared future rows.
The exact rational control has equal observed rows and a direction
visible only at the changed target. The future rows factor through the
reachable state exactly when they vanish on the current encoder's kernel.
On a finite-dimensional reference space, their rank on that kernel is the
minimum linear memory dimension. For a positive semidefinite original
form, a stationary section gives the minimum-energy lift. The additive
charge uses stationary sections for the current encoder and the future
rows restricted to its kernel. Keep a literal circulation readout distinct
from harmonic amplitude through evolution.
[Retained observation proof](../proofs/Max/Remeshing/RemeshingObservationMemory.lean)

 distinguishes a declared finite schedule from reusable observation
memory. On a finite-dimensional direction space over a characteristic-zero
field, a linear advance satisfying the midpoint equation at one nonzero
duration has the generator's unrestricted observation kernel. A declared
schedule composes checked factors on reachable ranges. Its affine readout
adds the physical row evaluated at the stationary reference base.
[Midpoint closure](../proofs/Max/Remeshing/RemeshingMidpointObservability.lean) ·
[Certified schedule](../proofs/Max/Remeshing/RemeshingScheduledObservation.lean)

For the weighted Maxwell path with nonzero couplings and zero total
flux, repetitions of one nonzero midpoint duration give independent
endpoint reads through the sector dimension. The lifted memory bound
uses specified global force, curl, Gauss, flux, readout, and coarse
projection identities. The archive supplies their geometric
derivation for the graded reflected family.
The rational annulus has a hidden oscillator in the homogeneous fine
Gauss fiber. It has zero coarse projection and can change the next
literal loop by `−9/143` from a state with zero current loop.
[Endpoint memory](../proofs/Max/Remeshing/RemeshingMidpointChainObservability.lean) ·
[Annular memory](../proofs/Max/Remeshing/RemeshingWhitneyAnnulusMemory.lean)

For approximation, measure signed error on the original trajectory.
The remaining energy is the total budget minus the minimum affine
quotient charge. Along one word, a uniform bound on the signed row
applied to the generator bounds the change over an elapsed time
window. For a fixed generator the scalar modal multiplier for any
word is Lipschitz in frequency with constant the total absolute
duration. Applying this estimate to physical rows needs an
original-energy modal representation and uniform row bounds.
[Signed error and drift](../proofs/Max/Remeshing/RemeshingScheduledObservation.lean) ·
[Modal words](../proofs/Max/Remeshing/RemeshingMidpointModalWord.lean)

The contrast-16 fan checks the broken constant detail loads on its
isosceles split parent. The reciprocal-weight midpoint reconstruction has
zero cell means and matches the checked original-mass projection, giving
exact radius two. The same mesh at uniform material fails original curl
admission. Use midpoint reconstruction to propose original-coordinate rows
for the registered checker. A single-turn active cycle with zero outer
residual moments and at most one source sector has at most four sectors
under the cycle's spoke matching equations.
[Exact fan replay](../proofs/Max/Remeshing/RemeshingWhitneyScalarFan.lean) ·
[Midpoint moment bridge](../proofs/Max/Remeshing/RemeshingWhitneyScalarCR.lean) ·
[Single-turn cycle bound](../proofs/Max/Remeshing/RemeshingScalarCycle.lean)

### Prove the verdict a caller receives

Register complete stencils, owners, orientation, and arithmetic limits at admission.
Replay exact products and comparisons on that registration. Record which parts each
witness depends on so an edit can trigger the checks it affects. shows why the proof
must reach the public verdict, including decoded widths, reservation order, and the
first error's payload. The Whitney capture takes geometry and chart registration and
allocator outcomes as premises. Any guarantee about work performed needs its own
evidence. Where the mathematics distinguishes them, the interface should give exact
refutation, incompatible input, and resource or witness refusal distinct meanings.
[Verdict capture and its premises](../proofs/README.md#whitney-seam-verdicts)

## Next decisions

| Decision | Evidence that would move it forward |
| --- | --- |
| Can an existing circuit admission certify a budget on signed heat change before a new solve? | Bind the observation row, exact positive resistance edit, and old steady replay through the sparse edit path. Test a passing change cap, stale binding, and a cap too loose to settle the change budget. For a budget on replacement heat, add the old replay's signed heat on the same row before comparing with the budget. Test an unchanged circuit with positive heat against a budget below that heat. Account for arithmetic width and work in the old replay, edited faces, and observation row. [Sparse edit acceptance](../proofs/Max/Heat/ResistancePatchSound.lean) · [Heat change cap](../proofs/Max/Heat/SteadyHeatReflection.lean) |
| Can the admitted local target profiles extend beyond paths? | Pick a branched or cyclic assembly with registered interfaces. Show that complete seam and owner checks recover the original rows and that one common target witness binds across the declared exterior class. Check a bound for compatible loads in the original metrics. Include a permitted remote change and an omitted-seam control. Price the initial model check separately from reuse and full residual evaluation. [Record binding](../proofs/Max/Whitney/ExteriorTargetRecord.lean) · [Graph gluing](../proofs/Max/Whitney/WhitneyGraphKernelSoundness.lean) |
| What should the first captured time-dependent transfer claim cover? | Bind the exact annulus midpoint and its typed coarse return to the assembled energy proof. For a finite menu, also bind admissible starts and stops and check the ordering of each step and transfer. The Lean path theorem supplies the consequence once those checks are tied to execution. [Typed path theorem](../proofs/Max/Remeshing/RemeshingPhaseCertificate.lean) |
| Which gain witnesses should the first executable profiles admit? | Capture a bounded rational polygon replay for a registered rotation/reset menu, with explicit count, encoded width, temporary width, and work limits. Check a radial witness by its full mass split and actual whole-edge action identities. Distinguish resource refusal from an exact cap exclusion, and distinguish sharp gain from an exact continuation query. [Structural binding](../proofs/Max/Remeshing/RemeshingRadialCertificate.lean) |
| Which source boundary comes next for exact coarsening? | Capture the replay of the bounded planar writer against a typed registration premise. Its success should establish the assembled projection equation, both curl checks, the release mask, and the exact detail slack. The documented `whitney-remesh` profile covers the row admission, row application, and two-by-two slack kernels. Extending that profile to the full replay should preserve its arithmetic and first-failure order. [Native replay](../src/whitney_remesh/replay.rs) · [Current extraction profile](../proofs/README.md#sharp-gain-under-a-bounded-whitney-write-halo) |

Two other circuit results are ready as proof inputs. Given feasible port flow, ideal
shorts distinguish an incompatible voltage drive from an existing state with a
nonunique branch readout.
Integer rounding with an exact winding row can require changing an otherwise frozen face
even when the original balances and winding are integral. An implementation decision
needs to specify which short readouts it promises and which extra writes a rounding
repair may authorize. [Ideal shorts](../proofs/README.md#ideal-short-circuits) ·
[Integer winding controls](../proofs/README.md#integer-face-currents-with-a-winding-constraint)

## Keeping this current

Keep one entry per decision and attach the intake number as provenance. Update the entry
when a result changes a hypothesis, an exact control rules out a proposed inference, a
public acceptance path is proved, or a measured cost changes the feasible design. Keep
replay commands and theorem inventories in the proof index.
[Proof index](../proofs/README.md)

For each update, record the claim and its scope, the strongest available evidence, the
remaining boundary, and the next check that could change the decision. Use report
evidence, a Lean theorem with named controls, and captured Rust acceptance as distinct
descriptions. A captured claim should name the covered path and its remaining trusted
inputs. Record cost with the model size and profile, and say whether it covers
preparation, admission, replay, or per-use evaluation. An exact counterexample should
name the claim it defeats and retain its input and observation conventions.
