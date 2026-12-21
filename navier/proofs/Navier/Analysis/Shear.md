# Optimal energy in a shear-flow sensor

Take the maintained velocity (A sin z, 0, 0) on the periodic 2π cube,
viscosity one, and physical time t. The perturbation equations are
linearized, with no perturbation of the sustaining force. The input has
kinetic energy at most one. Measure the energy in the streamwise velocity
of the Fourier pair ±(0,1,1).

[ShearFlow](ShearFlow.lean) defines the full integer lattice, real-field
symmetry, incompressibility, pressure projection and evolution on the
observation slab. The energy bound applies to every finite partial sum
of squared coefficients, divided by two. The result optimizes over
admissible Fourier trajectories. It needs neither a truncation assumption
nor well-posedness for every initial condition. There is no claim here
about nonlinear transition, physical-space synthesis of arbitrary data,
or a sharp finite-time gain for the total perturbation energy.

## Why only three inputs matter

The streamwise wave number is zero, so transport by the mean vanishes
and the shear force is already transverse. In either phase the observed
coefficient u couples only to the vertical velocities v,w at (0,1,0)
and (0,1,2). Their decay rates are 1 and 5. Solenoidality adds a
component −2w to the second roll, so the least input cost in that phase
is u² + v² + 5w². With x = exp(−t) the exact output row is

    x² u − (A/2)(x − x²) v − (A/6)(x² − x⁵) w.

[ShearTime](ShearTime.lean) derives the row and sharp residual bounds
for the scalar equations at amplitude 12. The full response rescales
both vertical inputs by A/12. [ShearWitness](ShearWitness.lean) restores
the outgoing streaks at vertical frequencies −1 and 3 and the conjugate
waves. [ShearResponse.sharp](ShearResponse.lean) proves attainment of
the squared dual norm at every nonnegative time and every real A.

## What is certified

- [ShearDesign](ShearDesign.lean) places the critical magnitude strictly
  between 7.61432750 and 7.61432752. At onset, time zero ties one later
  time. Above it the unique winning time increases with magnitude.
  Below it every positive time loses to zero.
- At A = 12, [benchmark](ShearResponse.lean) puts the winning time in
  (0.64829497290, 0.64829497291) and energy in
  (2.359260612923, 2.359260612924). The loss is at least twice the
  squared distance in x to the winning coordinate. [ShearPeak](ShearPeak.lean)
  checks the initial dip and the loss of more than 0.04295 in optimized
  energy if the second roll is dropped.
- [ShearSweep.verified](ShearSweep.lean) checks all 25 integer amplitudes
  from 8 through 32 in the Lean kernel. Each row (A,l,h,n) bounds the
  unique winning x by (l/2⁶³,h/2⁶³) and its energy by
  (n/10¹²,(n+1)/10¹²). Growth of the stationarity function on the
  winning branch makes two endpoint signs sufficient. Rounding down
  each power costs at most one grid unit per multiplication.
- The separate [capture bridge](../UnitSignCapture/Shear.lean) binds
  the exact degree-ten margin to the Aeneas unit sign checker. It
  replays the amplitude-12 payload as execution regressions. The proof
  of the numerical benchmark and the table are independent of those
  executions. The fast Rust fixed-point implementation is a test
  companion to the Lean predicate and has no extraction proof.

## Reproduce

For the linear benchmark alone, run the following from the repository root.
The [combined check](../../Verification.md#verify-the-shear-bounds) also covers
the nonlinear trials, captures and cross-language tests.

```sh
(cd proofs && lake build +Navier.CyclicTail.AnalysisAudit +Navier.UnitSignCapture.Shear)
cargo test --locked -p navier-arith --test shear_response
cargo test --release --locked -p navier-arith --test shear_response -- --include-ignored --nocapture --test-threads=1
```

The [Rust benchmark](../../../crates/navier-arith/tests/shear_response.rs)
prints rows in Lean order, outside the timed region. Searches use floating
point to propose candidates. The fixed-point path checks the two slope
signs and both energy inequalities with bounded unsigned products.
The independent Bernstein path builds a positive cover for the upper
margin and refutes nonnegativity of the lower margin at a rational point.

A local Apple M3 Max release run with rustc 1.100.0 gave these medians
over five batches, each normalized to one 25-amplitude sweep.

| Calculation | Microseconds |
| --- | ---: |
| Floating-point closed row search | 0.56 |
| Fixed-point replay of prepared rows | 1.03 |
| Search with fixed-point replay | 3.29 |
| Shared three-component RK4 adjoint search | 48.56 |
| Bernstein cover proposal, 560 leaves | 169,198 |
| Bernstein and rational point replay | 99,133 |

RK4 shares one trajectory, uses a step of 1/2048, and searches the
positive peak after the initial dip. At that step and half that step,
both time and energy agree with the proposals within 3 × 10⁻¹².
RK4 estimates the peak without a rigorous exclusion. The fixed-point
path returns a decay-coordinate interval, with time given by −log x.
Timings exclude builds and Lean checking. This compares two algorithms
for the same reduced sensor. It measures neither a full flow simulation
nor the cost of discovering the reduction.

## The advecting (1,1,n) chain

 changes the sensor to ±(1,1,1) and divides the observed pair
energy by 2/3. The following results concern amplitude 24. The peak
theorem for this chain is conditional.

- [ShearChainFrame](ShearChainFrame.lean) derives the rational stencil
  from the physical projection and proves the two-phase input budget,
  transpose pairing, link bounds and derivative seed costs. The wrong
  primal transpose preserves value and slope but changes curvature.
- [ShearShell](ShearShell.lean) compares bounded block trajectories on a
  closed time slab directly on both infinite half chains. The uniform
  bound matters even when every individual block is finite.
- [ShearChainReturn](ShearChainReturn.lean) uses both ends of the cut.
  A reverse retained trial localizes each cross term. The exterior
  contributes a separate sum of products. This estimates the optimized
  gain, not the amplitude seen by an arbitrary exterior input.
- [ShearChainEnvelope](ShearChainEnvelope.lean) proves the scalar bounds
  35 and 0.941 from the respective envelope formulas.
  [ShearChainPeak](ShearChainPeak.lean) proves uniqueness and separation.
  A continuous counterexample shows why signs alone cannot buy the
  quoted gap outside the time bracket.

[ShearChainTransfer](ShearChainTransfer.lean) states the remaining inputs.
`Evolution` needs localized rows, the physical pairing and derivative
identities, local regularity and the sensor envelope for late times.
`Row.localized_of_slabs` reduces localization to two bounded trajectories,
trace identities and integrability. Applying this to the actual system
still needs the dual evolution estimates and boundary Duhamel formula.
`FiniteChecks` concerns the exact compressed evolution. A numerical replay
must account for all slab errors and joins, including at the midpoint.

The [capture bridge](../HomPolyCapture/Meaning/ShearChain.lean) discharges
the three spatial caps at cutoff 20 and rejects the probe budget at 18.
Its `peak` theorem passes these caps to the analytic proof. The
[Rust regressions](../../../crates/navier-arith/tests/shear_chain.rs)
recompute reduced fractions independently. Only the existing unsigned
product gate crosses the extraction boundary.

```sh
(cd proofs && lake build +Navier.CyclicTail.AnalysisAudit +Navier.HomPolyCapture.Meaning.ShearChain)
(cd proofs && lake env cargo test --locked -p navier-arith --test shear_chain -- --include-ignored)
```

## Nonlinear correction for the (0,1,1) sensor

 returns to amplitude 12, viscosity one and physical time in [0,1].
The initial energy budget is ε². A real conjugate pair with streamwise
coefficient a contributes |a|². Exclude the spatial mean, keeping the
vertical waves (0,0,1) and (0,0,2). The linear result above supplies the
peak T and the gap for G. Localization over the full interval remains open.

### Excluding competitors

[ShearAdjoint](ShearAdjoint.lean) takes weak balances against one moving
test. Weak continuity and bounded energy extend the identities from almost
every endpoint to all endpoints. The full adjoint cancels both orders of
the mixed convection. Only a quadratic stress remains, controlled by a
test gradient and a relative energy estimate. [ShearCalibration](ShearCalibration.lean)
integrates the majorant 250 exp(11s). When the initial adjoint is μh with
μ ≥ 1/16 and ‖h‖ = 1, every competitor with initial value εk, ‖k‖ ≤ 1,
loses at least

    (ε/64) ‖k − h‖² + (ε/32) (1 − ‖k‖²)

in real amplitude for 0 < ε ≤ 10⁻⁹. Equality at the *general* stress
threshold εQ = μ/2 permits ties. [Stationary.sharp](ShearNonlinear.lean)
uses phase alignment to identify the greatest squared modulus. The
competitor set may contain several solutions with the same initial data.

### Identifying the coefficient

[The Rust replay](../../../crates/navier-arith/tests/shear_tangent.rs)
propagates the backward tangent source and pairs the frozen cubic forcing
with the linear sensor adjoint. It uses exact rationals, including the
polynomial factor from equal heat rates. Its 80 terms for the numerator
2F + ∑ Nⱼ²/wⱼ agree with the [Lean table](ShearQuartic.lean). The penalty
for normalizing the tangent input is essential. Omitting the transposed
gradient reverses a coefficient at (0,0,2). Dropping the reverse cubic
interaction reverses the frozen coefficient of exp(−27t).

[ShearPolynomial](ShearPolynomial.lean) uses exact intermediate products,
one directed rounding allowance per positive term and the proved box for
(exp(−T), T). At T the numerator is negative. Since G(t) ≤ G(T), the change
in the quotient K can be bounded above using only the numerator difference
and G(t) ≥ 16/25. [ShearNonlinearTime](ShearNonlinearTime.lean) transfers a
uniform sixth-order error to the supremum and bounds the displacement of
near winners. Clipping the linear profile gives a continuous counterexample
to uniqueness from value control alone.

[The Aeneas bridge](../HomPolyCapture/Meaning/ShearQuartic.lean) checks
K(T) < −3/10 and the strict sign margin at 2 × 10⁻¹⁹. The same remainder
budget fails at 3 × 10⁻¹⁹. Only the final unsigned products cross the
capture boundary. The Rust recurrence is an independent regression.

### Timing the reoptimized response

[ShearLocalRise](ShearLocalRise.lean) differentiates the same 80 terms.
The nine-place coordinate box loses both tight slope comparisons. Using
the full peak box and retaining the time powers gives

    17657942482 ≤ −10¹⁰ N′(T) ≤ 17657942867.

At this exact T, G′(T) = 0, so −K′(T) = −N′(T)/G(T).
[The captured products](../HomPolyCapture/Meaning/ShearRetiming.lean)
put this ratio between 0.74845239 and 0.74845241. Rust reconstructs the
integer operands independently. The Fourier recurrence remains outside
extraction.

Write e = ε² and F for the optimized energy divided by e.
[ShearRetiming](ShearRetiming.lean) requires a feasible reading above
the entire complement, a slope −F′(T) in [ae,be] and negative derivative
secants in [m,M] on a window [l,r] containing T in its interior.
For positive a,m and be < m(T−l), the unique winning time p satisfies

    ae/M ≤ T−p ≤ be/m,
    a²e³/(2M) ≤ e(F(p)−F(T)) ≤ b²e³/(2m).

For a near winner, pay the full energy tolerance in the outside comparison.
[The one-percent target](ShearRetimingTarget.lean) uses m = 8, M = 10
and slope error at most 500e². These conditions, global selection and
physical trajectory attainment at one percent remain open. [Analytic counterexamples](ShearRetimingObstruction.lean)
reverse the shift with a bounded value error or split the peak in two
even under a derivative error bound at a prescribed amplitude.

### Validating the coupled real branch

[ShearBranchBudget](ShearBranchBudget.lean) tests a center by its two
residuals and two weighted Lipschitz rows. It proves existence and
uniqueness inside the box and bounds solution error by residual divided
by 1−q. [ShearBranch](ShearBranch.lean) checks the report's conservative
constants for real ε ≤ 4 × 10⁻⁷ with ε ≥ 0. The proof does not address
holomorphic dependence.

For the sharper real estimate, [ShearPropagation](ShearPropagation.lean)
normalizes by the initial energy trace. Given the free row identification
and propagation bounds on 0.598 ≤ T ≤ 0.7, the adjoint starts with norm
at least 1.4 before perturbation. A radius of 0.4 keeps the denominator
at least one and gives a launch Lipschitz constant of 206.
[ShearSmoothing](ShearSmoothing.lean) integrates the scalar majorant
27(1 + 1/(2√s)) over the physical lag. The [operator interface](ShearEvolution.lean)
requires the corresponding Duhamel estimates and form-dual evolution
identities for the free and forced terms. The real box has radii 100
and 0.4, adjoint weight 250 and contraction factor 0.86.

[The captured checks](../HomPolyCapture/Meaning/ShearBranch.lean) verify
all four strict inequalities at ε = 1290 × 10⁻⁹. Only backward invariance
fails at tick 1291. All four fail at ε = 0.01. These are limits on this
budget. Rust replays the same 12 rows through the existing unsigned
product check and tests them against unreduced rational inequalities.

For any such evolution on a complete trajectory space, `validated`
constructs the branch. Write W = εw and let ℓ be the terminal adjoint.
[ShearWeakTest](ShearWeakTest.lean) starts with fixed spatial tests,
weak continuity, bounded energy and an almost-everywhere energy inequality.
Integration by parts and dominated approximation give moving tests.
Testing W against itself gives energy equality. The relative energy
exponent is 10.001 and the integrated stress costs at most 2000.
For every weak competitor v with ‖v(0)‖ ≤ ε and 0 < ε ≤ 1.29 × 10⁻⁶,
[ShearSelection](ShearSelection.lean) gives

    2ε ⟨ℓ, W(T) − v(T)⟩ ≥ 0.99 ‖v(0) − W(0)‖² + ε² − ‖v(0)‖².

A tie forces equality on [0,T] even if the competitor space includes
transverse modes. Phase alignment and a detector identity suffice for
the squared modulus. No uniqueness of arbitrary weak continuations is used.

[ShearFiniteTest](ShearFiniteTest.lean) supplies the approximation by
orthonormal coordinates in finite dimensions. [ShearFiniteEvolution](ShearFiniteEvolution.lean)
constructs the actual integrals for bounded skew transport with zero
linear drift. In [ShearRotation](ShearRotation.lean) the angular velocity
is half the first coordinate. The theorem `moving_optimizer` verifies
attainment, uniqueness through observation and motion of both paths.

[ShearBranchObstruction](ShearBranchObstruction.lean) gives an independent
three-coordinate flow with energy-preserving transport. Two unit inputs
tie at time 1/2. The stationary reference loses thereafter. On another
pair of solutions, omitting one ordered adjoint term leaves endpoint
error δ(exp(4)−1) with zero quadratic stress and initial squared distance
2δ². No finite quadratic allowance works.

### Infinite Fourier realization at a fixed time

For every **0.598 ≤ T ≤ 0.7** and **0 < ε ≤ 1.29 × 10⁻⁶**,
[`Meaning.ShearBranch.fourier`](../HomPolyCapture/Meaning/ShearBranch.lean)
constructs the unique mild pair in the validated box. Its forward path
saturates the budget. The theorem `physical` proves that this path
attains the largest squared modulus of the streamwise coefficient at
(0,1,1) among all three-dimensional Fourier weak competitors on [0,T].
A single translation in y carries any tying trajectory to the reference
throughout [0,T]. The scalar gap above holds before phase alignment.
The only inputs to these theorems are the two numerical intervals.

**Reference space.** [ShearFourierDomain](ShearFourierDomain.lean)
takes the closed real, divergence-free, mean-free subspace of the
Wiener trajectories on the signed (b,c) lattice. Write d = b²+c² and
w = max(1,√d). The stored path is w times the physical coefficient.
Sum the per-mode time suprema. This stronger time norm lets the
[heat integral](ShearFourierHeat.lean) recover one wave number before
summation. No spectral cutoff enters the solver.

The [two shifts](ShearFourierShift.lean) take vertical velocity to
streak in forward time and streak to projected vertical velocity in
adjoint time. Their norm is at most 24 on weighted paths. Even with
heat integration between them, two shifts in the same direction give
zero. [ShearFourierResolvent](ShearFourierResolvent.lean) therefore
bounds propagation by 1 + 24 × 0.7 ≤ 18. The [ordered convolutions](ShearFourierConvection.lean)
have bounds 1 and 2 before pressure projection. The resulting Duhamel
bounds are 18 and 36. The [six signed free coefficients](ShearFourierDetector.lean)
give path norm at most 10 and initial energy G(T). The
[branch](ShearFourierBranch.lean) satisfies both differential equations
mode by mode, with the forward and terminal boundary data.

**Competitors.** [ShearFourierForms](ShearFourierForms.lean) uses the
full signed ℤ³ lattice, kinetic energy ½∑‖xₖ‖² and the H¹ form domain.
[ShearFourierTransportSum](ShearFourierTransportSum.lean) proves absolute
convergence of the trilinear form using lattice summability in dimension
three. [Duality](ShearFourierDuality.lean) reindexes both input orderings
and [pairing](ShearFourierPairing.lean) identifies the projected mild
sources with the form and its transpose. All transverse frequencies
remain in the [stress estimate](ShearFourierStress.lean).
[ShearFourierHill](ShearFourierHill.lean) splits the field into real
and imaginary parts. Their Hill masses sum to twice the kinetic energy.
Their projected Hill rates sum to twice the diagonal pairing L(x,x).
This recovers the growth bound 2.877. The selection argument uses the
elementary bound five.

[ShearFourierRegular](ShearFourierRegular.lean) proves moving-test
admissibility from signed atoms and their finite partial sums. One
frequency weight lost by the derivative is supplied by dissipation.
The [concrete evolution](ShearFourierEvolution.lean) discharges the
operator contract. [ShearFourierPhase](ShearFourierPhase.lean) translates
every weak competitor and [ShearFourierObservation](ShearFourierObservation.lean)
recovers the physical positive-frequency reading even at weak endpoints.

Three failures constrain alternative constructions.

* [Every rectangular truncation](ShearFourierEscape.lean) of half-widths
  m,n ≥ 1 loses an interaction. A roll at (1,1) and a streak at (0,n),
  with their conjugates, create a projected streak −in at (1,n+1).
* [Four real-field modes](ShearFourierProductionExample.lean) give
  linear production 3. Viscosity alone cannot justify dissipativity.
* [`second_ordering`](ShearFourierConvection.lean) exhibits a closed
  solenoidal triad with first pairing zero and full adjoint pairing −i.

### Parameter sensitivity of the selected Fourier optimum

Let J(t,ε) be the supremum of the physical squared reading above.
[ShearSelectedValue](ShearSelectedValue.lean) defines F(t,ε) by
J(t,|ε|)/ε² away from zero and G(t) at zero. Two identities make
this a smooth extension. The [energy pairing](ShearPairingDerivative.lean)
of the free forward field with the backward detector is constant,
giving exactly G after normalization and squaring. The [negative of a
half-period translation](ShearHalfTurn.lean) fixes the detector and
converts the selected pair at positive ε to a solution at negative ε.

**Comparing different terminal times.** Pull a trajectory on [0,S] back
to [0,T] by s ↦ (S/T)s. With r = S/T, the [exact equations](ShearDilation.lean)
for the normalized pair (w,p) become

    w = launch(p) + (r−1) Lw + r ε B(w,w),
    p = seed      + (r−1) Rp + r ε A(w,p).

Here L and R integrate the linear generator against the forward and
backward propagators. Both have [norm at most 36](ShearDilationClock.lean).
The [two-parameter estimate](ShearSensitivity.lean) bounds the maximum
of the two trajectory differences after pullback by

    310000 |S−T| + 35000000 |δ−ε|.

It holds on the closed validated rectangle. [Local inversion](ShearImplicit.lean)
uses weight 250 on the adjoint and derivative norm at most 0.95 in
that norm. The estimate places the selected pair in the neighborhood
of uniqueness. Hence [F is jointly smooth](ShearSmoothOptimum.lean)
on 0.598 < t < 0.7, |ε| < 1.29 × 10⁻⁶.

**Derivatives.** At positive amplitude in this open rectangle,
[Meaning.ShearBranch.derivative](../HomPolyCapture/Meaning/ShearBranch.lean)
gives ∂ₜJ = 2ε² ℓ(w) ℓ(v), where v is the forward component of the
[time tangent](ShearTangentSystem.lean) on the fixed slab and ℓ reads
the real detector. The launch derivative is tangent to the energy
sphere. No competitor has been differentiated.

[ShearValueJet](ShearValueJet.lean) gives F = G + ε² Kₒₚ + O(ε⁴)
uniformly on compact subrectangles, also after one or two time
derivatives. [ShearUniform](ShearUniform.lean) commutes the partials
and gives the error constant M/24 for a bound M on the corresponding
fourth amplitude derivative. [ShearAmplitudeJet](ShearAmplitudeJet.lean)
computes Kₒₚ from the first two amplitude derivatives by explicit linear
and bilinear operations, including the second derivative of the launch.
The [jet certificate](../ShearJetCapture/Certificate.lean) identifies this
formula with the 80-term table throughout the open time window.

**Finite evaluation.** Let p be the linear adjoint, f the free forward
evolution from p(0), g the forward response to B(f,f) and v the backward
response to the two ordered adjoint terms A(f,p). All four are unnormalized.
The [reduction](ShearJetReduction.lean) cancels the second adjoint derivative
by launch curvature. A half-turn removes the quadratic detector reading.
With the signed kinetic pairing, the result is

    G(T) Kₒₚ(T) = 2 ∫₀ᵀ ⟨g(s), Π A(f,p)(s)⟩_E ds + ‖v(0)‖²_E.

[Exact rational arithmetic](../../../crates/navier-arith/tests/shear_tangent/jet.rs)
generates the six tables and a scalar primitive. The primitive differentiates
to the full signed sum, twice the energy pairing. Each monomial keeps
independent powers of T and s so a backward resonance can contribute T−s.
[The checker](ShearJetCheck.lean) rejects duplicate waves and zero denominators.
It checks both endpoints in their respective time directions, the differential
equations, both projected sources, the primitive derivative and the final
polynomial identity. It visits sums and shifts even when absent from the
proposed support. [Mode uniqueness](ShearJetEquation.lean) follows by
applying one more shear edge to the homogeneous difference, leaving diagonal
heat equations. Thus [acceptance](ShearJetIdentification.lean) identifies
the coefficients on the infinite lattice without a truncation hypothesis.

Only the heat rate and Leray block cross [extraction](../ShearJetCapture/Refinement.lean).
The Lean kernel [checks the complete witness](../ShearJetCapture/Replay.lean)
with those captured symbols. No trust in the rational generator is needed.

**Effective bounds.** The [mixed derivative rules](ShearWord.lean)
keep the two highest derivatives of each product separate. At most
64 terms remain through order six. [Launch](ShearLaunchBound.lean)
and [forcing](ShearForcingBound.lean) reduce each order to the same
[two scalar inequalities](ShearMixedBound.lean). For i = 0, 1, 2,
[the resulting estimate](ShearTaylorBound.lean) holds on the entire
open rectangle:

    |∂ₜⁱ(F − G − ε² Kₒₚ)| ≤ 24 × 10⁴⁰ × (10⁶)ⁱ ε⁴.

At |ε| ≤ 10⁻¹⁹ the change from linear curvature is at most 0.001.
[Linear curvature](ShearCurvature.lean) lies in [−9.5,−8.1] on
I = [0.62329,0.67330]. Hence the negative secant slopes of ∂ₜF on I
lie in [8,10]. The [unique winner](ShearWindowPeak.lean) p on
[0.598,0.7] lies inside I. The comparison outside I uses the
linear gap and a value estimate that includes both outer endpoints.

At the exact linear maximum T put k = Kₒₚ′(T), g = G″(T).
For 0 < ε ≤ 10⁻¹⁹, [Meaning.ShearBranch.timing](../HomPolyCapture/Meaning/ShearBranch.lean)
gives the following absolute errors, with J measured in physical units.

    |p − T + ε² k/g|               ≤ 3 × 10⁶¹ ε⁴,
    |J(p,ε) − J(T,ε) + ε⁶ k²/(2g)| ≤ 10⁹⁰ ε⁸.

[The sharper version](ShearOptimizedTaylor.lean) takes any proved
displacement budget Bε². The equality on an open interval identifies all time derivatives.
[The anchor and advance](../ShearJetCapture/Certificate.lean) give
0.74845239 ≤ −k ≤ 0.74845241 and

    0.0746 ε² ≤ T−p ≤ 0.094 ε²,    0 < ε ≤ 10⁻²⁵.

This is a strict maximum against all other times in the closed window.
Times outside [0.598,0.7], tighter remainder constants and the one-percent
target remain open.

**Adverse tests.** Unit [Fourier streaks](ShearDilationObstruction.lean)
have weighted initial derivatives n²/2. Even their energy-space traces
lack a uniform physical-time Lipschitz constant at zero. In a
[circle optimization](ShearSensitivityObstruction.lean), freezing the
maximizer gives the correct first derivative and changes the second
from 2 to −6. For the zero update, a uniformly tiny residual can have
any prescribed slope at zero.

### One feasible launch at one percent

[The anchor test](ShearAnchor.lean) compares the physical weak suprema
at T and T − 0.000004. It needs one forward solution W, its true adjoint
ψ with terminal real detector, and the bounds below. No branch of
maximizers enters the test.

- [The comparison](ShearAnchorPrice.lean) uses the full cube Hill rate
  2.877. Require forward strain at most 0.2 and adjoint stress at most
  the free envelope plus one, as one-sided form bounds on all directions.
  The squared error grows at rate 6.154. Integrating 3.7 exp(6.154 s)
  costs at most 33 through T and 48 through 0.7. At an exactly radial
  launch with initial adjoint norm at least 1.5, the real amplitude gap
  pays 27 times the squared launch difference plus 75 times unused energy.
- [The trial](ShearAnchorTrial.lean) instead takes W(0) = 0.01 h for a
  unit h. Require the radial component of ψ(0) to be at least 1.5,
  tangent defect at most r, and normalized real reading in [0,1.537].
  For the squared normalized real reading require left slope at most
  −0.00007 at T and second derivative of magnitude at most 20 throughout
  the step. Restriction preserves the weak competitor, including its
  energy inequality from zero. Phase alignment is needed only at T.

The guaranteed normalized gain is at least 1.2 × 10⁻¹⁰ − anchorLoss(r).
For r = 10⁻⁶ and 8 × 10⁻⁶, the physical gains strictly exceed
1.1817 × 10⁻¹⁴ and 2.895 × 10⁻¹⁶ respectively. At 9 × 10⁻⁶ a
two-dimensional unit launch already defeats this comparison alone.
The exact reference, adjoint and derivative enclosures are open. Even
a successful trial would leave the location of the maximum unresolved.

### Replace the exact pair by two finite tests

Use one backward test p for both observations. At U = T − 0.000004
stop the test against the launched weak path and pay for replacing p(U)
by the detector p(T). At T test every competitor against the same p.
Subtracting cancels the entire common signed integral. For a forward
test w the remaining center gain is

    C = ⟨p(T) − p(U), w(U)⟩ − ∫[U,T] (p′ w + drift(w) p).

[Finite moving tests](ShearAnchorResidualTest.lean) give the energy
identity for absolutely continuous coefficients. [The residual estimate](ShearAnchorResidualPrice.lean)
uses the L² time norms of both errors in the dual of the energy norm.
[The retiming theorem](ShearAnchorResidual.lean) gives strict gains above
1.5 × 10⁻¹¹ normalized and 1.5 × 10⁻¹⁵ physical under these checks.

* At the linear peak T, bound physical forward and backward residual
  norms by 10⁻⁹ and 10⁻⁷. Bound forward strain from above by 0.1 and
  absolute adjoint stress by 7.5 on all directions.
* Require w(0) = 0.01 h with h unit, radial price at least 1.5,
  tangent defect at most 10⁻⁶ and exact terminal real detector.
  Check ‖p(T) − p(U)‖ ≤ 4 × 10⁻⁵ and C ≥ 6 × 10⁻¹³.
* Exhibit one weak path from w(0) through U. There is no requirement
  to continue that path to T or differentiate the optimum.

The [captured checker](../../../crates/navier-arith/src/hom_poly/kernel_parts/16_residual.rs)
accepts a polynomial P after checking P′ = S (d Y′ + f F)² with S positive.
Use signed integer scales d and f for the local clock and assembled
right-hand side. Cubic Y and sextic F give degree at most 13 for P.
In the power basis 360360 clears all integration denominators. Convert
to homogeneous coefficients before checking. Width refusal leaves the
claim open. [Lean refinement](../HomPolyCapture/Meaning/ShearResidual.lean)
identifies the exact unit integral with the difference of the last and
first coefficients divided by S. Endpoint and midpoint sampling alone
misses the entire 1/210 energy of u(1−u)(1−2u).

[Slab assembly](../HomPolyCapture/Meaning/ShearResidualFrame.lean)
multiplies by physical duration and squared decoding factors, joins
adjacent budgets and applies a Bessel inequality to a full residual
reconstruction. For the short signed integral, form the sums and
differences of paired factors and subtract their checked energies
before dividing by four. The producer must justify the clocks, the
projected right-hand sides including exterior modes, reconstruction
and the diagonal bounds. Those obligations prevent a certificate for
a truncated equation from silently standing in for the full equation.

A floating screen N = 7 pilot with 2048 cubic Hermite
steps gave residual norms near 3.10 × 10⁻¹³ and 3.20 × 10⁻¹¹ using
padded convolution and seven Gauss nodes per step. Five nodes on the
last partial step gave C near 7.24 × 10⁻¹³. At a displacement of
0.000016 the estimated C was negative. These are diagnostics only.
The pilot needs exact launch, symmetry, projection and endpoint data
and rigorous bounds over the peak interval.

### Remaining analytic inputs for the stationary route

The class here uses the fixed-test Fourier equation and the energy
inequality from time zero on the observation slab. Physical-space
synthesis, equivalence with a specified global Leray–Hopf class and
continuation past T are separate questions. Complex holomorphic dependence
remains open.
For the older `timewise_of_stationary` route, construct `Stationary`
with its `AdjointComparison` for every time in [0,1] and prove the
uniform Taylor bound with the stated polynomial for 0 < ε ≤ 5 × 10⁻¹⁰.
The new `Maximum` and `Selected` theorems apply to the window only.

### Three alternatives to assuming a stationary branch

[ShearWeakEnergy](ShearWeakEnergy.lean) extends an almost-everywhere
integral inequality to each time by weak continuity. Without that trace
condition, the final value can be arbitrary. [ShearRelative](ShearRelative.lean)
combines the energy inequality, reference identity and cross test on a
common form domain. Skew cancellation gives squared growth exp(11s)
for exact trials and exp(12s) with a squared residual allowance for
forced trials. These are deductions from the three balances.

1. [ShearStationarity](ShearStationarity.lean) constructs a radial input
   by normalizing successive full adjoints on a complete invariant set.
   With quadratic cost q and adjoint norm floor m, convergence needs
   2q < m. A two-cycle occurs at equality. For 40q ≤ m, each step leaves
   at most 4/15 of the previous distance to the limit. The weighted
   Fourier version still requires regular trial solves, a correction
   bound and comparison with all competitors.
2. [ShearApproximate](ShearApproximate.lean) prices the tangent defect
   of one feasible smooth path. The upper comparison is maximized along
   the initial adjoint minus 2εQ times the input direction. With a
   positive radial margin, the cost is quadratic in the defect. This
   route still needs the value of the feasible path and its full adjoint.
3. [ShearJet](ShearJet.lean) tests each competitor with p + εq and
   compares it to εf + ε²g. Translation by π gives the three parity
   cancellations. [ShearJetBounds](ShearJetBounds.lean) keeps the
   unused input budget and the distance to the unnormalized center.
   [ShearJetTransfer](ShearJetTransfer.lean) needs just one admissible
   witness from the normalized center and phase alignment of the class.

[ShearJetBudget](ShearJetBudget.lean) takes separate bounds of 404 and
17000 on initial error growth and residual response. The [rational
regression](../../../crates/navier-arith/tests/shear_tangent/budget.rs)
checks Fourier majorants for the three ordered residuals and test fields.
Under `JetCover` the energy error is at most 10¹² ε⁶ at fixed time.
The one-sided slope 1250000 gives an optimized allowance of 2.6 × 10¹² ε⁶.
The [captured comparison](../HomPolyCapture/Meaning/ShearQuartic.lean)
then gives `below_linear_of_jets` for 0 < ε ≤ 2 × 10⁻⁸. At 3 × 10⁻⁸ the
worst-case test 16 × 12 × 404² ε < 4/5 fails. This leaves the sign open.

To apply this last result, instantiate the balances and phase action,
construct the witness, prove the finite field bounds and identify
2aβ with the specified quartic at every terminal time. The finite trial
removes the separate Taylor assumption. The rational checks alone do
not prove these continuum inputs.

### Normalizing the trial before testing

 keeps the observation and the unrestricted class. Normalize both
orders of the trial by the norm of the initial direction h₀ + εz. The
result starts on the sphere, and the initial test is exactly radial.
[ShearResidualCenter](ShearResidualCenter.lean) bounds the difference
between the corrected reading and εa + ε³β by [−107, 87] ε⁵. Omitting
the normalization penalty breaks the lower bound even for small ε.

[ShearResidualTesting](ShearResidualTesting.lean) uses the competitor’s
weak balance. Subtract the primal residual pairing from the trial
reading. Bound the remaining quadratic stress and linear adjoint defect
using relative growth and the response to the primal residual. For
initial distance εd, the three integrated caps give

    253 ε²d² + 168 ε³d + 949 ε⁵.

[ShearResidual](ShearResidual.lean) absorbs the first two terms using
the input ball. An actual continuation from the trial datum supplies
the lower bound. For 0 < ε ≤ 11/10000 the fixed-time energy error is at
most 241000 ε⁶. Under the original `ResidualCover`, the [bridge](../HomPolyCapture/Meaning/ShearQuartic.lean)
retains the optimized allowance 241200 ε⁶ and the 0.0011 sign radius.

### Keeping incompressibility in the growth estimate

[ShearHill](ShearHill.lean) pairs the projected linear RHS at amplitude
12 with a divergence-free field of finite mass and dissipation. Only the
vertical component of the complete mean must vanish. Pressure drops out.
Advection and the redistribution of weighted edge charges telescope as
absolutely summable differences on the full lattice.

- [ShearUnitSectors](ShearUnitSectors.lean) uses v² = n²w² in the (0,±1)
  sectors and u² = n²w² in (±1,0). [ShearSolenoidal](ShearSolenoidal.lean)
  uses the scalar 4.34 bound where horizontal diffusion costs at least two.
  The resulting instantaneous **norm** growth bound is 2.877.
- [ShearGrowthTrial](ShearGrowthTrial.lean) rules out 2.876 with a real,
  mean-zero field. The [Rust check](../../../crates/navier-arith/tests/shear_tangent/growth.rs)
  differentiates the exact propagator. Its quotient is 8965/3117, falling
  to 1075/374 without vertical sidebands ±3. Dropping incompressibility
  in the unprojected form admits 36908/11075. This rules out transferring
  the improvement to that relaxation.
- [ShearForcedGrowth](ShearForcedGrowth.lean) propagates a signed energy
  inequality from time zero by first contact. It allows zero initial
  distance and integrable forcing. For negative growth a continuous
  affine counterexample defeats the same conclusion without restarts.

[ShearObservable](ShearObservable.lean) combines the form estimate with
the reference strain to bound growth by 2.9. [ShearStrain](ShearStrain.lean)
integrates the response to 22 ε³ forcing from zero. The resulting
comparison costs 155 ε²d² + 125 ε³d + 825 ε⁵. After absorption and
squaring the fixed-time cost is 109000 ε⁶. For r = |t − T| ≤ 1/40,
[ShearLocalRise](ShearLocalRise.lean) bounds the quartic rise by
4r + 52000r². Reserving r²/10 from the linear gap to absorb 4r costs
40 ε⁶. Farther away the gap beats the coarse quartic cap 56.

For 0 < ε ≤ 1/625, `below_linear_of_observable` therefore gives strict
loss, with deficit at least ε⁴(0.30954 − 109040 ε²). At 0.001 that is
2.005 × 10⁻¹³. At 0.0017 this uniform margin fails. The signed
storage argument below uses different hypotheses. Only the final rational margins use the extracted
checker.

The nonlinear statement is conditional. `EnergyForms.Fourier` identifies
the physical norm and diagonal form. `ObservableCover` still needs the
weak balances, pointwise bounds on the trial and test, signed center and
coefficient identities, phase alignment and a feasible witness at each
time. This observable argument alone supplies no physical weak solution. The narrow gap
between the rate bounds motivates retaining the common error direction
in production and observed stress.

### Signed storage for late times

 separates the times at 0.9. Its audited scalar estimate gives an
amplitude deficit of 0.03 ε³ through that time for 0 < ε ≤ 0.01.
The local research package under `docs/lit-review/2026-12-13-*/`
records this in `certificates/shorttime.json`, regenerated by `replay.py`
with `code/comparison/cap_certificate_shorttime.cpp`. At time one
the same independent stress cost is about 126.72, too high for
radial absorption. The following calculation covers the last tenth
with the original, looser trial caps. It uses the same all-continuations
hypotheses as the observable comparison.

In backward time τ = t − s use a polygon w with 64 equal cells, w(0) = 0
and w(1) = 46.04071479. Write E for half the squared Fourier norm, D for
half the squared gradient norm and S(F) for the signed symmetric gradient
of F paired with the error twice in this normalization. The finite test
at **each end of each cell**, with that cell's slope d, is

    S(ψ) + 2w (−D − S(U)) ≤ (d − 0.17w − 0.06) E.

Here U is the maintained shear and ψ approximates the leading adjoint.
For y = exp(−τ) the three adjoint coefficients are y², −6(y−y²) and
−2(y²−y⁵)/5. The respective shifts are (0,1,1), (0,1,0) and (0,1,2),
with directions (1,0,0), (0,0,1) and (0,−2,1). The finite proof uses
the four positive shifts with doubled coefficients. The shear at
(0,0,1) is therefore −12i times the first coordinate vector.

* [ShearJointFourier](ShearJointFourier.lean) retains every interior
  interaction. For a shift j with orthogonal coefficient b of a single
  real or imaginary phase, a directed edge costs |j||b|/4 times the
  sum of the endpoint masses. Charge both orientations on a crossing.
  Translating a summable receipt pays the incoming endpoint too.
* The [Rust replay](../../../crates/navier-arith/tests/shear_storage.rs)
  checks |k₁| ≤ 2, |m|,|n| ≤ 3. Only the complete mean is removed.
  Write each coefficient as i^m times a new vector. The imaginary
  derivative of each positive m-shift becomes real. The vertical shear
  shift already has a real derivative. Thus the real and imaginary
  parts give identical matrices without a reality restriction. Use
  two orthogonal integer tangents and retain their squared lengths on
  the diagonal. The exterior has |k|² ≥ 9, so a scalar diffusion check
  covers every omitted row. At k₁ = 0 the terminal finite section passes
  a net slope of 1.4 where adding the crossing debits fails.
* All 640 symmetric blocks pass integer elimination. At a positive
  pivot p truncate each entry of vvᵀ/p toward zero. Subtract a tick
  from each incident diagonal for every inexact division, once for
  a diagonal entry. [ShearStoragePivot](ShearStoragePivot.lean) proves
  this step by row sums of absolute errors and a square completion.
  [ShearSchur](ShearSchur.lean) proves the recursive checker sound
  by restoring the pivots in reverse order. A negative remainder also
  costs a tick. Keeping only the earlier endpoint charge would accept

      [5  2  2  2]
      [2  4 −1  0]
      [2 −1  4 −1]
      [2  0 −1  3]

  with pivots 5, 1, 1, 1, although the value at (−3,2,3,3) is −2.
* Expanding exp(−τ) through degree 13 costs at most 1/14!. Each
  coefficient has derivative in y bounded by 6 on [0,1]. Truncating
  to 10⁻⁸ adds less than one such unit. The three strain factors
  √2, 1 and 5 put the total below 10⁻⁶ E. The signed heat coefficients
  after collection at rates 1, 2 and 5 have magnitudes ≤ 6E, 10E and
  2E. An independent regression recovers all three signed coefficients
  from actual matrix entries at every knot. It bounds exp(−nτ/8) by
  consecutive partial sums before raising to the eighth power.
  [ShearStorageCell](ShearStorageCell.lean) interpolates the
  **same** error field with error ≤ 96 E / 16384. Together with the
  0.052 E adjoint correction this fits 0.06 E. Twice the reference
  strain fits 0.17. No interpolation penalty multiplies diffusion.

[ShearStorageGrid](ShearStorageGrid.lean) constructs the absolutely
continuous running weight from clipped ramps. The
[captured product check](../HomPolyCapture/Meaning/ShearStorage.lean)
and knot ordering give 0 ≤ w ≤ 47. [ShearLateGain](ShearLateGain.lean)
gives 1.3 ≤ a ≤ 1.47. With μ ≥ a the radial price μ/2 − εw is at
least 0.18. The combined linear defect is bounded by 44 ε² times
the error norm. For initial distance εd₀ that norm is at most
exp(3s)(εd₀ + 8ε³), giving cost ≤ 308 ε²(εd₀ + 8ε³).
[ShearLateStorage](ShearLateStorage.lean) retains unused budget,
absorbs this cost and proves late amplitude ≤ 1.48 ε. With the early
bound, `LinearPeak.one_percent` yields

    J(ε) ≤ ε² G(T) − 0.09215 ε⁴,    0 < ε ≤ 0.01.

This is a **conditional upper bound**. The early comparison uses the
external directed MPFR audit. The physical weak tests, the Fourier
identification with the doubled shifts, and the comparison with the
heat profile in `Readings` remain hypotheses. There is no corresponding
lower-witness claim.

The [captured update](../ShearSchurCapture/Refinement.lean) agrees with
the signed integer step on every input, including rejected pivots,
out-of-range quotients and overflowing differences. The Rust loop
visits an upper triangle and charges both endpoints. Lean visits both
orientations and sums charges by row. [ShearAssembly](ShearAssembly.lean)
proves the frame, gauge, interior and crossing identities for the concrete
integer matrix, including the two coordinates at vertical partial means.
The box contains the zero wave for crossing tests but omits it from
elimination. [The endpoint theorem](../ShearSchurCapture/Certificate.lean)
derives both `Joint.Certificate` instances for each cell from the single
Boolean premise `replay 64 = true`. The theorem `storage` carries them
through the grid.

The [cross-language replay](../../../crates/navier-arith/tests/fixtures/shear_schur.lean)
executes that Lean check and exports 3,079,680 upper-triangle entries
for exact comparison with Rust. This evaluates the proved checker using
the Lean runtime. The kernel proves the implication from success.
Only the scalar update crosses Charon. The two independent assembly
and traversal implementations have no assumed equivalence in the proof.

[ShearStorageTrial](ShearStorageTrial.lean) tests the leading projected
convolution independently. Adding an imaginary vertical partial mean to
the growth trial forces a strict increase over its production slope.
A roll and two streaks above any transverse cutoff can give terminal
stress equal to E. Switching between three necessary tests forces
initial price > 13.5 at time one. These tests constrain the pointwise
relaxation. They do not assert existence of a trajectory following those
directions. On the unrestricted form domain a finite allowance cannot
pay for a linear residual on a null direction. The late proof bounds
the reachable error before paying that residual.

## A second calibrated sensor at the same time

 adds the streamwise pair ±(0,2,1) at the fixed first peak T.
Divide each pair energy by its own squared gain and weight the second
by w. Let G and B denote those gains, N the first quartic numerator
and M the signed difference of the quadratic output numerators. The
[Rust replay](../../../crates/navier-arith/tests/shear_tangent/crossover.rs)
checks both ordered interactions against the imaginary adjoint projection.
Deleting vertical sideband 3 gives disjoint enclosures for M.

- [ShearFixedWeight](ShearFixedWeight.lean) completes the complex tangent
  square for w < 1. With d = M/(G √B), the optimized coefficient is
  N/G² + w d²/(1 − w). Reversing the projection sign can preserve the
  isolated value and reverse the sign at w = 1/5.
- [ShearMoments](ShearMoments.lean) bounds the proposed polynomials at T.
  The first zero equals (−N)B / ((−N)B + M²). The [captured
  comparisons](../HomPolyCapture/Meaning/ShearCrossover.lean) put it
  strictly between 0.272338 and 0.272342. The coefficient is negative
  at 1/5 and positive at 1/2.
- [ShearCrossover](ShearCrossover.lean) instead sets w = 1 + λε.
  The leading cubic excess over ε² max(1,w) is positive exactly for
  λ < 2d. Equal calibration selects a 2/3, 1/3 energy split and a
  relative phase arg(D) − 2 arg(A) = π/2 modulo 2π. Restricting both coordinates to reals erases
  the effect. At λ = 2d the leading excess permits either quartic sign.

### Where advantage ends

[ShearWindow](ShearWindow.lean) needs just three strict signs for a
fixed nonempty set of nonnegative detector pairs, bounded at the last
weight. A loss at a, a win at b and a loss at c, with 0 ≤ a < b ≤ 1 < c,
imply a single open interval of advantage with one tie on each side.
The last loss already forces a uniform deficit in the second detector.
Changing the admissible set with weight would invalidate this argument.

[ShearEndpoint](ShearEndpoint.lean) sets h = √ε and
w = 1 + 2d(1 − xh)h² for 0 ≤ x ≤ X and xh ≤ 1. The complex score loses
a square in |A|² − xh, a radial correction and a nonnegative phase defect.
A global upper comparison with error C h⁸(|A|² + h²) and one lower trial
give excess h⁸(k + dx²) within R h⁹, where
R = dX³ + C(X + 1) + C²/(2d). If k = −db² with b > 0 and the error
leaves strict opposite signs at 0 and X, the unique upper tie is within
2R h⁴/b of 1 + 2d h² − 2db h³. Under the additional margins in
`Endpoint.mixed_below`, near-optimal values below the linear benchmark
require mixed comparison coordinates. Identifying these coordinates
with the input or output of a physical trajectory needs a separate proof.

A value estimate alone allows split errors of order ε^(3/4).
`split_stress` moves the exact radial optimum by that scale with a
continuous perturbation. `split_refinement` recovers order ε from a
one-sided slope estimate. The physical slope bound remains open.

### From comparisons to measured mixtures

[ShearSupport](ShearSupport.lean) works with any fixed set of calibrated
complex readings. Weight the second amplitude by √w before taking a
supporting normal. A bounded nonempty output image has a maximizing
normal, even when the best output lies only in the closure. The example
`unattained_pure` has only pure maximizing normals and only mixed actual
readings. The positive part in `squared` prevents a negative support
value from becoming a spurious winner.

Apply the upper comparison to the measured output’s own normal.
`Layer.measured_near` then bounds both the measured energy split and
the phase loss. With a common scalar distance penalty for a state and
its half-turn, `turn_bound` controls their separation. Under this positive
penalty, an attained pure second-channel winner of positive weighted
energy is fixed under the turn. A pure first-channel winner can move,
as `first_turn_obstruction` shows. Applying the fixed-point result to
odd initial harmonics requires the physical half-turn action and the
penalty in the input norm.

### A finite global switching weight

For nonnegative energy pairs (x,y) with a pure attainable point (0,V)
and y ≤ V, [ShearMixing](ShearMixing.lean) uses a certificate x ≤ K(V−y).
The least such nonnegative K is

    r = sup ({0} ∪ {x/(V−y) | y < V}).

The certificate checks x = 0 separately at y = V. Above r only (0,V)
can win. A δ-near winner has (w−r)x ≤ rδ. At r a second winner exists
exactly when another point realizes the slope. If the linear baseline
is wH, V < H and the upper tie is u > 1, then rV ≥ uH. With x ≤ H,
all sufficiently close near winners are mixed even below linear theory
when u < w and wV < uH. This argument uses measured energies throughout.

[ShearEllipse](ShearEllipse.lean) derives K from two tests at the same
pure second-channel reference. Write M = √V. The first initial adjoint
has norm at most A and absolute radial component at most D. The second
is μ times the unit seed. Q bounds the first-channel stress cost and R
bounds the second-channel stress cost. For 0 < ν ≤ min(M/ε, μ−2εR),
the result is K = ((A+D+2εQ)/ν)². Decomposing the initial displacement
into a tangent part and radial drop retains the sharp unit-disk constant.
The tests must hold on the same phase-aligned competitor. A separate
rotation that changes the other reading cannot supply this hypothesis.

[ShearStorage](ShearStorage.lean) gives one way to pay those costs.
A nonincreasing absolutely continuous weight multiplies the signed
energy primitive. Test production, stress and forcing in a single
inequality on the error direction. A finite sum of centered squared weak
readings can be added if its endpoint terms and cubic convection costs
are retained. In a two-coordinate model the joint cost is 1/2 while
independent maxima allow (exp(1)−1)/2. With only an initial-time energy
inequality, even the smooth nonnegative weight t²(1−t) can fail.

### Two different second displacements

[ShearTransverse](ShearTransverse.lean) takes w = 1 + λε and t equal to
the first supporting energy fraction. Subtract wε² and divide by ε³.
For d > 0 and k = −db² with b > 0, the proposed local score is

    2dt√(1−t) − λt + ε(k + γt).

- An upper estimate for every competitor and a lower trial at t = b√ε,
  accurate to C(ε² + εt²), locate any upper advantage crossing at
  1 + 2dε − 2db ε^(3/2) + (γ + k/4)ε² within explicit order ε^(5/2).
- An anchored slope estimate with local quadratic control and exclusion
  of distant winners locates the change of support at
  1 + 2dε + γε² within order ε³ under the hypotheses of `transverse_switch`.
  The phase estimates need no differentiable choice of maximizing phase.
  The analytic perturbation qε²t/(ε+t), 0 < q < d, meets the value
  tolerance but shifts the mixing coefficient by q.

[ShearSwitch](ShearSwitch.lean) provides a second route. A positive
slope with improving trials at one weight and a nonpositive slope with
a global upper comparison at another bracket the actual threshold.
No interpolation of slopes is needed. A local Taylor calculation alone
cannot exclude a second contact. On 0 ≤ t ≤ 1 the arc
(t(1−t), 2−t) switches at one. Adding 2t^(n+1) to the first energy
doubles the threshold for every n ≥ 1 and creates a mixed tie at (2,1).

[ShearPolarization](ShearPolarization.lean) evaluates the candidate γ.
Translation invariance permits just three monomials in a homogeneous
quartic in the two complex amplitudes. The Rust replay subtracts the
two pure numerators from the joint numerator to isolate the mixed
coefficient and repeats the calculation with signed weights (−2,1).
Write N₂ for the pure second numerator and N₁₂ for the mixed coefficient.
The squared-support expansion removes the radial part of the quadratic
gradient. That correction and the derivative of the normalized cubic
tilt are both quadratic in t near zero. Hence the model gives

    k = N₂/B²,    γ = N₁₂/(GB) − 2k.

The [captured comparisons](../HomPolyCapture/Meaning/ShearPolarization.lean)
give 1.38302 < γ < 1.38306 and 1.38017 < γ + k/4 < 1.38021. Lean checks
the specified moment lists and the reduced optimization. The independent
Rust derivation of the 89 pure and 106 mixed terms is outside extraction.
The physical identification of those moments, the uniform remainders
and the exclusion of a distant branch remain open. In particular these
intervals certify no transition at a specified nonzero amplitude.

### A certificate at the critical weight

[ShearSwitchCertificate](ShearSwitchCertificate.lean) uses a single
positive weight r. Assume bounded detector pairs and an attainable pure
pair (0,V) with V > 0. Bound the squared support on every unit normal
(A,D₂) with first fraction t = |A|² by rV − ct². On 0 < t ≤ ρ
require a normal with squared support at least rV − Ct². Take c,C,ρ
strictly positive. The lower test need not be attained by a trajectory.

Using the actual normal at nonzero output gives, for all measured pairs (x,y),

    c x² ≤ (rV)² (r(V−y) − x).

This excludes every other contact at r and forces near-maximal
quotients to approach the pure pair. To compare the same supporting
normal at 0 < w < r, its squared dual norm changes by a factor
(r − (r−w)t)/w. Set D = (r−w)V. For D ≤ 2Cρ,

    w D²/(4rC) ≤ peak(w) − wV ≤ r D²/(4wc).

The trial uses t = D/(2C). For the upper bound a sharper local cost
can replace c wherever the squared support exceeds wV. A complementary
gap of at least D suffices elsewhere. If also D ≤ c, an error strictly
below the lower bound forces both measured energies to be positive.
The theorem `first_energy` also encloses the measured x around
(r−w)(rV)²/(2wc), with separate terms for the value tolerance and the
mismatch between upper and lower costs. With V comparable to ε² and
c,C comparable to ε³ the gap scales as ε(r−w)² for w/r close to one.
The input symmetry conclusion needs a separate argument. A finite
physical radius would need quantitative control of phase selection,
the local radial loss and the complementary gap.

Two distinctions survive even for compact attainable sets. The arc
(t−t³, 1−t) has a unique pure contact at r = 1, but at w = 1−3s² its
gap is 2s³, too large for any uniform quadratic upper bound. Also, a
second point attaining the quotient can be pure first. The two points
(1,0) and (0,1) tie at one without any mixed response. See
`flat_contact`, `mixed_tie_iff` and `two_pure_contacts`.

### Reusing one equal-weight family

[ShearEqualWeight](ShearEqualWeight.lean) reuses one bounded, nonempty
output set for every positive weight w. For u the first fraction of an
equal-weight normal, multiply the clipped squared support by w/(1+(w−1)u).
The corresponding weighted fraction is wu/(1+(w−1)u). At w = 0 the
denominator vanishes for u = 1. Take the supremum of the first-channel
energies directly, as in `Support.peak_zero`.

Given an attained pure pair (0,V) with V > 0, use the same intercept V
and slope b for every normal. For c,C > 0 and 0 < ρ ≤ 1, require loss
against V+bu of at least cu² everywhere and at most Cu² on a trial
normal for every 0 < u ≤ ρ. This gives the exact threshold 1+b/V
and excludes any other winning energy pair there. [The factored constructor](ShearEqualWeightLoss.lean)
allows independent enclosures on the complement.

[The fourth-order score](../HomPolyCapture/Meaning/ShearAnchored.lean)
at ε = 0.01 loses between 0.6176 and 1.1992 units of ε³u² on the
favorable phase. On u ≤ 3/4 the adverse phase costs at least
1.1762 ε³ per squared imaginary coordinate. [The transfer](../HomPolyCapture/Meaning/ShearSwitch.lean)
replaces the finite intercept and slope with the exact pair. It requires
a radial error below 0.6176 in those units, phase control, a supporting
trial and a remote gap. These inputs have no certified physical radius.
[One extra output](ShearEqualWeightError.lean) can change every squared
support by at most 12 ε⁴ while moving the threshold from 1 to ε⁻².

See `fixed_sign_transfer` and `bounded_tilt` for the needed
remainder or trial bounds. the finite sign radius does not transfer.

### Long boxes and column budgets

Average real amplitudes after coherent phase alignment. For arbitrary
finite mixtures, [the chord reduction](ShearColumnMixture.lean)
preserves average energy and weakly improves the reading. If reversing
vertical drift preserves feasibility and reading, split one of the two
levels to restore zero mean drift with at most three columns. Local
tests can miss the winning chord. In the continuous monotone example
every nontrivial mixture on [0,2] loses at budget one, yet mixing zero
and three scores 4/3.

[The dual test](ShearColumnSupport.lean) fixes a transverse launch of
spend s including drift, roll norm b, forced reading f and passive
detector adjoint p. For β > 0 the line α + βr dominates every scalar
launch u at r = s + ‖u‖² precisely when

    ‖p‖² ≤ 4β (α + βs − f).

The extremal u is p/(2β). At α = 1.68 and β = 0.192, assume
‖p‖ ≤ exp(−T), b² ≤ s and f ≤ min(6, 12 T exp(−T) b).
[The captured comparisons](../HomPolyCapture/Meaning/ShearColumn.lean)
exclude b ≤ 0.330 and s ≥ 24.355 from further checks. Moving either
endpoint inward by 0.001 loses that strict comparison. Verifying the
remaining inequality on every transverse flow would bound all finite
mixtures at mean energy four by 2.448. The bounds on the column
dynamics, the core inequality and long-box realization still need
physical proofs. No upper bound on unrestricted three-dimensional
solutions follows from an upper bound on column mixtures.

### What one passive path can certify

[Joint transfer and dissipation](ShearColumnPassive.lean) use a single
reverse adjoint scaled by exp(t). Its energy E starts at one, and its
projection length L in the first eigenspace starts at zero. Transfer
into L costs dissipation in the complement. The source also pairs
against L. With the spectral gap, writing a = exp(−T) gives

    E(T) ≤ a² + b² (1 − a²)² (1 − E(T)) / 2.

[Charging both effects together](ShearColumnPassiveBounds.lean) gives
the global line 3.095 + 0.2295 r and hence a mixed reading at most
4.013 for mean total energy r = s + ‖u‖² at most four. For the proposed 2.448 bound only
b > 0.482 and s < 16.83 remain. These results take the differential
inequalities and endpoint identifications in `PassivePath` as inputs.
Deriving those inputs from physical columns remains open.

[A two-mode skew system](ShearColumnPassiveObstruction.lean) spends
four with zero scalar launch and scores above 2.484. It obeys the exact
dissipation identity even with the transfer constant reduced from 2 to
1.091. This falsifies the scalar proof strategy. Physical realizability
would additionally require a single real roll to generate all the
couplings. A useful next test is to retain both conjugate fast modes
and measure the extra dissipation forced by the second coupling.

### Conjugate modes and the 2.448 test

Use the same transverse budget s, roll norm b and total energy r as
above. Three claims about this line have different answers.

* The [infinite pure-roll ladder](ShearColumnLadderSeries.lean) gives
  the stronger line **1.665 + 0.192 r**. Thus any finite mixture of
  such columns at mean total energy at most four scores at most **2.433**.
* [General diagonal tests](ShearColumnDiagonalPrice.lean) give
  **2.531 + 0.24175 r**, hence **3.498** at four. The proposed line
  only needs checking for b > 0.723 and s < 14.45.
* [The diagonal relaxation itself](ShearColumnRivalDiagonal.lean)
  admits a budget-four score above **2.45613**. It cannot close the
  gap to 2.448. This example discards equations required by the flow.

#### Why the second sidebands matter

For a real roll of form 2 b exp(−s) sin y at forward time s, remove
uniform translations. In reverse time t at vertical frequency one,
write k = b exp(−T). The scaled signed coefficients solve

    qⱼ′ = −j² qⱼ + k exp(t) (qⱼ₊₁ − qⱼ₋₁),     qⱼ(0) = [j = 1].

[Reflection](ShearColumnLadder.lean) splits the detector into two
chains. The chain with zero center decays at least at the free heat
rate. On the other chain retain q₀, q₁ − q₋₁ and −(q₂ + q₋₂).
[The fifth-order estimate](ShearColumnLadderTransfer.lean) controls
the signed return through the second sidebands. It allows every outer
mode and uses the [energy estimate](ShearColumnLadderEnergy.lean)
directly for b ≥ 2.65. Below 2.65 the center keeps its sign and
[the polynomial price](ShearColumnRollPrice.lean) closes the bound.
[Support](ShearColumnLadderSupport.lean) allows arbitrary scalar launch
and additional drift spend. The raw ladder assumes summable derivative
bounds for the folded modal energies and identifies the source and
passive norm. A drift phase may enter the source. For k > 0 no finite
upper cutoff persists on a positive time interval.

At k = 0.94, [the exact three-mode system](ShearColumnRival.lean)
has both conjugate links and the correct dissipation on its retained
space. Its two omitted equations have combined squared residual at
least 0.4418 throughout. Restoring them must earn more than 0.00876
in the signed correction plus the price of the squared discrepancy.
The sign of the feedback matters, even if the omitted energy is small.

#### Existence and certified finite observations

The [Volterra construction](ShearColumnRollExist.lean) weights row j
by (1+j²)² exp(−Mt), with M = 1 + 36 k exp(T). This makes the integral
map contractive for every nonnegative T and k. For any continuous phase
and spend s ≥ b², [realization](ShearColumnRollRealization.lean) supplies
the derivative majorants and a response in ℝ representing the passive
norm. [Uniqueness](ShearColumnRollLocality.lean) fixes all coefficients
on the slab and both scalar readings for the same phase. This constructs
the ladder. Identifying it with a physical column still requires the
Fourier reduction and the energy pairing.

If two unit-bounded solutions agree in seed and equations up to
distance n (exclusive), the error at the center is at most

    Rₙ(t) = 2 [2 k (exp(t) − 1)]ⁿ / n!.

For a [finite window](ShearColumnRollCut.lean) impose the exact equations
on |j| < 2m and the unit cap through |j| = 2m. Use its center for the
same phased source and only |j| ≤ m for the passive mass. When
4 k (exp(T) − 1) ≤ m + 1, the absolute error in the optimized price
at slope 0.192 is at most

    [6 + (6 + 4m)/0.768] Rₘ(T).

The [zero-boundary Galerkin solution](ShearColumnRollGalerkin.lean)
exists for every window size and continuous phase. Opposite couplings
cancel in its energy derivative, giving the required cap on every row.
Other boundary values need a separate check. With only three interior
rows and T > 0, the seed forces k v₂(0) ≤ 1, excluding even the constant
boundary value +1 when k > 1.

At the linear peak, m = 24 and b ≤ 3.81 give error at most 1.4 × 10⁻⁸
with 95 interior rows. This covers all pure-roll references with spend
below 14.45. Time discretization and rounding errors require separate bounds.

#### What general transfers retain

Let P and N denote the moduli on (1,1) and (1,−1) and D the scaled
dissipation outside the first and diagonal shells. For diagonal scalar
data the [sharp squared transfer gain](ShearColumnPairTrial.lean) is
(P+N)² + (P²+N²)/5. A small tail pushes the squared constant per unit
dissipation above 2.202. The [full convolution](ShearColumnPairFourier.lean)
and [all-mode estimate](ShearColumnPair.lean) give

    L′² ≤ (X² + Y²) [2.35 (P² + N² + D) − (P − N)²]

for unit-wave and higher roll norms X and Y. The detector starts at
P − N = 1. Bounding the [two diagonal drives](ShearColumnPairDrive.lean)
together gives a positive [integrated loss](ShearColumnImbalance.lean)
before balance is possible. The price uses that loss at the time cut.
The Fourier witnesses in the two tests are pointwise and need not
come from the same evolution. Their differential and endpoint identities
still need justification along physical columns.

#### Stability and mixtures

[Roll comparison](ShearColumnStability.lean) uses the velocity difference
at launch, of energy norm δ, against a same-drift reference with no
larger spend. Under the stated relative energy, source and adjoint tests,
s ≤ 14.45 gives an intercept increase at most 31.52 δ. Thus δ ≤ 0.000475
suffices for the target. Above that spend the diagonal test suffices.
More generally a weighted mean intercept increase of at most 0.015
suffices. Pure rolls cost zero and any column satisfying the diagonal
test can use 1.093 at the target slope. In particular a weight of 0.0137
of general columns among pure rolls is allowed regardless of the energy
split, provided mean total energy stays at most four.

#### Unresolved velocity launches

Project only the initial transverse velocity, keeping the mean. Both
responses evolve the full equations. Write F for the forced reading
plus ‖p(0)‖²/0.768 and J for F minus 0.192 times transverse spend.
The following analytic estimates use half the normalized spatial
average as measure, including in L⁴. Lean checks the indicated
implications from energy and work inequalities. It does not construct
the general two-dimensional energy solutions.

**A uniform estimate and its price.** For two launches in the radius R
ball with equal mean, let δ be the velocity difference, M their
midpoint with the mean removed, ψ = (−Δ)⁻¹δ, P = ‖δ‖², E = ‖∇ψ‖²,
D(t) = ∫₀ᵗ P, and g = ‖∇M‖. The common constant drift is skew.
Test against ψ. Put G = ∇M and A = ∇ψ, with rows indexing
components. Two integrations by parts give the convection pairing

    ∫ G : (AAᵀ − AᵀA − A²).

Midpoint transport contributes −AᵀA. The other two terms come from
differentiating M along δ. The [trace-free calculation](ShearColumnLaunchStrain.lean)
kills A², which is isotropic. The symmetric commutator has squared
Frobenius norm 2|A|⁴ − 8(det A)². The two is sharp for a simple shear.
In particular, dropping this factor pointwise fails for G = diag(1,−1)
and A with just an upper off-diagonal one. Instead, ∫ G:Gᵀ = 0 by
periodicity and incompressibility, so ‖sym G‖² = g²/2.

[Ilyin, Laptev and Zelik, Corollary 1.1](https://arxiv.org/pdf/2009.00527#page=2)
gives ‖v‖₄⁴ ≤ κ ‖v‖² ‖∇v‖² for mean-free scalars, with
κ = (8π²)(3π/32) in this measure. Sum the squared entries of A in
L² and use Cauchy on their individual bounds. Their summed second
moments and gradient moments are E and P respectively. Thus the
absolute work is at most √(κ g² E P). For 0 < θ < 2,

    E′ + (2−θ)P ≤ (κ/θ) g² E,
    D(T) ≤ C² E(0),    C² = exp(κ R²/(2θ))/(2−θ).

[Negative-norm stability](ShearColumnLaunchStability.lean) integrates
this inequality with the midpoint energy budget ∫g² ≤ R²/2. This
replaces an exponent in R⁴ from estimating transport before moving
the derivative. Lean takes the integrated-by-parts test, null integral,
scalar interpolation and energy budget as inputs. The test needs
derivatives only inside the time interval. Smooth approximation in
the energy class justifies the rough limit analytically. The same
interpolation estimate controls the products in space-time L².

For the reverse difference, put the derivative on the difference
and use the reference detector maximum principle bound two. Its
squared norm derivative is at most −2x² + 4√P x ≤ 2P, where x is its
gradient norm and P is evaluated at forward time. Thus z = √(2D(T))
bounds the difference throughout. Pairing with the total scalar
background and maintained source costs 6(1+T)z. Both passive norms
are at most exp(−T), hence |ΔF| ≤ 11.26 z. For h = Q_N v this gives

    J(v) − J(P_N v) ≤ 331 C² / (N²+1).

Indeed every omitted squared length exceeds the integer N² by at
least one. Lean proves the gap estimate for summable Fourier masses
and optimizes the linear loss against the orthogonal price. The
rounded 331 comes from 2(11.26)²/0.768 rounded up. At R = 5 and
θ = 1.986 this still needs a cutoff of order 10³⁵ for a 0.005
allowance. The obstruction is velocity stability, before pricing.

For bounded weakly convergent launches, match the means first.
The mean-free differences converge in H⁻¹ by finite projection.
A change of constant mean translates the velocity by its displacement
and adds that constant, giving L² space-time convergence by continuity
of translations. The reverse estimate therefore gives continuity of F.
Weak lower semicontinuity of spend yields attainment on a closed ball.
A violating maximizer must be interior to radius five by the elementary
large-spend bound. At any ball maximizer shrink finitely many nonzero
Fourier coefficients by 1 − t|k|² for sufficiently small t > 0.
If their enstrophy is A, this costs at most 11.26√2 C t√A
in F and saves 0.192(2tA − t²∑ |k|⁴ mₖ) in price, where mₖ is launch
mass. The finite comparison in `enstrophy` implies
0.384√A ≤ 11.26√2 C uniformly over finite sets. This proves
an H¹ bound without assuming differentiability at a rough maximizer.
It inherits the same large constant.

**Keep signed work.** For a resolved launch w let U be its total
scalar at its optimal launch, p its detector and B its velocity.
Let δ now denote the change induced by h and u the scalar difference
with that scalar launch frozen. Use the mean-retaining Leray projection
Π in the velocity adjoint

    −λ_s = Δλ + Π[(B·∇)λ − (∇B)ᵀλ − p∇U],    λ(T) = 0.

Testing the exact difference equations gives the frozen change

    ⟨Q_N λ(0), h⟩ + ∫ (⟨δ,(δ·∇)λ⟩ + ⟨u,δ·∇p⟩).

The first remainder is the nonlinear velocity stress. The second
comes from integrating −δ·∇u against p. With smooth resolved data
one sufficient work bound is B₀ D(T) with B₀ the sum of the supremum
of the largest strain eigenvalue of λ and ‖U‖∞ ‖∇p‖∞. Indeed the
energy test against u and the mean-zero gap give ∫‖u‖² ≤ ‖U‖∞² D(T).
The [signed comparison](ShearColumnLaunchTail.lean) adds exactly
‖Δp(0)‖²/0.768 for reoptimization. Thus if D(T) ≤ K ‖h‖² the
one-sided remainder coefficient is γ = (B₀ + 2/0.768) K.
For γ < 0.192 the maximum improvement is at most
‖Q_N λ(0)‖² / (4(0.192−γ)). The [captured benchmark](../HomPolyCapture/Meaning/ShearLaunchTail.lean)
checks K ≤ 1/625, B₀ ≤ 57.395 and missed gradient ≤ 0.043817 against
a hypothetical core bound of 1.675. Both last tolerances fail at the
next grid tick with the chosen split γ ≤ 0.096. Actual uniform bounds
on these inputs throughout the competitive region remain open.

**One reverse test for both scalar costs.** Let r be the full
detector minus p. The equations for u and r use the same perturbed
drift B+δ, with sources −δ·∇U and δ·∇p respectively. Their zero
endpoints at launch and readout give

    ∫ ⟨u,δ·∇p⟩ = −∫ ⟨r,δ·∇U⟩ = ⟨Uδ,∇r⟩.

Use the space-time energy pairing on the right. Put Y = ∇r, P = pδ,
Z = Uδ and z = ‖r(0)‖. Testing the reverse equation against r gives
z² + 2‖Y‖² ≤ −2⟨P,Y⟩. For a ≥ 2/0.768, [joint work](ShearColumnLaunchWork.lean)
bounds the transport and the exact reoptimization prize together,

    ⟨Z,Y⟩ + z²/0.768 ≤ ⟨Z−aP,Y⟩ − a‖Y‖² ≤ ‖Z−aP‖²/(4a).

The threshold is necessary under this energy hypothesis alone. For
every smaller positive a there is a scalar equality case with Z = aP
and strictly positive gain. The maximum principles give |p| ≤ 2 and
|U| ≤ 12(1+T)+2/0.384 < 25. At a = 12.5 the triangle bound therefore
costs 50 D(T), saving 2 D(T)/0.768 over separate maxima. Opposite
signs can saturate 50 in the relaxed problem. A verified trajectory
can instead exploit cancellation in (U−ap)δ. Lean assumes the work
and reverse identities and bounds on these products. It does not
derive the fields from a numerical trajectory.

**Localize before refining.** The [conditional test](../HomPolyCapture/Meaning/ShearLaunchWork.lean)
uses the same hypothetical core price 1.675, missed gradient ≤ 0.044,
D(T) ≤ t²/625 for t = ‖h‖, and velocity stress ≤ 10 D(T). These
bounds must hold on the original region. The resulting excess over
the core is at most 0.044t − 0.096t². Its endpoint values and slope
signs exclude t ≤ 0.20 and t ≥ 0.26. Only in the surviving interval
is a second estimate needed. Require stress plus centered work at
some admissible weight to be at most 0.072t² + 0.000999 there.
After subtracting the price this bound is decreasing from 0.004999
at 0.20. Neither estimate works alone, as witnessed by 0.23 and 0.18
respectively. These are failures of estimates, not violating launches.

The [Rust replay](../../../crates/navier-arith/tests/shear_tangent/launch_work.rs)
puts the net quadratic charge on the positive side of each strict
ratio. The existing captured product checker verifies all three
endpoints. Lean checks slope signs, coverage, and the reduction for
`ShearColumn.mixture`. One more millionth of additive loss reaches
equality and fails the strict check. The core price must already
include its velocity evolution and scalar evaluation errors.
The remaining allowance pays only for launch projection.

**A cutoff obstruction for this test.** At the zero core a single
divergence-free wave and its conjugate advect themselves trivially.
For squared length m the path cost per spend is ∫₀ᵀ exp(−2ms) ds.
[The heat test](ShearColumnPacket.lean) meets 1/625 for every omitted
wave exactly when the integer cutoff is at least 18. The wave (17,1)
witnesses every smaller failure. This neither proves the full path
bound at 18 nor excludes better tests at smaller cutoffs. In particular
the zero core need not be competitive.

**A neighborhood with an explicit reference.** Take
B = (0,−(10/3) exp(−s) cos y), detector 2 cos(y+z) and the linear
peak bracket 0.64829497290 ≤ T ≤ 0.64829497291. Let w and h be
divergence-free additions to the launch on |k| ≤ N and |k| > N,
with norms b and r. The former includes both means. Use a single
reference for the whole comparison. All modes evolve, including
those generated after launch. Write P = ‖δ‖² for the squared
velocity difference and D = ∫₀ᵀ P.

[The price comparison](ShearColumnNeighborhood.lean) gives

    J ≤ 1.55725 + 0.346 b + 0.00001 r − 0.192(b²+r²) + 23.11 D.

Ordinary relative energy gives P′ ≤ ((10/3) exp(−s)−2) P + 2b².
Here twice the largest absolute strain is at most (10/3) exp(−s).
Poincaré loses only the conserved mean. Multiply by exp(s²−4s/3)
and use exp(−s) ≤ 1−3s/5 to get D ≤ 2.4b² + 1.04r².
Thus J ≤ 1.673 for b ≤ 0.02 and r ≤ 0.06 at all four cutoffs
below. For zero mean the 1.04 applies to the entire initial energy.
The stronger test below allows r ≤ 0.104 at N = 18 for b ≤ 0.0001
and equal means, giving J ≤ 1.55730 − 0.099r². Both are local
estimates. Neither assumes a bound on the enstrophy of h.

**Center before estimating.** The [vertical heat test](ShearColumnNeighborhoodScalar.lean)
uses the first vertical harmonic. Its horizontal evolution has a
purely imaginary potential and damping one. For U = u + 12 sin z
at the optimal scalar launch the maintained source is 12 sin z.
Hence |p| ≤ 2 exp(s−T) and |U| ≤ 12 + 2 exp(−s−T)/0.384.
These alone give 26.849 D at weight 6.715. Opposite terminal signs
in this relaxation defeat any constant below 26.848.

The [interval replay](../../../crates/navier-arith/tests/shear_tangent/neighborhood.rs)
retains the actual phases. At (j,1) strip i^(j−1) from the coefficients.
In reverse time the detector shifts are (5/3) exp(−s) (p_{j+1}−p_{j−1}).
In forward time U has opposite shifts and source 6 at j = 0. Both
equations have heat rate j²+1. Start U with the background plus
the detector trace divided by 0.384.

Use 192 equal time cells. Propose degree eight polynomials with
coefficients on a grid of step 10⁻¹⁴. Their endpoints match exactly.
Evaluate the residual in the cell fraction, including both exterior
neighbors, every power through degree sixteen and a geometric remainder
for the exponential multiplier bounded by its last retained term.
The scalar support is |j| ≤ 10 and the adjoint support |j| ≤ 20.
Reflect forward polynomials by substitution before multiplying them
with the reverse rows. All defects below sum absolute coefficients
over the cells and the full signed lattice. For scalars weight each
coefficient by 1+|j|. The two trial norms are bounded by 4.1 and 33.
The weighted propagation factor 13 gives

    e_p ≤ 13 × 1.6·10⁻⁸ = 2.08·10⁻⁷,
    e_U ≤ 13 (2·10⁻⁸ + e_p/0.384) ≤ 0.00000731.

The second residual includes rounding the initial total field.
Subtract ‖p_trial(0)‖²/0.768 and 0.192 × 25/9 from the trial
reading to obtain at most 1.55724. The detector norm contracts to
at most exp(−T), so its sum with the trial norm at launch is below
1.047. Correcting the squared norm and reading gives 1.55725.

For U−5p, maximize over z by taking twice the complex modulus. The
remaining angular variable absorbs the phase i^j. Real coefficients
give reflection symmetry. On [0,π] use 128 chords at each time
endpoint with half-angle enclosures for the roots of unity. Add
10/(8 × 128²) times the sum of j²-weighted absolute coefficients
for spatial interpolation. In time charge every coefficient of
degree k ≥ 2 once, since |x^k−x| ≤ 1 on the cell. The trial maximum
is at most 20.012. Adding e_U + 5 e_p gives 20.013, so the joint
scalar work costs at most 20.013² D/20 < 20.027 D.

**Velocity adjoint.** For m = (j,l) with l = 0 or 2 store
(−l,j)·λ_m = i^(j+1) X_{j,l}. Multiply by i to obtain its curl.
The remaining rows follow by reality or vanish. In the zero sector
there is no shift. At l = 2 the incoming shift from k = j−d,
d = ±1, is −2d (5/3) exp(−s) (j²+3)/(k²+4).
The two sources from U∇p are

    l = 0: j Σ_k (U_{−k} p_{j−k} − U_k p_{k−j}),
    l = 2: Σ_k (j−2k) U_k p_{j−k}.

The [curl comparison](ShearColumnNeighborhoodStress.lean) cancels
pressure and adds both outgoing weights before estimating. Their
sum is (20/3) exp(−s) against heat of at least four. The separate
ratios can be 1.5 and 0.5. The forcing determinant costs at most
the product of the two weighted scalar norms. Thus the absolute
curl error is at most

    2.5 (7·10⁻⁹ + T (e_U (4.1+e_p) + 33 e_p)) ≤ 0.00006.

The trial curl mass is at most 6.162. Each incompressible wave's
symmetric strain costs half its curl, so absolute stress costs
at most 3.082 D. At launch the omitted trial masses are at most
3.9·10⁻⁶, 4·10⁻¹², 10⁻¹³ and 5·10⁻¹⁴ in cutoff order. Add the
curl error and divide by N for an omitted gradient norm below 10⁻⁵.

Curl misses constant velocity. Reflection (y,z) ↦ (π−y,−z) negates
B, U and p, so uniqueness gives an odd adjoint and zero mean.
For the paid gradient subtract 0.64 in the stored (±1,0) rows.
Sum half the squared magnitudes divided by |m|² off the origin.
The trial sum is at most 0.1194, giving norm at most 0.346 after
correction. In the real unit direction (2,−1)/√5 at (1,2) and its
conjugate the signed trial derivative is X_{1,2}/√5 ≥ 0.1564.
It remains at least 0.1563. At amplitude 0.002, transport is bounded
below by −30 D using |U| ≤ 15 and ‖Y‖ ≤ 2√D. Dropping the positive
trace prize gives a price gain of at least 0.00017. Thus the cosine
reference admits a strictly improving nonvertical perturbation.

**A cheaper path for mean-free launches.** Write E and F for the
squared homogeneous norms of orders −1 and −2, G for enstrophy and
x = exp(−s). [The weighted test](ShearColumnNeighborhoodPath.lean)
uses c = 51 exp(5.5(x−1)) ≥ (20/3)x and V = E+cF+εP. Its inputs are

    P′ + 2G ≤ (10/3)P,
    E′ + 2P ≤ (20/3)x E + H,       H² ≤ κ G E P,
    F′ + E ≤ 5.5x F + 2W,          (cW)² ≤ 51² (E+cF) P².

The first negative test separates the reference shear in the
midpoint commutator above. For the second, use vorticity amplitudes
divided by |k|³. The shear couples adjacent horizontal labels with
factor 1−1/|k|² from the first-shell base vorticity. For vertical
magnitude n ≥ 1 and horizontal magnitudes j,j+1 put m = n²+j²,
l = n²+(j+1)², A = n(2j+1), d = j(j+1)−n². Pair the two directed
contributions before taking absolute values. The edge coefficient is

    (5/3)n √(ml) ((l−1)/m² − (m−1)/l²) = (5/3) A (3+2d/(ml))/√(ml).

Use A²+d² = ml. The coefficient is at most 2.375 for j = 0 and
5.125 otherwise. The edge n = j = 1 exceeds five. The incident
sum is at most 5.5+m, so the extra term costs xE ≤ E.
For the nonlinear work each Fourier coefficient of δ⊗δ has norm
at most 2P. The contribution W_k therefore satisfies m W_k² ≤
2P² a_k with a_k the mass in F. Weighted Cauchy uses the square
shell bound Σ_{n≥1} 8/(n(n²+51)) ≤ 1/2. From n = 6 onward use
4/(n−1)²−4/n².

While V ≤ ρ², Young's inequality absorbs H and the clock derivative
cancels the linear growth in F. This gives V′+qP ≤ 0. First contact
is excluded if, with m = N²+1,

    V(0) ≤ (52+ε)b² + (1/m+51/m²+ε)r² < ρ².

The narrow parameters (ρ,ε,q) = (0.003,0.000216,1.56) give
D ≤ 33.34b² + K r². The wide choice (0.007,0.0009,1.119) gives
D ≤ 46.48b² + K r². Each radius below is the last passing multiple
of 0.001 at b = 0.0001 for that sufficient test.

| N | narrow K | narrow r | wide K | wide r |
|---|---:|---:|---:|---:|
| 8 | 0.01774 | 0.017 | 0.02535 | 0.041 |
| 12 | 0.00612 | 0.029 | 0.00914 | 0.068 |
| 16 | 0.00313 | 0.041 | 0.00498 | 0.093 |
| 18 | 0.00243 | 0.047 | 0.00399 | 0.104 |

Only the last wide row pays 23.11 K from half the price. This
criterion differs from requiring the path coefficient 1/625.

**Verification boundary.** [The captured checker](../HomPolyCapture/Meaning/ShearNeighborhood.lean)
checks fourteen strict endpoint comparisons. Lean propagates
conditional differential and Fourier estimates, bounds the work
and checks the price implications. The continuum equations, parity,
integration by parts, Parseval inputs, differentiability or comparison
of norm errors and passage from smooth launches remain analytic
inputs. The Rust polynomial residuals and interpolation bounds still
need kernel reconstruction. No neighborhood of a different reference
or global cover follows from this calculation.

**Two nonvertical launches.** Keep the linear peak bracket and β = 0.192.
In normalized Fourier synthesis write the velocity coefficient at k = (j,l)
as x_k (l,−j)/|k|. Use its vector conjugate at −k. The first launch has
zero mean and the following eight nonzero representatives.

| k | x_k | k | x_k |
|---|---:|---|---:|
| (1,0) | 1.71 | (2,0) | −0.53i |
| (1,2) | 0.34 | (2,2) | −0.24i |
| (1,−2) | −0.12 | (3,2) | −0.08 |
| (3,0) | −0.07 | (2,−2) | −0.025i |

The [Rust trials](../../../crates/navier-arith/tests/shear_tangent/branch.rs)
give the complete second launch as 61 signed integers after translation.
Both have support inside the circular launch cutoff 18. The following
intervals are outward bounds under the analytic inputs below, uniform
over the peak time bracket. The scalar is optimized separately in each
column. The last column uses spend exactly four.

| Pairs | Velocity spend | Price J | Reading at four |
|---:|---:|---|---|
| 8 | 3.404525 | [1.676929401, 1.676930403] | [2.444928626, 2.444929663] |
| 61 | 3.3997531320670501 | [1.677025997, 1.677026999] | [2.4450208, 2.445022] |

[Separation](ShearColumnNonvertical.lean) gives improvements above
0.000095 in price and 0.000091 in fixed-spend reading. Either launch
defeats the hypothetical universal core price 1.675. The second gives
a feasible reading above 2.44502. This still leaves the 2.448 question open.

**Four polynomial trajectories.** Translate y by −π/2, including in the
detector. The maintained profile is unchanged. Write Rk = (l,−j).
Each stream row a_k stores i Rk a_k and each scalar row u_k stores
i u_k. Thus at launch a_k = (−i)^j x_k/(i |k|). The detector row
at (1,1) is −1 and the maintained row at (0,1) is −6. Stream
coefficients are real and even in k with even l. Scalar coefficients
are real and odd in k with odd l. In physical space all four fields
are odd under inversion. Products with a derivative preserve these
rules and have zero mean. No such restriction is placed on a perturbation.

For m = k+l with l now a wave vector, let d = Rk·l. Add heat
−|m|² in each direction of integration. The nonlinear terms in the
four trial equations are sums of the following ordered products.

    B forward:     d |l|² a_k a_l / |m|²
    p reverse:    −d a_k p_l
    U forward:     d a_k U_l
    λ reverse:    (d (|k|²−|m|²) a_k λ_l − d U_k p_l) / |m|².

The total scalar has the additional maintained source. The velocity
denominators are used only off zero. The projection identities in
Lean pair the two velocity orders and remove pressure. The transpose
includes stretching. Dropping it changes the last multiplier.

Use 120 equal time cells, degree seven and the disk |m| ≤ 16.
The endpoints match by integer addition. Reverse a cell by exact
Horner substitution. Quantize coefficients in units of 10⁻¹⁴.
The candidate derivative on an interior row is chosen from the
rounded equation. The checked quantity is its difference from the
entire outward interval. Accumulate each convolution before division
using checked integers. Retain all powers through 14 and frequencies
through 32 when testing the residual. For example (15,4) and (14,−4)
force (29,0) even though both inputs are in the disk. An equal-length
pair cancels in the vorticity product.

For each cell of physical duration h sum absolute residual coefficients
in the cell fraction separately in each row. Sum their squares over
one representative per pair, weighting stream rows by |m|². The upward
square root e bounds h times the spatial norm throughout the cell.
Use Σ e for the integrated norm and Σ e²/h for its squared space-time
norm, with the lower time endpoint in the denominator. In particular
the error estimates do not assume that generated modes remain resolved.

**A complete cell in the kernel.** The [two-pair replay](ShearColumnReplay.lean)
starts from stream coefficients 0.01 on (13,0) and (0,12) and their
conjugates. The [signed convolution](ShearColumnReplayLattice.lean)
has opposite exterior rows at (13,12) and (13,−12), each of squared
frequency 313. [Outward rounding](ShearColumnReplayRow.lean) bounds
the polynomial on the whole cell. The two heat charges are 95806401
and 26619572 ticks. Each exterior charge is 3651634541 ticks. The
weighted norm rounds up to 91372914286 ticks. Clipping gives only
1285794333 ticks and fails even at the left endpoint. Lean proves the
integrated and squared space-time estimates for this cell. The exporter
compares both degree-seven polynomials, both signed exterior forcing
rows and all four squared charges with the independent Rust checker.
This adversarial cell is separate from the two production trajectories.

**Enclosing the two prices.** Let q be the trial detector trace, y the
trial terminal reading and v the exact center. Freeze the scalar at
q/0.384. [The energy comparison](ShearColumnBranchPrice.lean) uses
the following common budgets for both centers.

| Trial | Initial mismatch in solve direction | Integrated residual norm | Space-time residual norm |
|---|---:|---:|---:|
| Velocity | 10⁻¹² | 3.5·10⁻⁹ | 10⁻⁸ |
| Detector | 0 | 10⁻⁹ | 4·10⁻⁹ |
| Total scalar | 10⁻¹² | 4.6·10⁻⁹ | 6·10⁻⁸ |
| Velocity adjoint | 0 | unused | 3.1·10⁻⁸ |

The velocity mismatch includes the rounding of all square roots in
the polarizations. The scalar mismatch charges rounding q/0.384.
Relative velocity energy uses the trial strain, whose time integral
is at most two. Its exponential is at most eight, giving a uniform
velocity error below 2.9·10⁻⁸. Testing either scalar error against
itself and moving the transport derivative onto the error adds at
most M² ‖δ‖²/2 to the squared norm derivative after heat absorption.
Use M = 2 for the exact detector by the maximum principle and M = 21
for the trial total scalar by summing its coefficients. The resulting
detector trace and frozen reading errors are at most 10⁻⁷ and 5·10⁻⁷.

    J_trial = y − ‖q‖²/0.768 − 0.192 ‖v‖²
    J − J_trial = frozen reading error + ‖p_exact(0)−q‖²/0.768
    J + 0.768 − reading at four = (0.384 √(4−‖v‖²) − ‖p_exact(0)‖)²/0.768.

The first correction is signed except for the square. The second
identity explains why adding 0.768 to the price overstates what a
single column can achieve. The fixed-spend optimum is attained by
scaling the nonzero exact detector trace.

**Work against approximate fields.** Add w on |k| ≤ 18 and h on
|k| > 18, with norms b,r. Both means belong to w. Now δ is the
full perturbed velocity minus the trial B, and D = ∫ ‖δ‖².
[The weak balances](ShearColumnBranchWork.lean) retain the signed
residuals in all four equations. In particular the velocity adjoint
is itself a trial with zero terminal value. Its residual costs at
most 3.1·10⁻⁸ √D. There is no need to estimate a derivative of the
exact adjoint error. Use the ordinary detector contraction and
Poincaré on its mean-free difference from the trial detector. At
weight five, the scalar work with reoptimization is bounded by

    (19.34 √D + 5 ‖R_p‖)² / 20

in addition to the launch mismatch and forward residual. The centered
coefficient bound sums the absolute coefficients of U−5p after matching
the clocks. The remaining adjoint work costs at most 2.90 D by the
strain estimate. Both the endpoint and space-time adjoint norms are
at most 0.81. The gradient λ(0)−0.384 v of the trial comparison is
supported inside the launch cut, so only w incurs linear cost. This
support statement says nothing about the exact gradient. Write L for
the computed norm bound, 0.0088 or 0.0000046 respectively, and C for
the upper trial price, 1.676929902 or 1.677026498. Then

    J_full ≤ C + 9.8·10⁻⁸ + L b − 0.192(b²+r²) + 21.61 D.

A heat example in Lean shows why a squared forward residual alone
cannot replace the signed first-order correction.

**A weighted velocity test for both centers.** Put P = ‖δ‖² and let
a_k now denote the modal contributions to P on the full signed lattice.
The [integer comparison](../../../crates/navier-arith/tests/shear_tangent/branch/path.rs)
constructs a fresh set of piecewise affine weights for each trajectory.
Write m = |k|², w_k = 1/m + c_k, with 1/m omitted at zero, and
W = Σ (ε+w_k)a_k. Only the nonnegative correction c is truncated.

For a base mode q and neighbor p = k+q put n = |p|², l = |q|².
Pair the two transfers of the linearized vorticity equation. In
square roots of modal energy their absolute edge coefficient is

    |ω_q| |k×q| |(n−l)w_k − (m−l)w_p| / (l √(mn)).

Here |ω_q| is bounded by the cell sum of absolute vorticity
coefficients. For an edge involving the mean, only transport of
the base by the mean remains. Use |ω_q| times the nonzero endpoint
weight. Charge 10/17 of that coefficient at zero and 17/10 at the
other end by weighted Young. All other edges use equal factors.
The row test is c′_k + 1.5 + incident sum ≤ 2m w_k.

Start c at zero at the final time. Propose left values backward
on |k| ≤ 9. Check both endpoints with one common slope on each slab.
Convexity of the absolute values covers the interior. Verify every
remaining row through |k| = 25 directly. Farther out both endpoints
have c = 0 and the coefficient is at most |ω_q|(1/m+1/n).
The full vorticity sum is at most 11, so the exterior incident sum
is at most 22/81. The check also gives c = 0 for |k| > 8,
max(ε+w_k) ≤ 2.79 and Σ 2(m c_k)²/(1+m c_k) ≤ 7.3² at launch.
The corrections are nonincreasing, hence these bounds persist.

[The path theorem](ShearColumnBranchPath.lean) uses the mean-free
commutator for the inverse Laplacian part. Constant advection is skew.
With G the enstrophy, the nonlinear term there has square at most
κ G W P. The correction work is at most 2 × 7.3 √W P by weighted
Cauchy and the coefficient bound 2P for δ⊗δ. Ordinary energy costs
11 ε P and the velocity defect costs at most 0.004 P + 2000 ‖R_B‖².
Young absorption and first contact now give

    A = 2.79(b+10⁻¹²)² + (ε+1/325)r² + 2·10⁻¹³,
    A < ρ²  implies  q D ≤ A.

The wide parameters (ε,ρ,q) are (0.004,0.0155,1.045). The narrow
ones are (0.001,0.01,1.036). Substitution yields the following
[conditional neighborhoods](ShearColumnNonvertical.lean).

| Center | Test | b at most | r at most | Upper price |
|---|---|---:|---:|---:|
| Eight | Wide | 0.00723 | 0.115 | 1.6799996 − 0.0456 r² |
| Eight | Narrow | 0.0046 | 0.10 | 1.678198 − 0.1069 r² |
| Challenger | Wide | 0.00719 | 0.116 | 1.6799996 − 0.0456 r² |

The wide test already fails at b = 0.01 and r = 0. This is an
obstruction to the estimate. A pair straddling the launch cutoff,
a fully omitted pair and a coherent packet all generate low modes
in the replay. The path bound charges these modes throughout time.

**Trust boundary.** [Aeneas](../HomPolyCapture/Meaning/ShearNonvertical.lean)
verifies the 38 strict endpoint comparisons through the captured
product checker. The Rust and Lean operands are compared by the
exporter test. Lean verifies the conditional energy, work, path and
price implications. For both production trials, the polynomial
computations, Fourier sums and backward weight construction still
require kernel reconstruction. Application to the continuum uses
the periodic energy solution, the spatial interpolation inequality above,
Fourier and weak testing identities, and the identification of
the trial bounds with the measured norms. For rough launches use
smooth divergence-free approximation preserving the low and high
split, continuous dependence in the energy class and the integrated
bounds. The trial fields stay fixed in this limit. No optimality,
coverage of other centers or global upper bound is inferred.

#### An independent eight-pair panel enclosure

The independent proposal uses the midpoint of the time bracket.
It has 64 equal panels and may jump at joins. The
[energy comparison](ShearColumnPanel.lean) bounds squared error
without dividing by the error norm. A panel of width h with rate a
and forcing cap r propagates x to at most

    exp(a h) x + (exp(a h)−1) r/a.

Use the strain for velocity, including the means, and rate −1 for
each scalar. Reserve velocity jumps before amplifying the launch
error. Charge scalar jumps without damping. A unit jump between
two equal panels with zero initial error and pure decay leaves
exp(−h) at the end, strictly above exp(−2h). Both scalar estimates
use the same velocity envelope, indexed in physical order. The
detector runs backward through it.

The [numeric replay](ShearColumnPanelData.lean) keeps the six
original decimal columns in units of 10⁻³². Kernel arithmetic
checks the Taylor enclosures and both the base and displacement
recurrences. The [captured comparisons](../HomPolyCapture/Meaning/ShearPanel.lean)
test the 384 individual caps and bracket the frozen price between
1.6769299013024158575 and 1.6769299013024158576. For a target j,
compare detector mass to 0.768 times (reading − 0.6536688 − j).
All operands fit 256 bits. A smaller mass gives a larger price.
Reoptimizing restores the squared detector error divided by 0.768.
The time allowance is 52 times half the bracket width.

Under the panel tests and endpoint and time identifications this gives

    1.676929858404074318 ≤ J₈ ≤ 1.676929944200757961.

With b ≤ 0.000008 and r ≤ 0.00008 the separate panel comparison
gives 1.679821635630080238. At r = 10 b the sufficient grid bound
passes through b = 8493·10⁻⁹ and fails on the next tick. This
is a limit of the estimate. The larger finite-weight rectangle
uses a different trial and its own weak tests.

**Fixture provenance.** The [Rust replay](../../../crates/navier-arith/tests/shear_tangent/panel.rs)
reads the exact decimals in physical order from the six columns
sigma, Gp, GU, rhoB, rhop, rhoU in `certificate/center_bounds.json`.
Use the original rows because some summary maxima round down.
The endpoint fixture is a slice of certificate/center_proposal.bin.gz
(SHA-256 44caece6fef2cf211d9cfd175ea2b722eede4982c56dccb2488e8384c0044799).
After decompression the 16-byte header holds four little-endian u32
values (0x52513437, 12, 6, 64). The remaining binary64 shape is
[64,4,7,25,25,2] in panel, field, degree, j+12, l+12, real/imaginary
order. Concatenate field 2 of panel 0 with the real parts of field 3
of panel 63 at (1,1) and (−1,−1), degree first. The result is 70,112
bytes (SHA-256 4049e18729a4e43cce95d9f0365e685e20416ecdc4e9d976861eaa59c5a14bce).
The Rust test restores conjugate symmetry, omits the mean, evaluates
the two Chebyshev endpoints exactly and compares every operand with
Lean. These data cannot establish the full polynomial residuals,
the jump estimates, or the passage to the energy solution.

#### Signed curvature near the 61-pair launch

**Center.** Specialize the wide work and comparison tests to zero
perturbation. Retain the trial cost lower bound 1.677026497.
Use both signs of the strain cap and the total scalar
bound ‖Z‖ ≤ 21‖δ‖. [The resulting enclosure](ShearColumnCurvatureChallenger.lean)
uses ‖δ‖ ≤ 4.4·10⁻⁷ in space-time and the signed adjoint balance.
Under these additional inputs the price lies in
[1.6770264288, 1.6770265662]. With the original detector trace,
mass and spend bounds, the reading at four lies in
[2.44502126, 2.44502151]. Both earlier enclosures still hold.

**A two-parameter test.** Translate the center horizontally by θ and
add horizontal mean d. Galilean covariance gives terminal phase θ+Td.
The maintained profile is unchanged. Inversion parity makes the two
passive quadratures orthogonal. They may have different norms. Given
these identities, the linear peak bracket and the detector contraction,
[the orbit comparison](ShearColumnCurvatureDrift.lean) gives

    J_moved + 0.722 (θ+Td)² + 0.096 d² ≤ J_center    for |θ+Td| ≤ 1.

The second horizontal moment is 4.5014898918658875. The loss is at
least 0.032 times the squared launch distance on this orbit. Even when
the phase cancels, drift consumes energy.

**General directions.** Perturb the four trial paths by linear maps of
the resolved launch change w. [The corrected trial price](ShearColumnCurvature.lean)
is exactly cubic under the two linearized integration by parts identities.
Its linear part includes base residuals. Its quadratic part includes
the velocity penalty. [The symmetric matrix test](ShearColumnCurvatureMatrix.lean)
checks a proposed integer matrix by Schur elimination and charges
the remaining signed diagonal and absolute off-diagonal errors by row.
The coordinate expansion must preserve the energy norm, including both
phases and both means. This controls the quadratic coefficient of the
corrected trial. Further estimates transfer it to the exact response.

For the [shifted comparison](ShearColumnCurvatureBound.lean) charge
the unresolved part of the tangent adjoint trace by μ‖w‖. Let τ, κ, ν
bound the squared linear residual cost, signed cubic and squared
quadratic residual cost after removing powers two, three and four of
‖w‖ respectively. If the matrix gives a loss γ, the net resolved loss
coefficient can be taken as

    λ = γ − 5μ² − 3τ − κ‖w‖ − 3ν‖w‖².

The [direction test](ShearColumnCurvatureValidation.lean) requires the
shifted narrow path comparison, work identities and tangent norm caps.
With B₀ and R_B now taken at the shifted trial, the first-contact
test requires

    2.79 ‖v_shift − B₀‖² + (0.001 + 1/325) r² + 2000 ‖R_B‖² < 0.01².

The old weights alone do not supply the shifted estimates. Under the
test, with b = ‖w‖ and r = ‖h‖,

    J_full ≤ J_center + 5.5·10⁻¹¹ + 0.000005 b − λ b² − 0.043 r².

Two different targets follow. For b ≤ 0.01, even λ = −29.7 suffices
for an upper price of 1.679996617 − 0.043 r² wherever the shifted tests
hold. For a stationary point, λ = 0.024 on the whole sphere of radius
0.00025 gives a strict loss of at least 1.95·10⁻¹⁰. Weak upper
semicontinuity on the closed ball then puts a maximizer in its interior.
[Exact local work tests](ShearColumnCurvatureStationary.lean) identify
its derivative and give the adjoint trace equality. Neither target has
a verified full matrix or a cover of shifted paths. The stationary point
and the general upper bound remain open.

**A unit tangent on (1,0).** The [principal pair replay](../../../crates/navier-arith/tests/shear_tangent/branch/tangent.rs)
takes unit stream amplitude on this conjugate pair, in the same real
phase as the center. All four tangent paths use the product rule.
For the independent replay let F be the inhomogeneous right hand side
before heat, with X the base and Y the variation. The linear coefficient
is F(X+Y)−F(X)−(F(Y)−F(0)), and the quadratic coefficient is F(Y)−F(0).
Only the total scalar has a constant source. Project neither coefficient
back to the trial disk. The space-time norm bounds at unit amplitude are

| Equation | Linear residual | Quadratic residual |
|---|---:|---:|
| Velocity | 5·10⁻⁹ | 0.085 |
| Reverse detector | 4·10⁻⁹ | 0.153 |
| Total scalar | 6·10⁻⁸ | 1.4 |
| Velocity adjoint | 8·10⁻⁸ | 0.195 |

The squared detector trace variation lies in [0.03364,0.03365].
Contract the quadratic forcing with each base adjoint in physical
time. Reverse the adjoint clock and integrate each monomial through
degree 21 with outward integer division. The curl divisor cancels
the velocity mass. The combined signed contribution to the quadratic
coefficient lies in [−0.43869,−0.43868]. Using the two tangent adjoints
instead gives absolute cubic coefficient at most 0.036. The tangent
adjoint trace has support through radius 16, so its pairing with the
unresolved launch vanishes.

For every |s| ≤ 0.01 bound the velocity trial B+s t by the sum of
the individual coefficient bounds for B and 0.01 t. Maximize each
affine part at the two endpoints before charging higher powers.
Fresh narrow weights for this envelope meet the original caps. The
adjoint strain variation is at most 2.2 and the centered scalar
variation is bounded by 13. All these measurements use external
integer arithmetic.

**Signed principal comparison.** Under the center, duality and
shifted weak tests the [unit data](ShearColumnPrincipal.lean)
give a trial quadratic coefficient at most −0.674. The squared
linear and quadratic residual costs at unit amplitude are at most
1.22·10⁻¹² and 354 respectively. The shifted velocity residual is
at most 0.00000852 for |s| ≤ 0.01. The shifted narrow comparison
therefore satisfies first contact for r ≤ 0.10. Charging the cubic
and the quartic term retains a resolved loss of 0.56 per unit s².

    J_full ≤ J_center + 5.5·10⁻¹¹ + 0.000005 |s| − 0.56 s² − 0.093 r²
           ≤ 1.677026566267 − 0.093 r².

This includes either sign and s = 0. The unresolved launch may
have arbitrary phases. The signed loss concerns one resolved axis.
It gives no curvature information about the other resolved modes.

#### A competitive rectangle in all resolved directions

The [finite correction](ShearColumnCompetitive.lean) gives two
bounds for b ≤ 0.01 and r ≤ 0.10.

    Eight pairs   J_full ≤ 1.679764 − 0.0325 r²
    Challenger    J_full ≤ 1.679772 − 0.0325 r²

Here b is the norm of the perturbation through radius 18, including
both drifts, and r is the remaining launch norm. The argument covers
all phases. It keeps the original work bound with coefficient 21.61
and uses each unshifted trajectory separately. The eight-pair
proposal pads a required weight rise by 1/400 and the challenger
by 1/250, plus one tick. The acceptance tests and limits coincide.
The signed principal
estimate is stronger along its axis and is independent of this proof.

**Weights.** Take w_k = ε+c_k with ε = 0.006. The nonnegative
piecewise affine correction vanishes outside radius ten and at
terminal time. The ordinary part cancels nonlinear transport.
Use the linear edge formula above with the entire weight w. Charge
the edge from k to p with the reciprocal Schur factors σ(m)/σ(n)
and σ(n)/σ(m), where σ(0) = 9 and σ(m) = 20+10 min(m−1,4) for
positive m. This includes the nonzero endpoint weight at a mean edge.

The [backward integer calculation](../../../crates/navier-arith/tests/shear_tangent/branch/competitive.rs)
checks c′_k + 1 + incident sum ≤ 2m w_k at both ends of each slab.
For two exterior endpoints the edge costs at most ε |ω_q|. Indeed,
with j = k·p and d = k×p,

    d²(n−m)² + (2mn−(m+n)j)² = mn l².

Check every exterior row through radius 26 by charging 11ε and
adding every edge back into the disk. There are no such edges
farther out. The maximum weight is at most 1.039092889. The sum
of 2m c_k²/w_k over both signs is at most 204.494497502. Each
summand is nondecreasing in c_k, so launch bounds suffice. The
exporter compares both caps, ε and the integer scale with Lean.

**Nonlinear work.** Resolve the error velocity along a wave and
its perpendicular. The product of the two components has magnitude
at most half their squared length. With P = ‖δ‖² the projected
stress coefficient is therefore at most P. The undoubled work
at k has square at most m a_k P²/2, including arbitrary phases.
For W = Σ w_k a_k the doubled nonlinear work costs at most
14.31 √W P by weighted Cauchy. Residual work costs at most
1.04² P/2000 + 2000 ‖R_B‖².

The [slab comparison](ShearColumnCompetitivePath.lean) absorbs these
charges while W ≤ 0.013². The corrected modes all lie below the
launch cutoff, so only ε is paid on the tail. First contact closes
on the entire rectangle because

    W(0) + 2000 ∫ ‖R_B‖² ≤ 1.04 (b+10⁻¹²)² + 0.006 r² + 2·10⁻¹³
                          < 0.013².

The right side of the weak inequality also bounds 0.813 D.
Substitute it before dropping the high launch penalty. This preserves
the negative coefficient on r². No pointwise enstrophy at launch
is needed. The conclusion assumes the trial enclosures, the Fourier
and weak energy identities and the backward row data. The integer
construction of the multipliers remains outside the kernel.

#### Four coupled directions with a resolved complement

Use the real phases of the four largest launch pairs, in the order
(1,0), (2,0), (1,2), (2,2). Write the launch change as w+y+h,
where w is in this span, y is the orthogonal complement through
radius 18 (including both means), and h is the tail. Put
s = ‖w‖, a = ‖y‖ and r = ‖h‖. Under the same center hypotheses
and the shifted tests below, the [coupled comparison](ShearColumnCoupled.lean)
gives, simultaneously for s ≤ 0.02, a ≤ 0.0085 and r ≤ 0.10,

    J_full ≤ J_center + 5·10⁻¹¹ + 0.000005 s − 0.04 s²
             + (0.0000046 + 1.01 s) a + 36.81 a² − 0.051 r²
           ≤ 1.679858 − 0.051 r².

For a = 0 the upper bound is 1.67702656641 − 0.051 r². The
complement can include the other phases of the same four pairs.
This region and the full resolved rectangle overlap. Neither
contains the other.

The [integer matrix](ShearColumnBlockMatrix.lean) encloses the
negative of the main symmetric form in millionths. It contains
the launch price, detector trace and work of both base adjoints.
The [polynomial replay](../../../crates/navier-arith/tests/shear_tangent/branch/tangent/block.rs)
adds the two orders of each mixed product before halving. It checks
the ten independent entries to one tick each. The kernel verifies
a Schur test after subtracting 160010 ticks on the diagonal. Each
row spends at most four ticks on measurement error. Six more cover
the four tangent residual pairings, leaving 0.16 s² of loss.
The [lift](ShearColumnBlockLift.lean) uses the sum of squared column
norms and counts each off-diagonal product twice. In particular
the cubic charge is at most 1.1 s³. The adjoint traces vanish
against h by support. Their pairing with y still costs 1.01 s a.

The reference is the challenger plus the tangent at w. On each slab,
Cauchy in the four coordinates encloses the shifted vorticity.
The finite weight correction now ends at radius 12. Its ordinary
part is 0.004, its maximum total weight is 1.05 and its nonlinear
budget is at most 16.2. The shifted residual is quadratic to leading
order, so the price of its square matters. Choose 10, giving

    0.71 + 16.2·0.011 + 1.05²/10 < 1,
    0.71 D ≤ 1.05 (a+2·10⁻¹²)² + 0.004 r² + 10 (1.1·10⁻⁸+0.73 s²)²
           < 0.011².

The shifted strain and centered scalar tests cost at most
2.90 + 2.63 s and 19.34 + 13.4 s respectively. After paying for
the remaining defects the quartic charge is at most 245 s⁴.
The matrix and multiplier limits are compared across languages.
The correspondence of the measured fields, the weak tests, and
the numerical construction of the row bounds remain external inputs.

#### Curvature without stationarity

A [segment test](ShearColumnCurvatureWindow.lean) bounds a paid
comparison price J on the product of the two launch balls. Pay the
launch penalty exactly once. A bound on the slope and its increase
along each segment suffices. The differentiable version tests the
resolved, mixed and exterior Hessian blocks throughout the region.
Take center 1.67693, reserve 0.0001 and linear caps 0.009 and 0.0001.
For nonnegative Hessian caps a, χ and c, the exact upper budget is

    1.67713 + 0.00005 a + 0.001 χ + 0.005 c.

The uniform isotropic gate passes exactly up to 287/505. At 0.5
it gives 1.679655. The anisotropic triple (39.616, 0.2, 0.056)
gives 1.6795908 despite failing every sufficient isotropic cap.
The mixed cap can reach 0.6092 at these diagonal caps. These are
hypothetical allocations. A polynomial response can match the price,
first derivative and negative second derivative of a safe quadratic
at any finite grid, including both endpoints, yet exceed 1.68005
or attain it between samples. No flow realization is asserted.

For a [stationary point](ShearColumnCurvatureInverse.lean) of a C²
real Hilbert objective, a full defect ‖I−A H‖ < 1 at the center
forces the preconditioner A to be injective. Self-adjointness of
the Hessian H turns a left inverse into a right inverse by adjunction.
A ball variation bound and a small step then give a unique critical
point in the ball. A projected defect alone can vanish along with
the projected step for the objective −‖x−e‖²/2, with a missed unit
direction e. Its unique critical point lies outside the radius-0.1
ball. Neither existence nor local maximality of the shear challenger
is established by the finite probes.

#### Selecting a possible violation and removing both drifts

The [time-shift test](ShearColumnAuxiliaryShift.lean) requires a
maximum along just one orbit of launch shifts, with the observation
horizon T fixed. At shift s translate the evolving velocity by
evaluating it at y+(mean_y+mean_z)s. The maintained source is unchanged.
For each s optimize the initial scalar again. At a maximum, compare
to transporting this particular scalar disturbance a short time h.
The new optimal price dominates this frozen comparison.

For velocity spend S, fluctuating norm B, best scalar norm A and
reading Y, let W be the terminal scalar norm perpendicular to the
detector. For any finite set of modes let E be their combined excess
enstrophy, the sum of (|k|²−1)₊ times velocity and scalar launch mass.
The heat test keeps rate one on all nonconstant modes and the extra
rate on this finite set. The one-sided derivative gives

    0.384 (B² + A² + E) ≤ 0.384 f − y,
    f ≤ 12 √S A,   −y ≤ 2Y + 2√2 exp(−T) B W.

Here f is launch work against −12 B_z cos z and y is the terminal
reading derivative. Translation cancels the means in that derivative.
With the total scalar norm bound and J > 1.68, three choices of
Young's inequality give, now for the infinite sum,

    E ≤ min(142, 117 + 1.57 S, 51.2 + 9.81 S).

The last shift at s = 4 cannot win by decay. A scalar tuple with
E = 141.5 passes the bare rate inequalities. It violates the diagonal
spend test and supplies no PDE trajectory. At any cutoff N the
unresolved squared norm costs at least N² per unit against the
remaining excess after deducting resolved modes.

For the [drift comparison](ShearColumnReductionDrift.lean), translate
a mean-free shape by ((0.13−T)d−Tc, −0.13d) and add means (c,d).
Here translation by a uses the old field at argument minus a.
The terminal detector stays fixed. Write m(s,x) for the pairing
of the reverse detector with 2 sin(z+x). At phase (s−0.13)d,
six times the launch atom plus the integral gives the forced
reading. The [scalar tests](ShearColumnReduction.lean) imply

    |m(s,x)| ≤ min(exp(s−T), 2 R exp(−T) (1−exp(s−T)))

for mean-free launch norm R. The phase second derivative is −m.
For any competitive shape at price at least 1.677, R < 4.68
and there is a unique maximizing vertical drift. Horizontal drift
costs 0.096 c². For R ≤ 2 the price gain above any trial vertical
drift is at most the squared slope divided by 0.092.

The [combined cover](ShearColumnReductionCover.lean) applies the
diagonal test at the selected launch. Only roll > 0.723 and S < 14.45
remain, giving tail norm ≤ 0.0994 at N = 119, or ≤ 0.10 at N = 92
if S ≤ 3.4. On the entire remaining domain it suffices to bound
one trial drift price plus squared slope divided by 0.0344.
The spectrum is that of the selected launch. This argument does
not move a maximizer between the two tests. It still requires
a cover of the surviving shapes, including the band above 18.

A [second orbit](ShearColumnReductionOrbit.lean) translates by
(−Tc,−Td) before adding the means. For the 61-pair center, assuming
inversion parity, passive contraction, the stated spend, base price
at least 1.677 and |Td| ≤ 1, the loss is at least 0.037 times
the squared launch distance. The [signed pairs](ShearColumnChallengerPairs.lean)
give horizontal and vertical second moments 4.5014898918658875 and
0.7777371921943528. The comparisons require Galilean covariance,
scalar duality, Fourier identification and the stated energy tests.
Neither translation family controls general shape changes.

#### An all-state quadratic cannot pay the target

Use total scalar U, so the source is 6 times the unit sine at (0,1).
At every time the storage is a quadratic plus a linear term and a
constant. The [comparison contract](ShearColumnEnsemble.lean) requires
the drift inequality for all smooth amplitudes of either sign at
almost every time, with a common exceptional set and absolutely
continuous traces along the indicated coordinate paths. D is the
primitive of a state-independent defect. Only the launch and terminal
tests on the constant-vertical-velocity slice are used.

The [Fourier probes](ShearColumnEnsembleBlock.lean) exploit scaling
to kill the cubic drift coefficient. Translations remove the coupling
of vertical mean to cosine rows and the cross terms between different
rows. A vertical shear at frequency one forces the two relevant
cosine weights to agree. Keep both sidebands in this test. These
advection identities and the physical field on the slice are inputs.
There is no assumption of a diagonal quadratic or a finite cutoff.

Take velocities ±18/5 in the vertical direction. The scalar has
coefficients s,r at the unit sines of z and y+z and ±A(c,d) at their
cosines. The [moment path](ShearColumnEnsembleExistence.lean) starts
at (6.93,0.19,0.17). Its two directions are (−60,25)/65 and
(−39,52)/65. The amplitudes are continuous. The storage average
does not see the switch, including when the drift bound has an
exceptional time there. The sensor-band energy jumps by more than
11.91. In contrast a physical path with either constant velocity
has sensor energy derivative −4 times that energy.

The [integer replay](ShearColumnEnsembleReplay.lean) tests every
residual coefficient on both ends of the clock bracket. The bound
extends to the interval by affinity, then to the entire normalized
slab by the coefficient sum. Each component costs less than 2·10⁻¹⁰.
The [squared error](ShearColumnEnsembleError.lean) uses cancellation
of the skew coupling. It accumulates at most 6 times the squared
component allowance on each slab. The degree-19 trial endpoints
agree exactly at the switch. [Rust](../../../crates/navier-arith/tests/shear_tangent/ensemble.rs)
regenerates all 120 signed coefficients, both directions and the six
[captured comparisons](../HomPolyCapture/Meaning/ShearEnsemble.lean).
The kernel also checks the numbers independently.

The launch costs 1.4227008. Uniformly on the time bracket, the
[family floor](ShearColumnEnsemblePrice.lean) is

    C + D(T) − D(0) > 1.7431988743.

This excludes the price 1.68 within the stated class. The witness
is a moment path. It cannot raise the physical lower bound. Conditioning
on the conserved mean allows different scalar linear terms for the
two atoms. Restricting the drift test to a proved reachable region
removes the all-amplitude scaling premise.

#### Paying only for the omitted transfers

The [positive-time test](ShearColumnReachable.lean) uses fluctuation
energy e, gradient energy w and Laplacian energy z. Assume e′ = −2w
and w′ = −2z, with the corresponding signed Fourier sums at positive
times. Start a multiplier at a positive time and take the starting
time to zero. Only energy needs a trace there. Supporting the backward
heat multiplier by tangents gives 2Tw(T) ≤ e(T) log(e(0)/e(T)) when
e(T) > 0. On the lattice the chord across consecutive integers also
works because (λ−n)(λ−n−1) ≥ 0 on every squared frequency λ.

The chord from one to two gives, with q = exp(2T),

    q e(T) + (q²−q) (w(T)−e(T)) ≤ e(0).

Thus the velocity tail beyond disk 18 has norm below 0.0891 at
T ≥ 0.64829 for e(0) ≤ 25. This controls the terminal section only.
The earlier launch and the scalar history still have to be priced.

For the [drift correction](ShearColumnReachableTail.lean), L is the
largest allowed squared output frequency and K the first omitted
squared input frequency. Retain a pair exactly when both inputs
have squared frequency below K. For j = k+l and velocity coefficient
v(k), replace l·v(k) by j·v(k) or any affine combination. Use the
combination proportional to |l|²j−|j|²l when l is omitted. When k
is omitted use the projection of j perpendicular to k. This gives

    (K−L)² |l·v(k)|² ≤ |j|² |k|² |v(k)|² |l|².

The [sharp edge](ShearColumnReachableEdge.lean) j = (5,0), l = (8,6)
attains equality at L = 25, K = 100. At L = 100, K = 10817, the edge
j = (10,0), l = (25,101) rules out even 10741 in place of 10717.
The full omitted sum converges absolutely. Both signs contribute to
each test coefficient sum, weighted by frequency length.

Let M and N bound these sums for velocity and scalar respectively.
With active radius ten, unit weights and gross dissipation allowances,
evaluation through 115 costs less than 0.00295. Retaining terminal
scalar energy in a prospective violation suffices for radius 104 with
finite intercept 1.677027. At the linear peak the [diagonal comparison](ShearColumnReachablePrice.lean)
also restricts velocity spend to less than 14.45. For total scalar
reading Y, scalar launch norm a and velocity spend B, failure requires
Y > 1.68 + 0.192(B+a²). Charge at least Y² against the final scalar
energy. Young's inequality with parameter 2.44 gives an exterior cost

    (7.225 M + 17.579 N) / (R² + 1 − 100)

for evaluation radius R. With M = 1 the [captured arithmetic](../HomPolyCapture/Meaning/ShearReachable.lean)
passes at R = 92 for N = 1, and R = 139 for N = 2.83. Each previous
integer radius fails the same budget of 0.002973. The terminal sensor
pair alone contributes 2√2 to the scalar sum if the correction carries
both coefficients at unit magnitude. A unit cap then cannot persist
continuously to that endpoint. A different terminal majorant might
have a different coefficient cost.

The [Rust tests](../../../crates/navier-arith/tests/shear_tangent/reachable.rs)
compare the four cutoff rows and check the multiplier on signed waves.
A complete proof still needs a finite comparison on the surviving
region with the prescribed launch, terminal and generator inequalities.
In particular, these budgets do not construct that comparison.

#### An obstruction to the strong residual test

The [resolved launch](../../../crates/navier-arith/tests/shear_tangent/branch/ellipse.rs)
has 242 conjugate pairs with j > 0 and j² + 4l² ≤ 324. The common
stream coefficient is 1/√25029, so its energy is one. Use both
vertical parities. On [0,1/256], propose the challenger B and its
linear tangent Z on the disk of radius 28 through degree twelve.
The proposal uses vorticity. Replay differentiates the finished
polynomials and projects the momentum flux on the full sumset
through degree 24. The derivative is on the output. Each launch
rounding costs at most √25029 / 10¹⁴ in norm.

For each q through radius 32, integrate the projected self-force
of Z in normalized time, rounding the signed curl toward an interval.
Square the distance of that interval to zero and divide by |q|².
The sum over representatives exceeds 248.8. This lower bound may
discard outputs. Neither residual upper bound can discard them.
The [captured comparisons](../HomPolyCapture/Meaning/ShearEllipse.lean)
also check both defect caps, the base strain, and the tangent energy
norm and supremum. The polynomial calculations remain Rust inputs.

Here are the [energy and observation tests](ShearColumnEllipse.lean).
D and E are the maximum base and tangent errors. G and g are the
space-time gradient norms of the errors, G on the cell and g up
to the tangent maximum. Test the base equation at the base maximum
and the right endpoint separately. The larger of D² and 2G² is
bounded by the same right side. For the tangent, the trial strain
costs at most 6. Both mixed products with the base error cost at
most 2‖Z‖∞ D g / 16 before doubling. Integrate by parts onto the
tangent error. Its self-stress against the base error costs at most
10 G E g under the mean-free L⁴ test. The resulting E is at most
5·10⁻⁷. Each projected force coefficient changes by at most
2|q| E (2 sup‖Z‖+E) by Cauchy. Use the 65 by 65 square and bound the
exact time mean by 16 times the space-time norm. These continuum
tests and Fourier identifications are explicit premises.

Thus the exact quadratic force norm exceeds 0.985 under the tests.
Allow 0.005 quadratic-force error and 10⁻⁸ base residual. Averaging
the vectors for opposite shifts cancels any common linear coefficient.
At least one sign violates the test

    2000 ‖R‖² + (0.001 + 1/325) r² ≤ 0.01²

at b ≥ 0.016 even without a tail, or b ≥ 0.014 with r = 0.10.
This concerns a specific affine construction and sufficient test.
The four-direction theorem uses penalty 10 and different weights.
There is no implication of positive price curvature.

The [rough launches](ShearColumnRoughTail.lean) give an independent
kernel counterexample at zero base. Two boxes and their conjugates
drive a coherent output box for time 1/(512n²). At fixed norm r the
squared strong cost is at least n²r⁴/(512·1600²). For arbitrarily
large n the input lies beyond any prescribed disk, yet the squared
[weak cost](ShearColumnRoughScale.lean) stays below 200r⁴ for these
same launches. The weak bound here is specific to the construction.

#### Adverse high-frequency launches

**An adverse pair.** The [signed launch](ShearColumnHighHigh.lean)
uses k = (n,n), l = (1−n,−n) with coefficients A(−1,1) and
i C(−1,1−1/n) plus conjugates. Take 0 ≤ A,C ≤ 1 and n ≥ 512.
Both convection orders survive at m = k+l. Projection retains
the vertical component. At k−l even the unprojected magnitude
is only AC/n. Put H equal to the two heat waves, and M equal to
the real vertical m pair with coefficient

    −AC (exp(−s) − exp(−(4n²−2n+1)s)) / (2n²).

Here is how to supply the [remainder tests](ShearColumnHighHighPrice.lean)
for smooth solutions. Integrate each heat exponential to bound
∫‖H‖ and ∫‖∇H‖∞. The k−l residual costs at most AC/(3n³)
since its rate is at least 3n². M has zero self-advection.
Charge mixed terms by ‖M‖ ≤ AC/(2n²), ‖∇M‖∞ ≤ AC/n².
Testing the error against itself leaves only the strain of H+M
and the defect, giving the stated exponential bound by Gronwall.
Freeze the free optimal launch. Its free evolution is
exp(−2T−2s) g/0.384 with g = 2 cos(y+z). Its advection paired
against the free reverse detector integrates to zero by divergence.
The scalar error costs 12‖B‖ + 1.44‖B_y+B_z‖ per unit time.
In the reading, H misses both source shifts, M supplies the explicit
low response, and the velocity error costs at most 12 times its norm.
Move the remaining derivative onto the free detector, paying at most
twice the directional velocity norm times the scalar error norm.
The reverse energy test pays twice the integrated directional norm.
These estimates control all generated modes.

* If both waves are omitted and A = C, F increases by between
  0.66 C²/n² and 0.83 C²/n² while J drops by at least 0.57 C².
* If only l is retained and A = C/n², J increases by at least
  0.17 C²/n⁴. For the [single wave](ShearColumnHighHighCore.lean)
  heat and transport preserve the cosets of ±(0,1) for the forced
  field and ±(1,1) for the passive field. Uniqueness gives this
  support and the passive energy law gives the norm comparison.
  The Pell relation 2n² = N²+1 realizes this split at arbitrarily
  large integer cutoffs, for example (985,1393).

This excludes a uniform exponential estimate of the best priced
improvement at every resolved launch. Neither launch is a violation
of the proposed global ceiling.

**Packet control.** The [rational packet test](../../../crates/navier-arith/tests/shear_tangent/replay.rs)
isolates the quadratic velocity return through (1,0). Take N = 1392
and waves (985+j,985) with coefficients iʲ times the perpendicular
wavevector and include conjugates. At equal energy, N² times the
reading per unit spend lies in (0.37,0.38) for two successive waves
and (0.71,0.72) for 32. Adjacent products add coherently.

For a second test take 96 × 96 carriers (10000+j,8000+k) at N = 12806,
with phases i^(j−k) and the same unnormalized polarizations.
Differences (1,0) and (1,2) have opposite phases and both projected
readings are positive. Their combined scaled return lies in
(0.886,0.887), above the single-channel bound 6N²(q−q²)/(2N²−1)
with q = exp(−T). Rust encloses each positive projected weight to
10⁻¹², uses the full peak decay bracket and charges the fast transient
by q²/(2N²−2). These finite sums are independent regression checks.

[Packet control](ShearColumnPacket.lean) symmetrizes both orders of
the projected convolution at m. Reflection k ↦ m−k preserves the
completed finite support. The vertical source is bounded by |m_y|
times the energy, half the full signed-lattice squared mass. Under
free heat flow the energy decays at rate at least 2N². Integrating
the velocity row and then the detector row bounds the absolute
reading per spend, for 2N² > 5, by

    6 [ H(2,1)/(2N²−1) + H(2,5)/(2N²−5) ],
    H(d,r) = (exp(−dT)−exp(−rT))/(r−d).

The estimate is independent of packet size. It covers only the
quadratic velocity path. Direct scalar advection, passive variation
and higher orders need their own estimates.

### Signed return on a common flow

The [finite Fourier equations](ShearColumnGalerkin.lean) use one real
solenoidal velocity history V, including its drift. Retain both signs
of the detector and source. For output j and input m the transport
entry is i m · V(j−m). Incompressibility lets j replace m. Conjugacy
then gives a skew matrix K. Write D(j) = |j|² − 1 and G(t) = K(T−t) − D.
The full complex array uses the real inner product. Its squared norm
counts both conjugates, so physical energy is half of that.

[Scalar duality](ShearColumnGalerkinPrice.lean) derives the observation
from the forward disturbance u, with forcing −K U for U = 12 sin z.
Set a(t) = exp(−t) U / 2, c = exp(−2T) / (8β). The reverse detector
X starts at 2 cos(y+z) and solves X′ = G X. The scalar-optimized price
before subtracting transverse spend is bounded by

    ∫ ⟨a,X⟩ + ⟨a(T),X(T)⟩ + c ‖X(T)‖².

There are two useful ways to certify an upper estimate.

* [Signed work](ShearColumnReturn.lean) tests the trial residual
  r = x′ − Gx against a backward path p. The [split identity](ShearColumnReturnSplit.lean)
  explains why a backward path confined to the same compression loses
  the signed credit. [Enlarge the backward solve](ShearColumnReturnGalerkin.lean)
  and change its source to a − 2c r with p(T) = a(T) + 2c x(T).
  This estimate assumes an exact detector trajectory exists. The
  remaining cost depends on the spill of p across the larger boundary
  and its spectral gap.
  For [horizontal jumps](ShearColumnReturnWindow.lean) of size at most
  m, a trial of width n needs width n+m for this source. The spill is
  confined to the next m layers. A gap of (n+m+1)² requires exclusion
  of vertical frequency zero.
* [Direct forward testing](ShearColumnGalerkinResidual.lean) at β = 0.192
  needs only the forward scalar solution. For a continuous trial detector
  x with the exact seed and a continuous test p let s = p′ + G* p + a.
  The [time grid](ShearColumnGalerkinGrid.lean) charges each cell width
  times an upper bound on the following signed density over its interior

      ⟨a,x⟩ − ⟨p,r⟩ + ‖r − 2t s‖² / 4.

  Add ⟨a(T),x(T)⟩ + c ‖x(T)‖² + 2T ‖a(T) + 2c x(T) − p(T)‖².
  The proof uses Y(t) = exp(−t)(u(T−t)+U)/2 and the nonnegative term
  t ‖Y−p‖². It vanishes at observation. The launch price absorbs the
  unknown part at T because T exp(−2T) ≤ 0.192. Derivatives may jump
  at knots. Point samples alone do not certify a cell.

These tests apply to any forward Galerkin solution on the stated band.
The velocity history must be supplied. They do not bound the velocity
optimization, certify an approximate velocity against Navier–Stokes,
or justify an infinite-dimensional limit.

#### Four corners for a two-harmonic family

Take B_y = 0 and B_z = −2A exp(−s) cos y + 2B exp(−4s) sin(2y),
where 1.65 ≤ A ≤ 1.95 and −0.68 ≤ B ≤ −0.38. Spend is A² + B².
There is no drift. Both harmonics solve the heat equation and their
advection vanishes. The relative phase is fixed. The
[rectangle theorem](ShearColumnGalerkinBox.lean) keeps the same trial
detector, dual and mesh at all four corners. The defects are affine in
the velocity, so the density is convex. Subtract 0.192 times the tangent

    2 (1.8 A − 0.53 B) − 1.8² − 0.53²

instead of the quadratic spend. This preserves convexity and gives an
upper bound. Interpolation acts on the certificate. No convexity or
affinity of the true scalar trajectory is assumed.

The [Rust replay](../../../crates/navier-arith/tests/shear_tangent/galerkin.rs)
uses the sine convention. Translating y by π/2 takes the sine detector
and velocity to the cosine convention above. The unit phase for (j,1)
is −i iʲ. Lean checks both signed differences in the transport stencil.
The trial paths use |j| ≤ 6, interpolated linearly on 1,024 cells.
Residuals include |j| = 7,8 and both vertical signs. The coefficients
are enclosed over each whole cell using the peak bracket and alternating
Taylor bounds. Euler steps only propose nodes at the center of the box.

The Rust run reaches 1.66913262258821 at the worst corner. Its
64-cell control fails the 1.68 test. The cross-language test recomputes
the four operands of the [captured comparator](../HomPolyCapture/Meaning/ShearGalerkin.lean).
Lean supplies independent witnesses below those same thresholds.
The comparison proof does not rely on correctness of the Rust integrator.

The [Lean proposal](ShearColumnProposal.lean) packs the two arrays at
each knot as a natural number. Any proposal must pass the [seed and
grid checks](ShearColumnTrial.lean). [Signed intervals](ShearColumnBall.lean)
use a center and radius in units of 10⁻¹². Powers of a single enclosed
[decay step](ShearColumnHeatTicks.lean) bound the exponentials at both
ends of each cell. Monotonicity and [linear interpolation](ShearColumnInterpolant.lean)
then enclose the [full residual](ShearColumnCell.lean). Each
[64-cell sum](ShearColumnFees.lean) is checked by kernel reduction.
[Removing the offset](ShearColumnAccount.lean) gives these upper bounds
after the affine launch charge.

| A | B | Lean | Rust |
| ---: | ---: | ---: | ---: |
| 1.65 | −0.68 | 1.666177146015 | 1.66681050867313 |
| 1.95 | −0.68 | 1.635235782305 | 1.63595492215849 |
| 1.65 | −0.38 | 1.668531522548 | 1.66913262258821 |
| 1.95 | −0.38 | 1.623845476719 | 1.62450782662985 |

The same price allows exterior scalar energy. For projected Y with
dual residual q, require q orthogonal to both trials and exterior
squared mass e satisfying e′ ≥ −2⟨q,Y⟩ in reverse time. Adding t e to
the tested quantity cancels this exchange. At launch, e(T) is bounded
by exp(−2T)/2 times the physical exterior spend. `Projected.ofExterior`
derives the exchange test from a skew coupling that annihilates both
trials and a reverse exterior equation with nonnegative free work.
For the two harmonics above, [exterior exchange](ShearColumnExterior.lean)
now follows directly from the infinite vertical +1 sector. Subtract the
retained energy from twice the sector energy. Skew transport cancels
in the full sum. The missing heat work has the favorable sign, and
the two guard rows separate both trials from the omitted modes.

The [physical projection](ShearColumnPhysicalClassical.lean) starts from
a real, periodic classical solution of

    u_s = u_yy + u_zz − B_z (u_z + 12 cos z).

The state is continuous up to the endpoints in the uniform norm.
The time derivative is continuous in that norm on the interior, with
continuous spatial derivatives through order two in each variable on
each interior slice. Fourier projection gives the sector equation and
identifies the signed reading with the mean of u cos(y+z). The sector
launch cost is at most the mean of u² divided by two. Both means use
probability measure on the two-torus. The result assumes a solution
exists and uses the specified heat flow for the transverse velocity.

At the linear peak the [physical bound](ShearColumnCertified.lean) is
**1.668531522548 + 0.192 r**, where r includes both velocity spend
and scalar launch cost. At budget four the signed observation is at
most **2.436531522548**. This covers the full amplitude rectangle
at its fixed relative phase.

#### Both quadratures and vertical drift

Allow a constant vertical speed d and set

    B_z = d − 2a exp(−s) cos y + 2 exp(−4s) (b sin(2y) + c cos(2y)).

Writing (b,c) = ρ (cos θ, sin θ) allows every relative phase.
[Physical projection](ShearColumnPhasePhysical.lean) retains d in
both the scalar transport and the forcing. Transverse launch cost
is a² + b² + c² + d²/2. The [infinite sector](ShearColumnPhaseExchange.lean)
has the same two guard rows because neither quadrature jumps farther
than two and drift acts on the diagonal.

The [quarter-time test](ShearColumnPhaseGrid.lean) weights the
squared dual mismatch and exterior mass by t/4. Scaling the trial
detector by four in the original rate inequality gives a density of

    ⟨source,x⟩ − ⟨p,r⟩ + ‖r − (t/2) s‖².

The original terminal estimate still applies. In translated
coordinates take the positive vertical trial X + i d Q, its conjugate
on the opposite sign, and a real dual P. The [row identity](ShearColumnPhaseDensity.lean)
retains the signed work of drift against the imaginary correction.

At the linear peak the [uniform certificate](ShearColumnPhaseUniform.lean)
gives the following line for every real a, b, c, d with transverse
spend s = a² + b² + c² + d²/2 ≤ 4 and scalar launch L.

    |mean u cos(y+z)| ≤ 1.6611 + 0.192 (s + L)

Thus a single column with s + L ≤ 4 has absolute reading at most
**2.4291**. The same bound holds for the mean of absolute readings
in any finite probability mixture with mean s + L at most four.
The per-column restriction is on s alone. The first cosine is still
anchored to the detector. Columns with larger transverse spend,
other transverse profiles and other observation times are outside
this uniform certificate.

The [trials](ShearColumnPhaseTrial.lean) interpolate X, P, Q on
256 cells. Each cell encloses 17 rows, including the guards. The
[coefficient replay](ShearColumnPhaseRanges.lean) encloses the
coefficients of 19 monomials in (a − 1.72, b + 0.53, c, d) through
degree four. The [price](ShearColumnPhasePrice.lean) uses the lower
endpoint for a negative monomial and the upper endpoint otherwise.
This keeps the sign of mixed terms such as c d through integration.

The signed estimate combines three trials with a parity bound.

* For a ≥ 1.55 the [heat trial](ShearColumnPhaseProposal.lean)
  uses Q close to 0.65 t X at the nodes. Its [single-trial bound](ShearColumnPhaseCertified.lean)
  reaches down to 1.4224 with a larger constant.
* Two [sets of polynomials](ShearColumnPhaseCurves.lean) supply nodes
  for −2 ≤ a ≤ −0.8 and 0.8 ≤ a ≤ 1.55. Both extend inward to
  magnitude 0.6 if d² ≤ 4. The [overlap estimates](ShearColumnPhaseBoundOverlap.lean)
  apply to the checked interpolants regardless of how the nodes were found.
* Only the first harmonic transfers energy between even and odd rows.
  The [parity estimate](ShearColumnPhaseSmall.lean) covers |a| ≤ 0.6
  and also |a| ≤ 0.8 if d² ≥ 4. At a = 0 the all-time bound reduces
  to exp(−2T) √L for every T ≥ 0.

A [half-turn](ShearColumnPhaseFlip.lean) in y negates both a and the
reading while preserving the two launch costs. Applying the signed
estimate to both orientations gives the absolute bound.

#### Free detector phase and uncapped mixtures

The [phase-free replay](../../../crates/navier-arith/tests/shear_tangent/modulus.rs)
gives a computer-assisted intercept below **1.63** for the same two
harmonics, with no per-column cap. At mean cost four this gives
**2.398**. [Lean's mixture theorem](ShearColumnModulusLine.lean)
is conditional on `Covered`. The [captured comparisons](../HomPolyCapture/Meaning/ShearModulus.lean)
verify the two final ratios. The Rust subdivision and residual
calculation are outside the kernel.

Translate y so the first wave is a cosine. Translation preserves both
launch costs and rotates the reading. With q = exp(−T), start W at
horizontal mode one, remove vertical heat and drift, and solve

    W′ = W_yy + i (B_z(T−t) − d) W.

This smooth bounded potential gives a classical detector by heat
Duhamel iteration in every integer Sobolev space. On each fixed space
the k-fold integral is bounded by (CT)ᵏ/k! and the equation gives the
time derivative two orders lower. The [reverse pairing](ShearColumnModulus.lean)
uses z exp(i d t) W for any unit z. With m = W₀, bound the modulus
minus 0.192 times total spend by

    6 (q |m(T)| + ∫ exp(−t) |m(t)| dt) + q² ‖W(T)‖² / 0.768
      − 0.192 (a² + b² + c²).

The omitted drift charge is favorable. At spend S ≥ 25 the total
scalar energy estimate already gives 6 + q²/0.768 − 0.192 S < 1.63.
Smooth scalar launches are dense in L² and differences contract, so
the same estimate extends by completion.

**Between vertices.** For one coordinate of half-width h the integrated
multiplier norm per unit change is bounded by A = 2(1−q) for a and
(1−q⁴)/2 for b or c. Indeed each Fourier shift is an isometry and
the two shift coefficients have magnitude exp(−j(T−t)), j = 1 or 4.
[Endpoint differences](ShearColumnModulusTransfer.lean) cost at most
2h A(t), using the integral up to t. The chord with weights l,r
has error at most lr (2h A)²/2. The [price](ShearColumnModulusChord.lean)
charges at most 6.713 times this error, plus 0.192 lr (2h)² for the
variance in spend. Apply the bound one axis at a time. Each leaf pays
its largest vertex price plus 3.26 hₐ² + 0.92 (hᵦ² + h꜀²).

The map Wⱼ ↦ (−1)^(j−1) Wⱼ flips a. Composing with conjugation flips
c alone. Both preserve every modulus and the seed. Thus the two
initial boxes cover [0,5] × [−5,5] × [0,5], split at a = 2.5.
Only boxes with minimum squared radius at least 25 can be discarded.
All other boxes pass all eight corners or split exactly into eight
children. Running out of grid precision fails the test.

**At vertices.** The replay uses units of 10⁻¹⁴, including the whole
peak bracket. On each of 32 slabs of length H = T/32, the trial Q
has degree ten in x = (t−t₀)/H and rows −10 through 10. Each next seed
is the exact sum of the preceding coefficients. Contractivity bounds
the uniform state error by the sum of the slab residual bounds for
Qₓ − H Q_yy − i H (B_z − d) Q. The componentwise sum of absolute
real and imaginary parts dominates the spatial L² norm.

* For degrees k−1 solved by integer division, each component of the
  derivative loses less than k ticks. Charge the interval radii of
  H times the squared row index and both shifts of each wave.
* For each Qₖ charge all multiplier terms from order 10−k onwards.
  Successive absolute Taylor coefficients have ratio ≤ 4H ≤ 1/2.
  Four times the first coefficient covers both shifts and the sum.
  Also charge the last heat term and all outgoing shifts from the
  two outer rows on each side. No residual reaches beyond row ±12.
* The trial mean differs from its chord by at most the sum of
  |Qₖ,₀| (x−xᵏ) for k ≥ 2. Integrate the product of the upper chords
  of the endpoint moduli and exponential, weighting the error by the
  left exponential. The endpoint atom and time integral together have
  weight one. Add the uniform state error once here and again before
  squaring the terminal norm for the passive prize.

The 64-box pilot on [1.5,1.9] × [−0.8,−0.3] × [0,0.35] reaches
1.64256950115415. The adaptive cover uses 2,030 accepted leaves and
2,982 distinct evaluated vertices, reaching 1.62997014469849.

#### Failures of symmetry-based reductions

* At (a,b,c) = (1.65, −0.38, 0.56) and the linear peak, the
  [infinite detector](ShearColumnPhaseObstruction.lean) strictly
  prefers d = −r to d = 0 for every 0 < r ≤ 0.00005. After charging
  0.192 times the launch cost the gain is at least 0.055 r at fixed
  phase and 0.0005 r against every drift-free unit projection after
  phase optimization. Drift rotates the modes without changing their
  masses. The [adjoint and source identities](ShearColumnPhaseObstructionLink.lean)
  match the physical Fourier convention and the comparison includes
  every square-summable drift-free scalar launch. This compares
  penalized prices at fixed harmonics. Forward PDE existence and
  duality would be needed to transfer this witness to physical flows.

* [Harmonics four and seven](ShearColumnInterference.lean) use detector
  2 sin(y+z) and launch B_z = −2a sin(4y) − 2b sin(7y). To use the
  cosine detector above, translate **both** fields by y ↦ y + π/2.
  The launch then becomes −2a sin(4y) + 2b cos(7y).
  The choices (a,b) = (0.1, ±0.1) give identical two-time products
  C(t)* W C(s) for every
  diagonal W on the exterior of j = −1,0,1. A path through two exterior
  rows sees the sign because 4 + 4 − 7 = 1. The [infinite solutions](ShearColumnInterferenceExist.lean)
  have identical modal energy histories but [opposite forced readings](ShearColumnInterferenceSign.lean)
  of magnitude at least 10⁻⁹ for 1/2 ≤ T ≤ 2/3. This obstructs recovering
  the [signed center work](ShearColumnInterferenceWork.lean) from those
  data at fixed phase. Translation by π in y relates the two launches
  and reverses the detector. Optimizing phase erases the difference.
  Spend is only 0.02. This example does not challenge the ceiling.
* Back with the cosine detector, for the inversion R,
  [the roll and drift](ShearColumnParityFlow.lean)
  B_z = −2b exp(−s) sin y − 2b project to zero. At the linear peak for
  0 < b ≤ 1, each component alone loses against zero but their
  [combined optimized price](ShearColumnParityDrift.lean) wins by at
  least 0.35 b². The proof retains [passive mass](ShearColumnParity.lean).
  Pointwise projection fails even though [phase alignment](ShearColumnParityAlign.lean)
  preserves the model supremum through b = 2.65. The real-space wave
  identities and the infinite ladder still require Fourier synthesis,
  Parseval and scalar duality for a continuum conclusion.

### A sharp instantaneous long-box obstruction

For streamwise spacing h = 1/L let M be total squared Fourier mass, D
the vertical mass on (a,0,0), and R the projected linear energy pairing.
[Two exceptional edges](ShearLongBoxEdge.lean) link drift to its first
sidebands. The positive root c of c(c+1) = 18 is the sharp uniform
constant. [Summing the edge prices](ShearLongBoxGrowth.lean) for
solenoidal, mean-free real coefficient arrays with finite mass and
dissipation gives

    R ≤ (c − min(1/4, h²)) M
    ((2c+1) D − (c+1) M)² ≤ 120 M (c M − R).

As R/M approaches c, D/M must approach (c+1)/(2c+1), about 55.85%.
A [real six-mode trial](ShearLongBoxTrial.lean) reaches at least
c − 25h²/8 and violates the cube estimate 10/3 for every L ≥ 3.
The trial has zero spanwise label, while the linear detector has
spanwise label one. Terminal symmetry breaking remains open. A more
selective next estimate would price vertical drift separately in the
adjoint stress and test it against pairs of chains separated by the
detector wave.

To run the combined [shear verification](../../Verification.md#verify-the-shear-bounds)
from the repository root, use the pinned extraction bundle and run

```sh
(cd proofs && lean --run VerifyShear.lean)
```
