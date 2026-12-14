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

From the repository root, run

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

```sh
(cd proofs && lake build +Navier.CyclicTail.AnalysisAudit +Navier.HomPolyCapture.Meaning.ShearQuartic +Navier.HomPolyCapture.Meaning.ShearCrossover +Navier.HomPolyCapture.Meaning.ShearRetiming +Navier.HomPolyCapture.Meaning.ShearBranch +Navier.HomPolyCapture.Meaning.ShearSwitch +Navier.HomPolyCapture.Meaning.ShearChain +Navier.HomPolyCapture.Meaning.ShearColumn +Navier.HomPolyCapture.Meaning.ShearGalerkin +Navier.HomPolyCapture.Meaning.ShearResidualFrame +Navier.ShearSchurCapture.Certificate +Navier.ShearJetCapture.Certificate)
merci capture check hom-poly-direct shear-jet shear-schur fourier-schur --repo-root "$PWD" --verify-profiles
(cd proofs && lake env cargo test --locked -p navier-arith --test shear_tangent --test shear_residual --test shear_chain --test shear_storage -- --include-ignored)
```
