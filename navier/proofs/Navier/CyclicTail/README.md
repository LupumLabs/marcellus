# What returns to the low modes?

Take viscosity one, velocity `6(sin z, sin x, sin y)` and the real strong
Fourier coordinates in `Lattice.lean`. Let H = I + K be the tail operator
extended by the identity on cube two. Cube N retains all three coordinates
with absolute value at most N. The **greatest real-part floor** lies in
**[0.688453, 0.688455)**. `FiveCertificate.lean` proves this interval and
a two-sided inverse norm bound of 1000000/688453. Use `Admissible.of_five`
to pass the lower bound to a stencil realization. Smaller proofs give
0.4902 by a signed edge scan and 0.64 by grouping two-step paths.

## Use the finite solve where it is observed

For Hx = f with f supported in cube 3 and **any** approximation w supported
in cube 20, write P for the indicated closed-cube projection. Lean proves

```text
‖P₃(w − x)‖ ≤ (5000/2451) ‖P₂₀(Hw − f)‖ + 10⁻¹⁸ ‖f‖.
```

`FiniteSection.lean` proves existence of the exact finite solve by extending
the compressed operator by the identity. For that solution the residual
vanishes inside the cube. Its outgoing size is controlled by the primal
boundary layer. Its effect on the readout is controlled by an adjoint
solution forced inside cube 3. Both factors decay. A second finite solve
estimate in `Galerkin.lean` charges the measured interior defect of w. Numerical applications
still have to enclose that defect, including representation error. This is
a low-mode estimate. Whole-inverse recovery still needs its own hypotheses.

The localization constants below use the original 0.4902 floor.
For other radii, start with `Galerkin.low_error`. At readout radius r and
solve radius r+d+1, use d primal steps, the outgoing crossing, and d+1
adjoint steps. For each axis, `Shell.lean` isolates the one incoming shift
on each face. `Propagation.lean` charges just the energy on the lost layer.
This yields the squared-energy ratio

```text
2500² / (2500² + (817 t)²),     2500/817 = 3/(2 · 0.4902).
```

For the step from |kᵢ| > s to |kᵢ| > s+1, t is s on the primal side and
s+1 on the adjoint side. At s = 0 both use nesting alone. Iterating on
each axis before taking the union pays for the three axes once per trip.
Orthogonality to the new exterior solution suffices, including when the
Galerkin residual itself is nonzero there.

`slab_energy_step` rounds up on an arbitrary fixed grid. The captured code
is total and returns the least integer covering this ratio times the input
cap (`Capture/Slab.lean`). `slab_energy_sound` supplies the analytic meaning.
A positive cap stalls at one grid unit. The cube-20 theorem uses the exact
products before rounding, so it remains useful below that resolution.

## What survives a long jump?

Keep the viscosity and cyclic amplitude fixed. For H = operator + E with
‖E‖ ≤ η < b = 16/25, write γ = b − η. The same floor controls the true
compression and the infinite operator. `Hybrid.lean` compares the perturbed
adjoint solve to the reference solve. Only the latter uses propagation.
For Hx = f and R = Hw − f, at readout radius three and N ≥ 4,

```text
‖P₃(w − x)‖ ≤ ‖P_N R‖/γ + (D + η/(b γ)) ‖Q_N R‖,
D = sqrt(3 / ∏_{s=4}^N (1 + (817 s/2500)²)) / b.
```

Here Q is the exterior and P = I − Q. A measured defect for a surrogate
matrix needs an additional bound on the retained action error on w.
Exact assembly can require shifts through 2N. In `HybridBounds.lean`,
`hybrid_local` charges just the last occupied shell for the reference
crossing and η‖w‖ for all additional crossings, provided f and w are
supported inside N. A tighter enclosure of the true outgoing residual
also works. For a family of right-hand sides use operator norms throughout.

At N = 20, `check_cube20_return` uses bD ≤ 2921448/10¹⁶ and γ ≤ b.
Use units of 10⁻¹⁶ for η. Use a separate common grid for the three
residual caps and the tolerance. Round the caps up and tolerance down.
`Return.lean` proves the captured acceptance implication both for one
candidate and for maps on a common input space. The checker needs no
adjoint array. Binding the supplied caps to the true equation, including
representation and roundoff errors, remains the caller's responsibility.

Before solving, `hybrid_block` in `HybridBlock.lean` gives an operator
bound for the difference of the infinite and exact finite inverse blocks.
With C = 3√3/(2(N−1)) and A = C/(b√A_N), where A_N is the primal
attenuation product from 3 through N−2, the bound is

```text
(D + η/(b γ)) (A + sqrt(1 + (C/b)²) η/γ).
```

The product retains the unperturbed, mixed and quadratic terms. At
η = 10⁻⁶ it is below 3.91 × 10⁻¹² at N = 20. Its quadratic term alone
exceeds 10⁻¹⁴ at every N. Further improvement needs more information
about the perturbation or a measured residual.

### Two physical controls on the same lattice

Take equal third-polarized impulses u at (0,±3,0). Both the source
f = operator u and readout g = operator* u are supported in cube three.
Add the conjugate velocity pair with i times its Fourier coefficients
equal to ±c e₂ at ±m e₁.

For m = 1, omitting the pair from assembly leaves u as an exact
solution of the surrogate at every N ≥ 3. Its true residual h = E u
is supported in cube three and has norm 2|c|/3. Both the measured
solve defect and the true exterior residual vanish. Yet for Hx = f,
`LongJump.retained_obstruction` proves

```text
‖P₃(u − x)‖ ≥ γ (2|c|/3) / (‖operator‖ + η)²,    8|c|/9 ≤ η < b.
```

Indeed H(u − x) = h, so the energy pairing sees only the low error.
This first-order cost is why `Cube20Residual` includes `assembly`.

For m > N, u still solves the true finite
equations. For m > 2N, every retained matrix entry stays unchanged.
The outgoing vector h = E u has squared norm 4c²/9 and
E* u = −9h/(m²+9). Thus both signs contribute to the return.

`LongJump.weighted_obstruction` takes any W ≥ 1 and chooses
2|c|(1/3 + m/9)W = η. It proves the low inverse block error times
‖f‖ ‖g‖ is at least

```text
81 γ η² / ((m+3)² W² (m²+9) (‖operator‖+η)²).
```

Taking m = N+1 and W = exp(ρm) limits the uniform exponential rate to
twice the width up to polynomial factors. W = (1+m)^a obstructs uniform
superalgebraic decay. The example varies the field with N. It gives no
lower rate assertion about one fixed field.

### A weighted budget restores two-way decay

For the family of real pairs g(±j e₁) = ±cⱼ e₂, supply a summable
majorant of 2|cⱼ|(1/3 + j/9) W(j) with sum at most η. Take c₀ = 0.
Use a nondecreasing submultiplicative weight with W(0) = 1.
`Envelope.harmonic_return` proves operator-norm convergence of the
series and a bound for the cube-three return at solve radius N.
Choose 3 ≤ m ≤ N with α < b, where

```text
α = η + 3(W(1) − 1)/(m − 1),    L = W(N + 1 − m),    C ≥ 3√3/(2(N − 1)).
‖P₃(H⁻¹ − F_N)P₃‖ ≤ 3(C + α) / (L(b − α))².
```

Here F_N is the exact Galerkin inverse extended by zero. The Lean
theorem indexes the solve radius by `N + 1`. For W(j) = exp(ρj)
the two factors of L give the full doubled exponent for fixed m.
For W(j) = (1 + uj)^a with fixed u > 0 and a > 0 the same estimate
gives power 2a. Reducing u can make α affordable at smaller radii.
At u = 0 the weight is constant and gives no decay.

`DirectionalWeight.lean` caps the weight on each coordinate separately.
It equals one through m and reaches L outside the corresponding slab.
Only two reference shifts change the weight. The adjoint estimate uses
the reciprocal weight. `HarmonicWeight.lean` bounds both directions
for the infinite series. For a more general E, `WeightedReturn.lean`
requires bounds for E and its adjoint in each weighted norm as well
as an unweighted bound. The coefficient proof covers the aligned
pairs above. It does not yet handle arbitrary three-dimensional tails.

`analytic_cube29` proves a return error at most 10⁻¹⁴ at N = 29 for
the aligned family with ρ = 1 and η ≤ 10⁻³. It uses W(j) = (27/10)^j,
m = 10 and C = 13/140. The result concerns truncation alone. For
an inexact solve the retained residual still needs its own allowance.

## Two different squares

* **K².** Checkerboard parity reverses every shift. `Parity.lean` transfers
  the floor to the ceiling 1.5098 and proves invertibility for signed
  amplitudes |a| < 60000/5098. For forcing f and observation g on the same
  color, x solving Hx = f at amplitude six satisfies
  `|2(1 − 0.5098²) ⟨x,g⟩ − ⟨f,g⟩| ≤ ‖f‖ ‖g‖`. Orthogonal ports therefore
  cost at most 0.675582 times the norm product. The one-sided inequality on
  K² matters. A unit transverse impulse at (0,3,0) gives ⟨K²x,x⟩ = −9/5,
  ruling out a norm contraction argument for K.
* **B² with B = (K + K*)/2.** Here a weighted row test on grouped blocks
  of B² controls ‖B‖². `WeightedSquare.lean` proves the implication on
  the infinite lattice by passing from finite sums to their limit. The
  integer witness in `SquareScan.lean` and the exterior estimate in
  `SquareFar.lean` discharge the row hypotheses at 0.1296.
  `SquareCertificate.lean` gives the 0.64 floor. Any isometric stencil
  realization inherits it through `Admissible.of_square` and Parseval.

## What is checked

`SymmetricStencil.lean` expands the actual adjoint pairing. A walk must
stay in the tail at every site. `PathGroups.lean` checks a permutation of
all 36 walks and their common endpoints. That leaves one diagonal group,
six straight groups and twelve corners. `FractionBlock.lean` sums their
integer numerators over exact common denominators. A quadratic formula
only proposes caps. `Gram3.lean` proves them independently by completing
squares on a three-dimensional Gram matrix. No rounded path or numerical
eigenvalue enters this proof.

A reflection contributes a sign on each edge. The sign factors into a
phase at each endpoint, so both routes around a corner transform together.
`SquareSymmetry.lean` and `Orbit.lean` justify scanning absolute coordinates
in cyclic order with a maximum first. The 204 triples include ties and
inactive core modes. The kernel checks one line at a time to bound memory.
Every row starting beyond cube seven has both halo layers outside cube
five, where the weights are one.

## What the perturbation budget buys

For ν I + (a/6) K + E, give a viscosity lower bound ν₀ and caps |a| ≤ A
and ‖E‖ ≤ η in the strong coordinates. On a common positive grid, round
ν₀ down and both caps up. **Round a required minimum floor up.** Acceptance
certifies exactly the claimed lower bound `grid × target` and gives an
inverse norm bound of `1 / (grid × target)`. Round a proposed floor down
only if the weaker guarantee suffices. For example, on a 0.001 grid,
0.688455 requires target 689. Accepting 688 would certify only 0.688.

| Rust check | Sufficient floor | Lean inverse |
| --- | --- | --- |
| `check_perturbed_floor` | ν₀ − 3 A / 50 − η | `inverse_of_budget` |
| `check_direct_floor` | ν₀ − 103849 A / 2000000 − η | `inverse_of_direct_budget` |

Both checks require a positive target, admit equality and return the same
statuses. The caller binds the enclosures to the actual operator. At unit
viscosity, amplitude six and zero remainder the direct check accepts
688453 millionths. Its rejection of 688454 leaves that value open.

With only these enclosures the **best uniform floor** is exactly
ν₀ − (1 − `optimalFloor`) A / 6 − η. In `UniformFloor.lean`,
`uniform_floor_iff` proves necessity by taking ν = ν₀, a = A and E = −η I.
It proves sufficiency for either sign of a and arbitrary bounded E.
A smaller charge for E needs additional structure. Neither test alone
implies a decay rate for the perturbed stencil.

### Measuring the velocity through cube ten

At amplitude six, charge each transverse coefficient by its length times
1/3 + |p|₂/9, including both members of each linked pair. Give
`check_velocity_loss` a total cap T ≤ 0.01 and a cap on the part through
cube ten. Round both up in units of 10⁻⁸. With L the smaller cap and
H = T − L, compare the allowed loss, rounded down in units of 10⁻¹⁸, to

```text
0.707107 L + 0.00000022 H + 1.63 H².
```

`Capture/Velocity.lean` proves this allocation dominates every allowed
split. `RemoteLoss.lean` needs a normalized ground vector, a spatial gap
on its complement, ground leakage, a sensitivity bound and bounds on the
two remaining perturbation blocks. Shifts from eleven leave the cube-five
block zero. The two-dimensional example `quadratic_obstruction` loses
energy even with zero diagonal sensitivity. These estimates apply to
the symmetric parts in the real pairing. A scalar remainder norm alone
cannot buy this discount.

For T = 0.01 and L = 0.00001 the loss is at most 0.0001697474308 under
those hypotheses. `measured_floor` and `scaling_obstruction` in
`Capture/Recovery.lean` use the existing lattice floor and Rayleigh vector
to compare against scaling the reference by 1 + 1/1600 at cost 0.005.

### When does a remote perturbation leave the floor unchanged?

Under the remote hypotheses with zero ground expectation and 0 < η ≤ 0.01,
`Sensitivity.unchanged_iff` requires exactly Vu = 0. For an orthogonal
trial response w, `bracket` uses u − ηw as a witness and prices its
residual on each side of the cube to give a uniform bound. In a complete
space, if an isometry fixes u, commutes with A and reverses V,
`odd_response` solves (A − βI)w = Vu on the ground complement. With
q = ⟨Vu,w⟩, loss lies between η²q/(1 + η²‖w‖²) and η²q plus a quartic
residual charge. The Fourier symmetry still needs checking for each family.
Zero expectation alone permits a cubic term. For A = diag(1,5/4) and
V = [[0,1],[1,−1]]/4, `cubic_obstruction` proves loss above η²/4 + η³/5.

`Response.lean` instead measures one actual inverse entry for the
reciprocal harmonic in `LongJump`. For every 3 ≤ N < m the probe solves
the compressed system. With m ≥ 100, W ≥ 1 and saturated weighted budget
0 < η ≤ 0.01, `weighted_response` bounds ⟨probe − x, readout⟩ for the
infinite solution x by the following expression with relative error
at most 68/m².

```text
81 η² / ((m + 3)² W² (m² + 9))
```

The four satellites have no direct coupling and their polarization
removes the growing stretching term. The estimate covers this scalar
measurement. Other polarizations and the full low block remain open.

## A strong inverse beyond the real-part floor

At amplitude twenty the existing Rayleigh vector has negative energy.
`StrongTest.Record` requires three estimates for a single retained test S
at twenty. Bound its norm by 7/4, the defect of SA from identity by
1/10000 and the norm of (SE + C*)/2 by 21/50. Here A is the retained
block, E enters cube five and C exits.

### Reducing the witness to eight finite tests

`StrongWitness.lean` constructs S as the exact retained inverse. Put
D = E + AC*. It suffices to check two positive semidefinite matrices

* AA* − (16/49)I for the norm,
* (441/625)AA* − DD* for the directed boundary.

The first inequality makes A* injective on the finite retained space.
The defect then vanishes. Testing the second inequality on (A*)⁻¹p
controls the sum of the two crossings, including their relative sign.

`StrongWitness/Sector.lean` removes the identity block inside cube two
and reduces each form to four reflection sectors of orders 447, 450,
454 and 459. `StrongWitness/Local.lean` proves the entry formula and
exact zero beyond two lattice steps. Each exterior neighbor has only
one inward edge. `StrongWitness/Certificate.lean` lifts integer Gram
certificates on these keys to the inverse cap 1000000/245199 for |a| ≤ 20.

`StrongReplay.lean` uses `check_direct_gram` from the existing Fourier
Schur capture. `FiveLayout.lean` proves a bijection between the stored order
and every valid signed key in each representative. Both axes use that order.
The local formula proves symmetry. The caller must match both arrays
in row-major order and prove the matrix rounds that formula on this order.
Store the full symmetric matrix at scale 2⁴⁸ and the factor with zeros
above the diagonal at scale 2⁴⁰. For each row, `Certified.floor_of_distance`
retains 2⁻⁴⁹ per column beyond two steps as a diagonal reserve.

**The eight `Certified` premises remain open in Lean.** The independent
Python replay checks all eight with rational entries and integer residuals.
It constructs full signed columns and charges each off-diagonal error to
both rows. Its output is outside the Lean proof.

`FiveData/relaxation.py` samples each signed image on nonnegative sites.
A shared output counts once with its orbit mass. For input u and output v
check m(v) A[v,u] = m(u) A*[u,v]. The transpose alone misses a factor of
two at a coordinate plane. The regression compares every entry of the
paired forms with the full signed construction.

The Rust checker scans the actual factor for both subdiagonal and
superdiagonal offsets, then intersects the two row intervals per dot.
`FourierSchurCapture/Overlap.lean` proves every nonzero product survives.
Each matrix word still incurs its residual and rounding charge. A zero
target can conceal nonzero fill. `check_direct_gram_rows` exposes this
integer result separately from the real entry enclosures.
`Replayed.of_triangle` allows a lower-triangle rational reconstruction
when the stored matrix mirrors it. Either nearest word at a tie fits.

### Consequences of the three estimates

`StrongTest.lean` proves the minimum modulus is at least 1/10 throughout
[0,20] under this record. `StrongInverse.lean` continues the inverse
from identity using that uniform lower bound. `check_strong_probe` can
improve the estimate at a single amplitude. Supply the exact amplitude
in thousandths and a positive target rounded up in ten-thousandths.
At 20000 the last passing target is 1803. `inverse_twenty` thus gives
an inverse norm at most 10000/1803. Rejection only rules out this test.

`WeightedTest.lean` improves the conversion under the same record. Charge
7/4 only on the retained component, and one outside. Completing squares
with r = 5/27 gives 0.245199 at twenty. At component norms 25 and 33 the
comparison fails for 0.245200 for every r. This limits the comparison
alone. `Amplitude.lean` tests the defect on S* p to control the pairing
at zero. Interpolate the tested form from fourteen to twenty, use the
energy estimate below fourteen and reflect by checkerboard symmetry.
Reverse triangle beyond twenty extends invertibility to |a| < 20000000/754801.

For νI + (a/6)K + E the captured `check_strong_budget` accepts exactly
positive grid targets satisfying both inequalities with the supplied
viscosity floor ν, amplitude cap A and remainder cap η.

```text
target + η ≤ 0.245199 ν
target + η + (0.754801/20) A ≤ ν
```

`StrongBudget.lean` converts acceptance to an inverse bound of one over
the physical target. `robust_inverse_iff` proves that a uniform inverse
cap 1/γ for the whole norm ball of radius η requires and suffices for
the base operator to be invertible with minimum modulus at least γ + η.
A rank-one map opposes any chosen input. Improving the charge requires
additional structure on the remainder.

### One step of the preconditioned relaxation

`DynamicMargin.lean` uses the same record for x′ = −H₂₀x. Put
T = supₓ −2⟨H₂₀x,x⟩/‖H₂₀x‖² over nonzero inputs. For θ ≥ 0 and τ > 0
the implicit pencil is invertible. The step norm exceeds, equals or
falls below one as (2θ − 1)τ lies below, at or above T. We have
0.0001 < T ≤ 1.280385. Midpoint always amplifies some input. Backward
Euler amplifies at small steps and contracts at large ones. This
concerns a single step in preconditioned time. Physical time uses a
different mass matrix.

### Decay despite transient growth

For a proposed rate 0 < ρ < 43/75 let R invert I + t(H₂₀ − ρI) on the
retained cube and kill exterior inputs. Put S = 2R − I. For a retained p,
`MidpointHistory.lean` turns the sum of squared stages SʲRp, 0 ≤ j < n,
into a quadratic metric G with the identity

```
4t ⟨Gp, (H₂₀ − ρI)p⟩ = ‖p‖² − ‖Sⁿp‖².
```

Extend wG by identity outside. Pool this metric with its checkerboard
reflection. Only the difference ‖Sⁿp‖² − ‖SⁿJp‖² enters the terminal
test, where J is the checkerboard sign. The two directed boundary terms
combine before squaring. At five the exterior pays 43/75 − ρ.

`Lattice.Relaxation.five_decay` in `RelaxationFive.lean`
gives a norm bound √(b/m) exp(−ρT) for |a| ≤ 20. It remains conditional
on the solve, the retained scale bounds mI ≤ wG ≤ bI with 0 < m ≤ 1 ≤ b,
and the terminal inequality including the crossing. No concrete rate for
the lattice follows yet. `RelaxationControl.lean` exhibits both a shear
with terminal gain 30/19 and certified metric rate 1/20, and a three-mode
counterexample to averaging arbitrary endpoint metrics.

A rounded proposal need not equal the midpoint history.
`five_even_decay` accepts any self-adjoint M that commutes with the
checkerboard and equals identity outside. Write H = H₂₀ and Q for the
exterior projection. In addition to the two retained scale tests, check

```
‖Q(H*Mp + Hp)‖² ≤ 4(43/75 − ρ) ⟨Mp, Hp − ρp⟩
```

for every retained p. In this form the three quadratic tests can use
integer Gram witnesses. The candidate generator and its linear solver
are absent from the premises.

### A finite metric on the first active shell

`RelaxationObstruction.lean` restricts the integer Rayleigh witness to
shell three. The squared norm is 2548582261566 and the pairing with H₂₀
is −7752386874. Any metric acting by a positive scalar on this shell
fails even at rate zero. No choice of scalar weights farther out helps.

Instead take Kᵣ = Pᵣ K Pᵣ with the deleted cube still excluded. Use
M = I + c(Kᵣ* Kᵣ − Kᵣ Kᵣ*). Both products commute with the checkerboard.
`RelaxationCommutator.lean` proves the crossing is supported on shell six.
For r ≤ 4 the correction cannot reach that shell in one step. At r = 5
keep M on the adjoint input. Both directions count in either case.

`FiveInvariant.lean` factors out the shared reflection and rotation proof.
`Lattice.Relaxation.five_sector_decay` in `RelaxationSector.lean`
uses four representatives and three tests per representative. For each
test, expand on the same unnormalized signed columns. The Schur test takes
the symmetric part of the shifted pairing and subtracts the crossing Gram
divided by 4(43/75 − ρ). No steady inverse is a premise.

| r | c | ρ | m | b |
| --- | --- | --- | --- | --- |
| 3 | 1/6 | 1/20 | 927/1000 | 223/200 |
| 3 | 1/8 | 1/20 | 189/200 | 1087/1000 |
| 3 | 3/8 | 1/10 | 837/1000 | 1259/1000 |
| 5 | 3/8 | 1/8 | 849/1000 | 1263/1000 |

All 48 metric forms and eight inverse forms pass the external exact
rational reconstruction and Rust residual test. `primary_decay` in
`RelaxationReplay.lean` targets √(1115/927) exp(−T/20) for |a| ≤ 20.
**The concrete positive results remain conditional in Lean.** For each
form, prove the rational reconstruction equals the signed entry, check
the rounding against the matrix words, bind both arrays, and discharge
the captured execution or supply a direct integer proof. The numerical
replay and the existing four `FiveCheck` proofs cannot supply these facts
for the new forms.

### Beyond commutator formulas

`SectorCandidate` separates the structure of a finite correction from its
positivity. Fix one self-adjoint operator M. It must act as identity on cube
two and outside cube five, commute with the checkerboard and preserve
`Five.carried` under cyclic rotations and reflections, including the phase
and basis action. For this same M, `SectorCandidate.of_replay` requires
twelve Gram pairs, one matrix and one factor per form and representative.
The commutator family uses this interface too.

### Reconstructing the two-color metric

`TwoColor.block` constructs the lattice metric. The untrusted proposal
in `FiveData/TwoColor.lean` stores the symmetric correction N(M−I) at
scale 2³², with N the diagonal orbit masses. The eight-bit slot table
interleaves the two colors. Each row stores a lower triangle of signed
32-bit words for its color. To regenerate the file from the four sparse
text proposals, run this command from the checkout root.

```sh
python3 -B -m proofs.Navier.CyclicTail.FiveData.two_color "$proposal_dir" > /tmp/TwoColor.lean
cmp /tmp/TwoColor.lean proofs/Navier/CyclicTail/FiveData/TwoColor.lean
```

The decoder projects onto cyclic symmetry, averages the three images in
000 and 111 and transports the mixed sectors. A mask enforces equal colors
and support through shell four even for a bad proposal. `OrbitBlock.column_apply`
recovers the action by dividing each output row by its own orbit mass.
`TwoColor.candidate` proves all structural conditions. The construction
alone implies no lower bound on the energy.

`TwoColor.entry_eq` identifies all three signed forms with rational entries
for this metric. The forward product visits at most 19 valid coordinates.
Both crossing terms see identity on shell five. The target remains
√(1028201/971799) exp(−T/20). The twelve positivity checks remain separate
from the identification of the entries.

### Two routes for the remaining checks

`TwoColorCapture.lean` reduces the captured route to row-major slices,
mirroring, the half-unit tests on the computed rationals, and a successful
captured run for each pair. `TwoColorReplay.lean` instead checks each exact
rational x against an integer factor product directly. With factors at
scale 2⁴⁰, the latter test requires

```text
|2⁸⁰ x − dot(i,j) − [i=j] 2⁵⁶| ≤ 2⁴⁶.
```

There are at most 459 entries per row. The remaining diagonal reserve
gives a floor of 2⁻²⁵ in indexed coordinates. Each factor row stores signed
entries biased by 2⁴² in 43-bit lanes, starting with column zero. The
Schur factors exceed the previous 42-bit range. `OrbitFactor.dot_eq`
justifies a single 96-bit-lane convolution per dot product.

`TwoColor.checked_of_batches` checks up to 32 columns at a time with a
single factor for every row of the form. `TwoColorControl.lean` checks
the leading eight rows of all twelve forms in the kernel. These regressions
do not discharge `TwoColor.Checks`. Neither running the computations outside
the kernel nor checking a prefix implies unconditional decay.

### Response to oscillatory forcing

`MetricReplay.common` returns a `CommonMetric` directly. The same scale and
dissipation inequalities work for the two real quadratures of Hₐ + s + iω.
The skew terms cancel. For every real a, write

```text
d = 1 − (1 − ρ) |a| / 20 + s
κ = 2 √(mb) / (m + b).
```

When d > 0, `CommonMetric.frequency_inverse` bounds the inverse by 1/(dκ).
`frequency_error` bounds solution error by the same multiple of the residual.
A perturbation costs its operator norm from dκ, even when it mixes phases.
`Analysis/MetricInverse.lean` uses the angle between x and Mx, then continues
invertibility from dI. The two-dimensional `MetricControl.angle_attained`
shows that κ cannot generally be increased. For the radius-five rate 1/8,
`eighth_frequency` would cover |a| < 160/7 at every real ω given its replay.

Two bounds already hold without those twelve tests. `FrequencyFloor.lean`
gives a minimum modulus of 1 − 103849 |a| / 2000000 + s when positive.
For s = 0, the alternative √(1 + ω²) − 4 |a| / 3 covers the high frequencies.
`FrequencySweep.lean` reduces an all-frequency inverse cap 1/γ to minimum
moduli on finitely many nonnegative frequency cells and a far endpoint.
For each cell [l,r], both endpoints need squared floor γ² + (r−l)²/4.
Quadratic interpolation pays exactly this worst-case loss. A damped rotation
attains it at the central resonance. No concrete cell sweep is assumed.

### Amplification and switching

At amplitude 20, `TransientGrowth.lean` proves that the full operator norm
exceeds one throughout 0 < t ≤ 0.11 and exceeds 1.00168 at t = 1/15.
The proof centers the Rayleigh witness in time. An integer scan through
radius seven bounds the speed of the trajectory. At rate 1/20 every
exponential envelope needs a prefactor above 1.0059. The conversion
√(b/m) in a quadratic metric proof must exceed 1.026. These are different
lower bounds. `MetricChord.lean` allows separate chord lengths on the two
checkerboard colors when both signs share a metric.

For several inputs, `CommonMetric.dual` uses a rational difference of two
Gram matrices for the sum of the symmetrized input and image products.
Each image must include all exits. The ratio of the negative and positive
factor masses bounds b/m from below. Combining tests before applying the
metric bounds can be strictly stronger. In `MetricDualExample.lean` take
S(a,b,c) = (0,3a,3b) and the graph (I + S)u ↦ (I − S)u. Every single chord
ratio is at most 17/2, yet two tests force √(b/m) ≥ 9 and a metric attains it.

`MetricDualSkew.lean` pairs two inputs with their checkerboard reflections.
Within each color, replace the image columns by y₁ + h x₂ and y₂ − h x₁
when factoring. The skew terms cancel from the symmetric product. The
dissipation tests still use the original images. A comparison with every
individual chord on a chosen span needs a separate uniform ceiling.
It cannot exclude stronger directions outside that span.

### True transient peak at rate 1/20

For the bounded relaxation let G(t) = exp(t/20) exp(−t H₂₀).
`PeakFamily.lean` reduces the norm at amplitude a to that at time
t |a| / 20 with an exact scalar discount. At positive time only the
endpoints can maximize. This is a statement about the original norm.

`SignedObservation.lean` bounds the difference of two observation energies
by completing two squares. For a positive reserve A and any trial X, check

    ‖Z₊ v − Z₋ X v‖² + A ‖X v‖² ≤ A ‖v‖².

Omitting the penalty fails even for scalars. Supply the trial form on a
spanning family via `DirectGram` or bound the residual of a shifted factor.
`signed_node_bound` then needs the energy inequality and the scalar budget,
including all observation errors.

For the 1,232-row trial, use `check_direct_gram_panel` with one shared
factor and panels of 512, 512 and 208 full rows. Each panel starts at its
global row offset, and each row still spans all 1,232 columns. Independent
principal blocks miss cross terms. `FourierSchurCapture.PanelCover.gram`
combines any covering set of successful panels under entrywise rounding.

The alternative `PanelCover.nonneg` allows a total error per row. Given
a real symmetric trial A, deduct δ = 2⁻²⁵ from its diagonal before the
ordinary 2⁻²⁴ Gram reserve. For symmetric words M, show that the absolute
row sums of A − M/2⁴⁸ − δI are at most δ. Pass the resulting positivity
to `signed_observation_of_matrix`. In the replay, round each raw
entry to the nearest word and average opposite words rounding down.
This adds at most 2⁻⁴⁸ per entry to the larger of the assembly error's
1-norm and infinity norm. Subtract 2²³ diagonal words for δ. The row
budget and the common factor must refer to this same trial.

`ObservationCompression.lean` offers a smaller trial. Choose a time
basis B and reconstruct the positive stack by Y B*. For reserve a > 0,
test every retained coordinate u against

    ‖Z₊ B u − Z₋ X u‖² + a ‖X u‖² ≤ a ‖B u‖².

The ambient reserve is a plus the squared Frobenius residual of Y B*.
Neither orthogonality nor full column rank is assumed. Replacing B*B
by I is unsound even with exact reconstruction, as the scalar example
`compression_metric_necessary` shows. Keep the full trial penalty when
compressing the negative coordinates too.

### Rounded time compression

For 33 polynomial coefficients, `compression_factor` and
`compression_trace` reuse a 33 × 33 spatial trace across times.
`compression_trace_enclosure` charges errors in both the time residuals
and the trace, keeping the signed center and both cross directions.
One can also enclose the reconstructed columns directly. Either route
must use the actual retained metrics. A positive coordinate margin
forces injective positive synthesis. A weak comparison permits kernels.

With rounded trial D and negative synthesis W use X = W D.
`TrialOptimality.lean` gives the correction to the approximate Schur
expression. For normal residual R and a lower bound c > 0 on the
negative normal operator, no other trial on these ranges can improve
the form at u by more than ‖R u‖²/c. A lift through W* gives another
bound even with dependent columns. The scalar family
`trialScout_false_positive` fools a scout with arbitrarily small residual.
The Rust regression checks dyadic members through the integer Gram test.

For four positive and three negative time modes, factor the 308 × 308
actual trial with 120 damping coordinates. `CompressionReplay.lean`
connects `check_direct_gram` through `PanelCover.of_full` to
`compressed_node_of_replay`. Bound both absolute row and column errors
of the assembly by η. Round each entry to units of 2⁻⁴⁸, then average
opposite words rounding down. By `mirrored_trial_error`, deducting δ + ρ
from the diagonal leaves margin ρ if η + 308/2⁴⁸ ≤ δ and the captured
check succeeds. Its own 2⁻²⁴ shift is separate. The coordinate margin
cannot pay for positive reconstruction or propagation.

`pilot_budgets` checks the scalar inequalities at 111/400 and
47/200 using a local reconstruction cap at the latter. At every time
supply the energy inequality, actual column and assembly enclosures,
spanning coordinates and accepted words for the same trial. The
external replay uses δ = 2⁻¹⁸ and ρ = 2⁻¹⁶. The Lean results
do not certify its binary64 computations or supply the node data.

### From nodes to the peak

`PeakCurvature.lean` interpolates squared norms for fixed inputs before
taking a supremum. `PeakHorizon.lean` combines 76 signed nodes, six late
nodes and the contraction at 7/10. `PeakNodes.upper` gives the report's
√(309798732/299896151) ceiling. `PeakNodes.metric_gap` separates this
ceiling from the price of a common metric. `PeakDefect.lean` transfers
degree-24 coefficient bounds to a lower test at 11/40. Include the last
drift term and the full outgoing shell.

`Capture/Peak.lean` checks a strict cell ceiling via `check_peak_cell`.
For width at most 1/n the required squared endpoint cap is strictly
below (1 − 103849/(7500 n²)) times the squared ceiling. Use the same
positive unit for both words. At n = 800, the refinement uses 10⁻¹⁸.
`Transient.cyclic_tail_round` gives 1.0159728 < peak < 1.016070992 and places every
maximizing time in (47/200, 13/40). It requires `PeakNodes`, a
`ForwardWitness` and the 71 additional interior bounds. These numerical
premises are external. Lean verifies the implications and the scalar
comparison, independently of the binary64 replay.

To reproduce the refinement, work in a disposable copy
bundle with NumPy and SciPy. Verify the base, signed and lower certificates
first. Reuse both outer endpoints and change only the central cap and
the shifted residual test for the trial matrix. Keep assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 VECLIB_MAXIMUM_THREADS=4
python3 experiment/verify_all.py
cd experiment
sed -e 's/nodecap=F(5081,5000)/nodecap=F(101606,100000)/' \
    -e 's/residual_psd(n0,1e-5/residual_psd(n0,1e-7/' \
    verify_signed_certificate.py > refine.py
python3 refine.py --only-times $(seq 189 259 | sed 's|$|/800|') --output central.json
```

Require all 71 consecutive times with cap 50803/50000 and residual
bounds below the new shift 10⁻⁷. The selected-node run alone supplies
no coverage outside the open window.

### Maximizers and rate sensitivity

`PeakExtremizer.lean` proves ‖K exterior(N)‖ ≤ 36/(N+1) for the drift K.
The input cut retains all outgoing edges. K is compact, so subtracting
the scalar background exp(−19t/20) from the gain operator leaves a
compact operator. For every fixed time and amplitude, a unit input
supported outside cube two attains the norm. The maximizing subspace is
finite-dimensional exactly above the background. At equality there are
infinitely many orthonormal longitudinal maximizers on surviving sites.

`PeakCompactness.lean` needs only ‖G(7/10)‖ < 1. The peak is attained
at a positive time below 7/10 by a transverse unit input. The input and
output have Rayleigh quotient 1/20 for H₂₀. For any maximizing sequence
of times, admissible amplitudes and unit inputs, a subsequence converges
jointly to a maximizer, strongly in the lattice norm. The argument first
excludes late times uniformly and then freezes the limiting operator.
These conclusions require neither the signed grid nor a singular gap.

Under the same strict terminal contraction, `PeakNorm.lean` identifies
the least common contracting norm above the lattice norm. Its conversion
cost is the peak. For each input some endpoint amplitude and time in
[0, 7/10] attain it. Rational times suffice for a countable supremum.
`PeakRigidity.lean` shows why a countable maximum fails. Every optimal
gauge has a plateau along an extremizing orbit followed by a strict drop.
Each analytic lower piece meets that plateau only finitely often.

`PeakApproximation.lean` proves `finite_quadratic_iff`. For each allowed
cost strictly above the peak there is a common gauge whose square is a
finite maximum of quadratic forms. The gauge can change with the cost.
The optimal orbit gauge itself has no such representation, even with a
countable maximum. The construction takes the first n powers
(starting at zero) of both endpoint Euler steps with mesh 0.7/n. Opposite
steps cancel the linear drift and the terminal powers contract. Convexity
and the Euler limit give exact continuous-time contraction. For n ≥ 700,
let P be the peak. If 206 P (P + ε) / n ≤ ε ≤ 1 − ‖G(7/10)‖ and ε ≥ 0,
the envelope exceeds the least gauge by at most ε times the input norm.
With `PeakNodes` alone, n = 400000 suffices for cost 1.017 while a single
common metric costs over 1.026. This is a sufficient size bound. The
operators still act on the full lattice.

`PeakComplexity.lean` fixes the number of pieces. Under the same strict
terminal contraction the feasible costs are either empty or a closed
ray with minimum strictly above the peak. Midpoint convexity allows
indefinite pieces to be discarded. Symmetrization bounds the remaining
operators, and pointwise compactness preserves the gauge inequalities.
Thus every sequence of finite quadratic maxima approaching the peak
needs a diverging number of pieces (`pieces_tendsto_atTop`). The proof
gives no numerical lower bound on that growth.

In `PeakRate.lean`, changing rate from 1/20 to r adds (r − 1/20)t to
each log gain. Use `logRatePeak` with a bound or an attained maximum,
since the real supremum is total in Lean. With a strict contraction at
positive time the earliest and latest maximizing times equal the left
and right derivatives. Differentiability is equivalent to a unique
maximizing time. At most countably many rates admit ties. This leaves
uniqueness at 1/20 open.

Time zero maximizes exactly when H₂₀ has quadratic floor r. The existing
floor and Rayleigh witness bracket the transition between −0.03849 and
−104239963674/2708697674166. The single bound ‖G(7/10)‖ ≤ 0.993
implies strict convexity of the log peak from the latter endpoint to
0.06, both endpoints excluded. The stronger `PeakNodes` and lower test
place both one-sided derivatives in (47/200, 13/40) near rate 1/20.

`PeakSensitivity.lean` makes this quantitative. Adding
(103849/3750)(t − a)² to the log score gives a convex function of time.
For rates r < q and any winners t > 0 at r and u at q, this forces
u − t ≥ (1875/103849)(q − r). Assuming ‖G(7/10)‖ ≤ 0.993, the
same constant is a strong convexity modulus for the log peak on the
rate interval (−104239963674/2708697674166, 0.06). Crossings are allowed. Two rates on the zero-time plateau rule out any positive
modulus on an interval containing both.

### Winning times and sector curvature

`PeakTimes.lean` proves finiteness at rate 1/20 assuming only strict
terminal contraction. At other rates one negative terminal score suffices.
Above the scalar background, equality forces a fixed vector of a compact
analytic family. `Analysis/AnalyticSingular.lean` reduces this test to
one finite determinant on a compact interval. The flat case at gain one
uses submultiplicativity to exclude any positive winner.

Finiteness leaves room for any number of ties. In
`Analysis/PeakCounterexamples.lean`, exponentially stable Jordan shears
realize any nonempty finite set of positive peak times. Distinct block
times give simple winners and strictly negative local log curvature.
Repeating a block gives one time with multiple winning directions.
An exact singular vector can lie in a losing sector.

`Analysis/TrialSeparation.lean` transfers an upper bound on a trial
complement to the true complement. `Analysis/ReducedCurvature.lean`
differentiates a normalized eigenbranch and bounds the contribution of
its motion by a trial energy plus the squared residual divided by the gap.
`Analysis/PeakCell.lean` turns a uniform curvature ceiling and a center
slope bound into a unique interior time. A second curvature bound gives
the derivative of this local time under rate changes.

`PeakSymmetry.lean` lifts the compensated Fourier action from columns
to isometries on the entire lattice. Its average P over eight sign
choices and three rotations projects orthogonally onto the cyclically
fixed part of reflection sector 000. Both P and Q = I − P commute with
the weighted flow G and preserve cube cuts. Thus `Symmetry.norm_flow`
gives ‖G‖ = max(‖GP‖, ‖GQ‖), including ties and without a gap.
The single complement covers every other sector and their mixtures.

`SectorPeak.lean` separates what remains for global uniqueness. Supply
the coarse grid, inclusion and height of the candidate, positive squared
gain throughout [0.27608, 0.27610], and the local certificate on that
closed cell. In (47/200, 13/40), every full gain
at least as high as the center must be covered by the candidate. Every
candidate time outside the cell in that window must lose to some time
inside. Both exclusions are hypotheses of that theorem.

`PeakRivals.lean` reduces the rival exclusion to 19 operator bounds
‖G(i/200)Q‖ ≤ 1.0142 for i = 47 through 65. Interpolating each input
Qx gives squared gain below 1.029 on the entire closed window. Above
`peakLower` the full norm therefore equals the candidate norm. For
`compressed_node_of_replay`, use `rival_energy` on both signed stacks
and `rival_columns` on the reconstruction. The node bounds themselves
remain numerical obligations.

`PeakExclusion.lean` allows a different test on each side. Exclude
early winners at rate 0.0499986 and late winners at 0.0500014, only
at times above the cutoff. One norming input with the wrong Rayleigh
quotient at either end suffices, even at a tie. Strict ordering traps
all intermediate winners. With the grid, cell comparison, curvature
certificate and lower curvature bound, `PeakNodes.global_continuation`
then gives a unique global winner throughout the open rate interval.
It equals the derivative of the log peak and has derivative in [1, 100/49].

`Analysis/PeakHeight.lean` gives a second route. Suppose a self-adjoint M
has form at most c on the unit sphere perpendicular to a fixed vector.
For L > c, one trial v satisfying

```text
(L − c)(⟨v,Mv⟩ − L‖v‖²) + ‖Mv − Lv‖² < 0
```

puts the entire form strictly below L on the unit sphere. If the space
is complete and some direction exceeds c, a shifted solve produces such
a trial whenever a uniform strict upper bound holds. The coefficient
of the squared residual is sharp even for a rank-one projection.

`PeakLedger.lean` applies this test to `M = (GP)*GP` with c = 0.966.
Compare early times to 0.276084 at the lower endpoint rate and late
times to 0.27609 at the upper rate. A linear lower bound on the tilt
gives affine thresholds with rational coefficients.
`PeakNodes.continuation_of_heights`
requires the original grid, rival nodes, two interior heights and
whole-interval tests, and both local curvature hypotheses. No local
eigenbranch outside the cell is needed. The numerical data are premises.

`PeakPadding.lean` restores the omitted inner cube. It contributes
squared gain exp(−1.9t), already covered by the signed base and, on the
comparison window, by the candidate complement cap. Pad both observation
stacks before projecting. `PeakHeightDefect.lean` uses one forward and
one inverse-adjoint approximation on a trial v fixed by the symmetries.
For anchor a, `G*(Gv − a G(−t)*v) = G*Gv − av`. This lets a polynomial
defect at a fixed anchor pay for a moving threshold. `HeightTest.of_defect`
records the scalar inequality, including both propagation errors.

`Capture/Curvature.lean` proves the exact status of `check_peak_curvature`.
In a common positive unit let D be the gap floor, F a lower bound on the
negative fixed second variation, E the trial energy cap, R the residual
norm cap and C an upper bound on 2cλ. Success means

```text
D > 0   and   2R² < D(F − C − 2E).
```

The strict test avoids doubling a full-width square. A zero gap returns
`InvalidScale`. Equality or insufficient margin returns `BracketFailed`.
For unit 0.00001 the words (6200, 174000, 36100, 34, 101200) pass.
`sector_peak_cell` uses that execution to get the local certificate.
It needs the eigenbranch, trial complement cap, outward bounds, and
center slope. The checked arithmetic cannot validate the supplied data.
`frozen_direction_reversal` shows why the motion term matters even with
an exact trial solve.

### A single measured orbit

`Capture/MeasuredPeak.lean` proves `PeakNodes.continuation_of_measurements`.
It retains the grid, rival nodes, outer heights and rate interval from
`continuation_of_heights`. In place of a local certificate and a curvature
floor, supply `MeasuredOrbit.Measurements candidateGram u z`. Use the same
unit input u and correction z throughout. The action bounds include all
outgoing modes. The operator is the full projected Gramian from
`PeakOrbit.lean`, with squared candidate gain as its least upper form bound.

For a symmetric operator T with a hyperplane cap c, a unit trial with
a = ⟨u,Tu⟩ > c transfers that cap to the complement of u at cost
‖Tu − au‖²/(a − c). `Analysis/MeasuredOrbit.lean` uses this at 0.27609.
The stress ceilings allow a center residual of 10⁻⁷. The norm drift across
either half cell is at most 0.00004213, so the relaxed cap 0.9661 holds
on a neighborhood of the cell. No uniform outer-window count is needed
for this local step.

`Analysis/TrialAttainment.lean` adds a rank-one term to the shift at the
least upper form bound. Coercivity gives a solve. Any slack in the resulting
form estimate would lower that bound, so the solve yields an eigenvector.
`TrialBranch.lean` and `TrialSelection.lean` orient the line by positive
trial overlap and prove differentiability in operator norm perturbations.
`TrialCounterexamples.lean` shows why two endpoint caps across the entire
comparison window cannot substitute for the local estimate. An analytic
Gram family meets the derivative ceilings and crosses at 0.265. A separate
indefinite example rules out a uniform overlap floor from an upper bound alone.

`Analysis/OrbitTransfer.lean` applies the mean value theorem to the measured
actions. It bounds the sine by 0.000055 and the oriented distance by
0.0000551. The slope at the center uses the smaller center error. The
resulting gap, fixed variation, trial energy, residual and target charge fit
the existing five checker words above. Nonnegative motion supplies the
opposite curvature estimate.

`PeakNodes.continuation_of_center` keeps the same grid, rivals, outer
heights and open rate interval. Its local inputs are two vectors fixed by
the candidate projector and zero on the deleted cube, the point bounds
`CenterActions flowGram u z` and a single `CenterCount`. The count bounds
squared gain by 0.966 at 0.27609 on a hyperplane in that sector. Its
normal may differ from u and z. Use the unprojected Gramian for the
point actions, including all outgoing errors.

`PeakCenter.lean` transfers the actions by differentiating equality on
the fixed input. `PeakDerivatives.lean` uses the symmetric part of the
generator for the first derivative and the product rule for the next
two. This proves the uniform bounds 4.213, 233 and 12900 on the lattice.

### From raw orbits to center measurements

`PeakPropagation.measurements_of_seed` in `PeakPoint.lean` supplies the
input to `PeakNodes.continuation_of_measurements`. Choose a finite
`PeakSeed.Frame` with representatives outside cube two. It checks parity
at zero coordinates and forbids repeated orbits after rotating the
component to zero and taking absolute values. A column is the projected
impulse times its orbit mass, three times the reflection multiplicity.
`Frame.synth_inner` gives the weighted dot product. Only the trial needs
positive mass and is normalized. Synthesis fixes both vectors under
the candidate projection.

For G′ = −BG, supply polynomial pairs for u, Bu, B²u and z. Each pair
first approximates G and then G* at the center. `PeakPropagation.lean`
charges the initial mismatch and the integrated coefficient residuals
in the full lattice norm, including the last term and all exits. The
factor 1.026 covers propagation on each pass and amplifies the first
pass error on the second. This uses the same transport lemma as the
normalized lower witness in `PeakDefect.lean`.

The product rule gives M′ = −(B* M + M B) for M = G* G. Applying it
twice reconstructs both derivative actions from the same four pairs.
`Point.Checks` requires four error budgets and nine static inequalities
on these vectors. The Rayleigh check reserves 9 × 10⁻¹⁴ on each side
for propagation. The separate center count, coarse grid, rival nodes
and outer heights are still required. The concrete reduction below
supplies the input vectors and several static bounds. The full numerical
propagation remains external.

### Finite rows and the two outgoing shells

`PeakSeedStencil.lean` computes the rational row from two representatives.
The component labels determine the rotation. The wave signs determine
the reflection. Coincident neighbors add, and the final denominator
belongs to the input wave. For a raw drift matrix A the adjoint entry
at (i,j) is γⱼ Aⱼᵢ / γᵢ. The kernel checks an edge with ordinary
transpose 3/16 and adjoint 3/8.

`PeakSeed.Replay.measurements` reduces all local inputs except the count
to finite data. Supply a frame covering cube R+2, a nonzero raw trial
supported through R, a correction, eight padded polynomial series and
the thirteen inequalities of `Replay.Checks` on the normalized trial and
unscaled correction. Each series carries a zero sentinel and support
through R. The first extra shell covers every polynomial defect. The
second covers the double generator and double adjoint actions.
`Replay.checks_iff` proves exact equivalence to the lattice checks.

For the seed, R = 13 and the frame extends to 15. The radius-11
input fits its first two generator images inside cube 13.

[PeakSeedOctant](PeakSeedOctant.lean) rotates the component to zero
and uses a nonpositive representative. The parity tests leave 1,502
coordinates at radius 11 and 3,704 at radius 15. For each output,
[PeakSeedSparse](PeakSeedSparse.lean) visits 18 sites in either
direction. Reversing the physical edges before collecting the signed
contributions implements the weighted adjoint. A set of distinct
neighbors describes support only. Two equal contributions of 3/16
can land at one index.

[PeakSeedGauge](PeakSeedGauge.lean) proves that the orbit set determines
the synthesized subspace. A change of representatives acts by a signed
permutation on both inputs and every coefficient. It preserves replay
checks and products around closed walks. Ignoring a reflection can
preserve both masses while changing the normalized inner product to −1/3.

[PeakSeedLeak](PeakSeedLeak.lean) gives an input at every radius R > 2
whose forward and adjoint powers of order n reach exactly R + n.
For R = 13 the two squared actions at the outer probe are 10/3349 and
50/22261. For the actual trial and correction, [PeakSeedEscape](PeakSeedEscape.lean)
shows that both exponential flows have infinite support outside a common
countable set of times. This leaves individual times, including the
center, undecided.

### Concrete measurements and independent height checks

[PeakSeedData](PeakSeedData.lean) packs both dyadics into a slot and
decodes them in units of 2⁻¹²². The stored integers define the proposal.
Matching them to the historical archive is a separate reproducibility
check. [PeakSeedMoments](PeakSeedMoments.lean) verifies three weighted
integer sums. The raw mass is strictly between 1 − 10⁻¹⁵ and 1. The
normalized trial and unscaled correction have inner product strictly
between −5 × 10⁻¹⁶ and −4.9 × 10⁻¹⁶.

[PeakSeedGenerator](PeakSeedGenerator.lean) checks the radius-six part
through shell seven. Its image norm is at most 3.582. The omitted input
has norm at most 0.00011, so the global operator bound suffices for the
tail. The normalized generator norm is at most 3.59. This is the
expensive kernel reduction. A local build used about 15 GB of memory.

[Seed.Remaining](PeakSeedChecks.lean) lists the four propagation errors,
eight remaining static checks and the signed variation. The equivalence
to the generic tests is proved. [PeakNodes.response_of_seed](Capture/SeedResponse.lean)
also requires the center count, grid, rival observations and outer heights.

For a scalar height, [PeakDualDefect](PeakDualDefect.lean) pairs the
forward defect at time t with an adjoint approximation at center − t.
The integrated defect pair of degrees j and k costs the product of
the two separate weights divided by binomial(j + k + 2, j + 1).
Rounded initial values contribute separately. The upper Rayleigh
bound still includes the squared forward error. With both paths zero,
the mixed term vanishes while the exact signal is positive.

`Seed.center_lower` uses one finite scalar comparison.
`Seed.center_upper` also needs the spectral count and a strict shifted
residual test. These two implications can use different polynomial
pairs. Neither supplies a numerical path or the global exclusions.

```sh
cd proofs
lake build Navier.CyclicTail.PeakSeedEscape Navier.CyclicTail.PeakDualDefect
lake build Navier.CyclicTail.PeakSeedChecks Navier.CyclicTail.Capture.SeedResponse
lake build Navier.CyclicTail.AnalysisAudit Navier.CyclicTail.Evidence
```

### Acceleration of the winning time

Write f for half the log of the squared candidate gain and T for the
derivative of the global log envelope. On the same open rate interval
and with the same premises as `continuation_of_measurements`,
`Capture/PeakResponse.lean` proves

```text
T″(r) = f‴(T(r)) T′(r)³
|T″(r)| ≤ 829
|T(q) − T(r) − T′(r)(q − r)| ≤ (829/2) (q − r)².
```

`Analysis/PeakFrontier.lean` freezes the exact first motion as a trial.
The energy discrepancy is bounded by a squared residual that vanishes
at the base time. Its derivative is zero there. This gives the third
variation without differentiating the motion again.
`PeakFrontierMeasured.lean` bounds the second action on the moving unit
direction by 2.32. For the lattice, `PeakAcceleration.lean` pairs this
action with twice the generator applied to that direction. The resulting
directional bound is 129, even though the operator bound is 12900.

To recover the sign, `PeakSeed.Replay.signedCenter` requires the same
finite checks, padding on both inputs, and three additional scalar tests.
Write x for the normalized seed, z for the unscaled correction, B for the
decay generator, D for the approximate second action on x and C for the
approximate Gram action on z. Use the weighted inner product throughout.

```text
‖Bx‖ ≤ 3.59,   |⟨x,z⟩| ≤ 0.000001
−2⟨Bx,D⟩ + 6(⟨z,D⟩ − 2⟨Bz,C⟩) ∈ [−2.080, −2.079].
```

`PeakSigned.lean` transfers the variation to [−2.081, −2.078] at the
center. `PeakFrontierSign.lean` includes the slope term and bounds motion
across the cell. On the same global premises this gives strict concavity
of the winning time, even though the log envelope is convex. For any two
rates in the open interval, in either order, `PeakNodes.tangent_error`
and `PeakNodes.signed_acceleration` give

```text
−12.2 ≤ T″(r) ≤ −0.58
0.29 (q − r)² ≤ T(r) + T′(r)(q − r) − T(q) ≤ 6.1 (q − r)².
```

The dependence on the gap matters. In the normalized class of
`PeakFrontierSharp.lean`, a unit peak with log curvature −1/2, derivative
ceilings 4.213, 8 and 10 and the local inverse-curvature response law
has acceleration at most 754/Δ in magnitude for gap 0 < Δ ≤ 1. Here
the unit peak is stationary and the differentiable eigenbranch and
operator regularity in `acceleration_upper` are required. Polynomial
Gram examples realize 48b/Δ with b² = 1 − Δ and speed two. The interval
of strict maximality in those examples can shrink with Δ.

### Metric support and strict margins

`MetricRestriction.lean` tests one input x and its reflection. Form
y = (H₂₀ − ρI)x before cutting. For a correction through R and a scalar
exterior at the midpoint of [m,b], feasibility requires

```text
0 ≤ ⟨x,y⟩ + (b−m)/(b+m) ∑ⱼ ‖P_R xⱼ‖ ‖P_R yⱼ‖.
```

For an arbitrary scalar exterior add |⟨Q_R x,y⟩| to the sum. The two
colors share one exterior scalar. `exterior_charge_control` shows the
failure of dropping that term even with positive reflected pairings.

`Capture/Metric.lean` proves total status and both implications for
`check_metric_exclusion`. For a target conversion q ≥ 1 round
(q²−1)/(q²+1) up. On the same positive grid round −⟨x,y⟩ down and
the applicable sum up. A tie proves nothing. `OrbitBlock.shear_metric_four`
specializes this rule to every correction representable by `OrbitBlock`.
It excludes 1.02852396390 at rate 1/20 given two outward bounds on
a nonzero vector. The radius-five analysis cut does not enlarge the
radius-four correction.

`FullImageMoments.lean` extends a rational input on cube N by zero and
proves that the six incoming edges through N+1 give the entire shifted
image. A single mode at (3,1,0) already has a unit exit at (4,1,0).
`OrbitBlock.shear_metric_finite` reduces the exclusion to finite rational
comparisons on that stencil, including both color products and the
exterior pairing.

`cargo test -p navier-arith --test shear_metric` expands 462 integer
seeds on signed physical sites, reconstructs both colors through shell
fourteen and checks all eight restricted bounds for cuts 3 through 6.
Only the complete chord gives the unrestricted lower test. Removing
shell fourteen reverses a strict comparison even on these data.
This Rust computation does not discharge the Lean moment premises.

`MetricMargin.lean` lifts a physical Schur reserve μ and exterior floor d
to min(μ,d)/(1+g/d)² for half-crossing norm at most g. The finite
square completion needs only the next shell. Two unit pivots can coexist
with arbitrarily small Rayleigh quotients. `shear_metric_strict` obtains a rate
increase of 10⁻⁸ under explicit tests at a common cut N ≥ 5.
`MetricCrossing.lean` proves `shear_metric_strict_of_core` without a separate
crossing bound. Applying the core estimate at an input and its checkerboard
reflection reverses the drift term and preserves the crossing charge.
The scale bound then gives a squared crossing factor at most 0.5111391852.
The report uses different cuts across sectors. Its twenty matrix checks and their
assembly into a lattice certificate remain external.

### Switching

For an integrable amplitude a, let A be its signed integral over [0,T].
`SwitchedRelaxation.lean` constructs the absolutely continuous solution
and identifies the evolution exactly as exp(−T) exp(−AK/6). This uses
a single fixed drift K. No pointwise cap on a is needed.
The theorem `exposure_floor` in `ExposureError.lean` gives the unconditional bound

```text
‖exposureFlow T A‖ ≤ exp(−T + 103849 |A| / 2000000).
```

Supply `h.endpoints` from a common metric h to `integrable_bound` for
√(b/m) exp(−T + (1−ρ)|A|/20). Zero total exposure cancels the drift
exactly at the endpoint. `BalancedPulse.lean` proves strict intermediate
growth even for arbitrarily short balanced pairs at correspondingly
larger amplitudes. `forced_bound` weights each injected error by the
exposure remaining after injection. Total cancellation alone cannot do that.

### Time stepping in relaxation time

`RelaxationStep.lean` shifts the generator by ρ and integrates the scalar
decay exactly. The half-step is τ. The projected midpoint equation has a
unique bounded solver on each cube containing the correction. The cubes
may change at every step. The signed work of the retained residual controls
stability. Ordinary midpoint without a shift can expand the original norm
at every positive step size.

For accuracy, `RelaxationStepError.lean` charges projection loss, the full
residual including the first omitted shell, and a curvature term reaching
two extra shells. A full exact solve leaves a cubic defect. The accumulated
bound pays for the metric conversion once. `integrable_midpoint_error`
adds an explicit exposure mismatch term. That term vanishes if the grid
matches the total signed integral, even under rapid variation within steps.
Only the grid amplitudes must stay within [−20,20]. These claims concern
the bounded preconditioned equation.

### A different test at six

At six, `StrongGram.six_inverse` gives 1000/787 conditional on a different
finite inequality. For every retained input charge the squared norm of
the exterior part of H*H applied to that input, divided by 28203/200000.
The output norm includes every exit. `retained_only_fails` exhibits a
two-mode shear whose retained inputs never shrink and whose exterior
block is identity. A mixed input still violates the proposed 3/5 bound.

## Enclosing the optimal floor

`RayleighScan.lean` expands the 55 seeds from the Rust test
`cyclic_rayleigh` and checks all signed sites, one plane at a time.
The vector is transverse and odd. Multiplication by i gives conjugate
symmetry. `Rayleigh.lean` evaluates the full operator pairing, including
both Leray projections. The squared mass is 2708697674166 and the drift
form is −843881291352. Thus every admissible floor is at most

```text
(2708697674166 − 843881291352) / 2708697674166 < 0.688455.
```

For the other direction use `Direct.lean`. Split the symmetric drift B at
cube N, with projections P inside and Q outside. Bound the exterior form
above by t with `DirectRows.lean`. For q > t the form to certify on P is

```text
q I − P B P − (Q B P)* (Q B P) / (q − t).
```

The subtraction pays for both crossings. Each exterior neighbor has at
most one inward edge, so the correction is local by site. Even two sites
at (3,1,0) and (4,1,0) have zero diagonal forms but a mixed entry 21/340
in the third polarization. See `DirectBoundary.lean`.

`Direct.of_replay` needs sector columns spanning the retained core, zero
cross-sector entries and a half-unit rounding enclosure of each corrected
entry in units of 2⁻⁴⁸. Use the orbit Gram in the identity term. For each
sector supply the rounded matrix M and an untrusted factor Z in units of
2⁻⁴⁰. The captured `check_direct_gram` admits square row-major arrays
of order 1 through 512. It bounds the absolute row sums of
`2^32 M − Z Zᵀ − 2^56 I` plus `n 2^31` by `2^56`. This last cost covers
rounding. The resulting positive semidefinite forms give the floor 1−q
by completing the exterior square and applying checkerboard symmetry.

### The checked cube-five witness

Set q = 311547/1000000 and t = 16/125. The archive uses t = 0.184
for a floor of 0.68845. Shrinking t makes the boundary subtraction smaller.
`FiveExterior.lean` weights radii 6, 7 and ≥ 8 by 3, 2 and 1 respectively.
It checks spectral caps through radius 11 and pays at most 9/72 farther out.
Inward edges to the core have zero exterior weight. They still contribute to
the correction, including all three exits from a corner.

`FiveSector.lean` spans the retained modes by signed reflection columns.
At a zero coordinate the stabilizer can kill a polarization. Character
orthogonality removes cross terms, and cyclic rotation leaves four tests
of orders 447, 450, 454 and 459. `FiveIndex.lean` checks the proposed
order against every allowed key. `FiveEntry.lean` reconstructs each entry
with the larger endpoint multiplicity and rounds only after summing exits.

`FiveData/pack.py` proposes integer Cholesky factors. Only the keys and
97 diagonals per factor are stored. `FivePacked.lean` proves that one
signed convolution coefficient equals the full dot product, including
when the two bands are disjoint. `FiveGram.lean` checks the lower triangle
against the reconstructed matrix, including positions outside the band.
A residual cap of 2^46 per entry suffices for the same `DirectGram` test
because n ≤ 512. The kernel checks batches of 16 rows. Neither the generator
nor a Rust execution is a premise of `optimalFloor_interval`.
`Five.floor_of_rows` retains a lower bound of 2⁻²⁶ times the squared
coordinate norm in the checked indexing. Translating that margin to the
physical norm would also require the column normalizations.

## Independent experiments

The independent Rust test `cyclic_two_step` sums signed paths with common endpoints. It charges
entrywise rounding and checks all seven principal minors of the rounded
Gram comparison. Across 3,250 signed rows through cube 7, with both halo
layers retained, the unweighted maximum is 0.183944. Positive integer
weights through cube 5 bring it to 0.12936785 at (3,1,1). Beyond the scan,
the bound is (9/31)(9/23). Taking norms before grouping fails
even with arbitrary positive scalar weights. The shell-3 Rayleigh test
gives a lower bound above 0.14425 for that comparison.

The independent Rust test `cyclic_schur` reaches the same 0.688453
by charging edges across cube six and checking rounded Schur complements.
Its millionth-tighter negative control rejects that comparison only.
The interval theorem uses the cube-five witness and the Rayleigh vector.

## Import boundaries

Start from the narrowest theorem needed. `AnalysisAudit.lean` imports the
analytic results and rejects even indirect imports of Aeneas or the Fourier
captures. The four `FiveCheck*` sector replays lie below this boundary.

| Needed result | Import under `Navier.CyclicTail` |
| --- | --- |
| Projection and support identities | `CubeProjection` |
| Finite solutions and norm control | `FiniteSection` |
| Energy predicates, rescaling and extremal estimates | `Admissible`, `ScaledFloor`, `UniformFloor` |
| Perturbed finite and infinite solves | `HybridFloor` |
| Signed minimum modulus | `Amplitude` |
| Local Gram tests for the retained inverse | `StrongWitness.Certificate` |
| Accepted row-major arrays for those tests | `StrongReplay` |
| Acceptance with actual machine words | `Perturbation`, `FiveBudget`, `StrongBudget` |

For general real Banach spaces import `Navier.Analysis.InversePath` for
continuation on a preconnected parameter set or `Navier.Analysis.RobustInverse`
for the exact cost of the perturbation ball. These require only Mathlib.
Keep new Rust-to-mathematics implications in modules importing both sides.

The two `Evidence` targets check statement fingerprints, proof premises
and allowed axioms at the capture boundary. The cyclic inventory covers
all eleven entry points. The homogeneous polynomial selection covers six
kernels. Roles are reviewed by hand. A snapshot can detect a change of
theorem type even when the declaration name stays the same. It cannot
detect every change inside definitions referenced by the type.

## Reproduce

```sh
cargo test --locked -p navier-arith --lib hom_poly::cyclic
cargo test --locked -p navier-arith --test fourier_schur
cargo test --locked -p navier-arith --test fourier_replay -- --ignored
cargo test --locked -p navier-arith --test cyclic_two_step --test cyclic_rayleigh --test cyclic_schur
merci capture check cyclic-tail fourier-schur --verify-profiles
python3 proofs/Navier/CyclicTail/FiveData/pack.py --check
python3 -m unittest proofs.Navier.CyclicTail.FiveData.test_strong proofs.Navier.CyclicTail.FiveData.test_relaxation
python3 -m proofs.Navier.CyclicTail.FiveData.strong
python3 -m proofs.Navier.CyclicTail.FiveData.relaxation --case all
cd proofs
lake build Navier.CyclicTail.AnalysisAudit
lake build Navier.CyclicTail.FrequencySweep Navier.Analysis.MetricControl
lake build Navier.CyclicTail.BalancedPulse Navier.CyclicTail.MetricChord
lake build Navier.CyclicTail.RelaxationReplay Navier.CyclicTail.RelaxationObstruction
lake build Navier.Analysis.RelaxationControl Navier.CyclicTail.RelaxationFive
lake build Navier.CyclicTail.Evidence Navier.HomPolyCapture.Evidence
lake build Navier.CyclicTail.FiveBudget
lake build Navier.CyclicTail.Capture.Recovery Navier.CyclicTail.StrongGram
lake build Navier.CyclicTail.StrongBudget Navier.CyclicTail.DynamicMargin
lake build Navier.CyclicTail.Sensitivity Navier.CyclicTail.Response
lake build Navier.CyclicTail.Galerkin Navier.CyclicTail.Perturbation
lake build Navier.CyclicTail.DirectReplay Navier.CyclicTail.Rayleigh
lake build Navier.CyclicTail.Return Navier.CyclicTail.LongJump
lake build Navier.CyclicTail.Envelope
```

The checked factors above require only Python’s standard library to
regenerate. For the older 0.68845 experiment appendix, run `make direct_verify_int128` and
`python3 direct_replay.py direct_certificate_q31155.json` in a copy of
that appendix. At the call to `direct_verify_int128`, each temporary file
holds little-endian signed 64-bit words. Check the four-word header
`[n, 48, 40, 24]`, then pass the two consecutive blocks of n² entries
to `check_direct_gram` as M and Z respectively. The Rust integration
test above uses small synthetic matrices and needs no external data.
