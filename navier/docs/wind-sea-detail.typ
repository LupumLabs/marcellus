#set page(paper: "a4", margin: (x: 16mm, y: 13mm))
#set text(size: 10pt)
#set par(leading: 0.68em, spacing: 0.48em, justify: true)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 20pt, weight: "bold", fill: rgb("17364f"))
#show heading.where(level: 2): set text(size: 11.5pt, weight: "bold", fill: rgb("245d77"))
#set table(stroke: 0.5pt + rgb("b8c5cc"), inset: 4pt, align: left)

#heading(level: 1)[Wind-sea detail]

Assess a vertical detail change against a named physical quantity. This design
covers a finite linear water response under prescribed surface traction. It
does not derive the traction from wind speed.

== Finite response model

The model evolves surface height and velocity in a viscous slab of fixed depth.
It uses three fixed horizontal wave modes, with two real phases per mode, and
independent poloidal and transverse vertical bases. The original global
polynomial API admits orders 2 through 8 and 1 through 8, respectively, with
backward Euler and two-stage Radau IIA. The additive T9 numerical API below
uses a fixed piecewise space and Radau IIA. The caller supplies upward normal
and two Cartesian shear tractions; gravity and surface tension act internally.

== Transfer invariants

In the original global polynomial API, a committed state can change vertical
order without advancing time. Transfer
copies the common prefix in each sector, records the removed tail, and zero-pads
new slots. Height, physical parameter words, time bits, and the committed step
count survive. The source receipt must match the retained physical history;
otherwise refusal returns the unchanged source state. Immediate transfer
chains carry cumulative survivor masks, so refinement cannot resurrect dropped
coefficients until a later physical commit replaces the history.

This prefix map is not an energy-orthogonal projection. Mass and strain cross
terms mean the discarded tail is not an exact energy or work loss. The formal
consumer connects captured words to the represented fields and rates, under
the receipts' finite-data premises and explicit successor-source matching.

== Pressure requires the physical-time rate

For one of the three fixed nonzero horizontal modes, let $W(r,t)$ be its
vertical-velocity amplitude and $q$ its wave number. Let $r$ be normalized
depth, and $h$, $rho$, and $mu$ the depth, density, and dynamic viscosity.
Primes below are derivatives with respect to $r$; the dot is a derivative in
physical time. $P$ and $T_(z z)$ are that mode's pressure and normal-stress
amplitudes.

#align(center)[
  $P = (mu / h) (W''' / (q^2 h^2) - W') - rho / (q^2 h) dot(W')$
  \
  $T_(z z) = -P + (2 mu / h) W'$
]

At the same field, a change in rate changes pressure by
$Delta P = -(rho / (q^2 h)) Delta dot(W')$ and changes $T_(z z)$ by
$-Delta P$. Equal height or velocity therefore does not establish equal
pressure or normal stress. Surface shear can also change with vertical detail.

For one receipt cell, physical differentiation is
`d/dt = (1/D) d/dtheta`, where `D` is its original duration word and `theta` is
normalized cell time. Rounded absolute clock subtraction never replaces `D`.
Reconstruct the old rate from the original captured source, stage, and duration
words. Native floating rate arrays remain diagnostics, not exact rate
certificates.

At a switch, compare three different quantities: the predecessor endpoint with
its receipt rate; the copied endpoint with that old rate masked to the target
basis; and the successor start at `theta = 0` with the successor receipt's own
rate. The third is a start-side value from the successor's time polynomial and
supplied load history. Reading or comparing a prepared
successor does not commit it. Keep any changed load separate from the
representation and rate effects.

#pagebreak()

== Phasewise switch observations

`DetailTransfer::pressure_bounds` borrows the actual transfer and a matching
successor receipt. At one admitted normalized depth and one Fourier phase, it
constructs exact signed quotients for discarded pressure, discarded normal
stress, and the successor-rate correction. Their absolute values supply the
separate component radii; their signed combination gives the actual finite
pressure and stress jumps. Pressure subtracts the rate correction, while normal
stress adds it.

The calculation uses captured coefficient and parameter words, rational basis
coefficients, cumulative survivor masks, and each receipt's original duration.
It preserves cancellation before taking magnitudes. A changed-load flag keeps
forcing changes visible. Finite arithmetic capacity, work allowance, and
cancellation can refuse the query without changing either physical owner.
These phasewise quantities are in pascals. They do not include horizontal phase
evaluation or bound the discrepancy from a continuum trajectory.

== Fidelity axes

#table(
  columns: (0.8fr, 2.5fr),
  [*Axis*], [*Current meaning and limit*],
  [Vertical], [The transfer changes poloidal and transverse order independently.
    State and rate effects are finite-model quantities; orthogonal energy loss
    is not claimed.],
  [Horizontal], [The three wave modes stay fixed. Omitted-mode error and any
    horizontal tail remain outside this transfer.],
  [Temporal], [The receipt polynomial and original duration define its rates.
    Time-step and event-side sensitivity require separate comparison.],
)

Do not combine these contributions without a bound for the same output, time
window, and inputs. Wind-to-traction calibration, breaking, nonlinear moving
geometry, and continuum accuracy beyond the tube and the T9 state envelope
described below remain later contracts.

== Evidence boundary

Exact decoded-word identities partition the fields and physical-time rates,
then separate discarded pressure/stress from the successor-rate correction.
The native producer supplies the component quantities consumed by the finite
switch majorant. The selected source model proves that a successful
`kernel.evaluate` on the captured transfer and successor packet produces those
exact component quotients, signed jumps, and conservative jump radii. Parameter
admission and matching-successor premises remain explicit. Native word capture,
the public borrowing/budget wrapper, floating readout accuracy, and whole-runtime
qualification remain separate boundaries.

#pagebreak()

== Endpoint surface-normal balance

For one mode and real phase, write $R=rho g+gamma q^2>0$. The weak surface
normal stress obeys $T_(z z)(1)=N-R eta$. This boundary meaning does not require
separate classical pressure and slope traces at a rough endpoint. For the
current classical reference, define

#align(center)[
  $G_n=N-R tilde(eta)-tilde(T)_(z z), quad C_n=N-R tilde(eta)$
  \
  $T_(z z)-tilde(T)_(z z)=G_n-R(eta-tilde(eta))$.
]

The diagnostic normal traction residual is $-G_n$. The distinct balance center
$C_n$ is not the diagnostic bulk-reference stress. Given an explicitly supplied
physical height-error energy premise
$R(eta-tilde(eta))^2/2 <= X^2$, with $X>=0$, the conditional Lean theorem in
`FreeSurfaceResponse/SurfaceNormalBalance.lean` proves

#align(center)[
  $abs(T_(z z)-tilde(T)_(z z)) <= abs(G_n)+sqrt(2R) X$
  \
  $abs(T_(z z)-C_n) <= sqrt(2R) X$.
]

These premises must concern the same parameters, load side, reference and
anchored physical history. In the original global basis the
continuum tube supplies $X$ at the
certified-computation tier: its poloidal block radius for that mode and
phase on the receipt's cell satisfies $R(eta-tilde(eta))^2/2 <= X^2$ under
the tube's recorded premises, with the derivation not mechanised. That tube
also has a rate channel with pressure and stress radii. The T9 piecewise
path has a state envelope only. Finite residual/rate receipts and floating
diagnostic values do not manufacture this premise. A physical point has all
six normalized real phases; using these single-mode inequalities there
requires a separate weighted or joint energy-dual composition proof. Surface
pressure and interior normal stress have different observation requirements.

`Receipt::surface_normal_terms` borrows the actual original receipt and returns
five exact signed coefficients: $N$, $R tilde(eta)$, $tilde(T)_(z z)$, $C_n$ and
$G_n$. A shared positive `NonZeroRegister` denominator and canonical signs retain
exact cancellation. Construction uses the six original parameter words, the
selected endpoint load and height, source/stage poloidal words and the original
duration. It never trusts a floating traction residual. Both backward Euler and
Radau are supported. The `SurfaceNormalSide` type admits only start-right and
end-left; interior queries are outside this endpoint contract.

The original global basis has exact top slopes `2,1,0,...`, and third derivatives
are
`0,6,6,12,20,30,42,56`. Original-word endpoint rates and these traces give

#align(center)[
  $tilde(T)_(z z)=(3mu/h) tilde(W)'-(mu/(q^2 h^3)) tilde(W)'''
    +(rho/(q^2 h)) dot(tilde(W)')$.
]

The selected complete arithmetic root is
`surface_normal::kernel::evaluate`, including admission, reconstruction and
physical scaling. The
#link("../proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/Producer.lean")[source producer]
proves `original_words_successful`: an actual successful full-kernel call on the
original receipt packet identifies all five returned quotients and the positive
common denominator. With original parameter admission,
`current_readout_successful` identifies the reference stress with the existing
exact bulk-readout denotation. The nonzero-defect theorem retains the diagnostic
residual's opposite sign. These are source-model identities, with no bitwise
floating-readout equality claim.

`continuum_bounds_successful` composes the returned terms with the explicit
physical premises above, preserving both centers and their different radii.
The #link("../proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/README.adoc")[selected-source lane]
records the pinned Charon/Aeneas emission and recursive proof audit. Its
#link("../proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/RefreshV2/source-receipt.json")[RefreshV2 receipt]
records qualification at the catalogue checkpoint `559d4f8`, using the exact
compiler inputs declared in its receipt inventory. That fresh capture gives
all three byte-identical endpoint outputs bound to the existing proofs. The
#link("../proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/RefreshV2/verify.mjs")[RefreshV2 verifier]
requires the recorded input set and pinned tools/providers to match, with
retained external evidence available. The original v1 receipt is immutable
historical evidence. The retained verification establishes
selected-source/compiler/provider contact for its recorded inputs. Native word
capture, public borrowing/budget and lifecycle wrappers, floating accuracy and
continuum/PDE adequacy remain separate boundaries. Historical capture profiles
remain immutable and retain their original compiler-input snapshots.

`ResponseProbe::surface_normal_terms` first authenticates its actual followed
`ProbedCell` and requires its stored depth to be exactly one. Its returned terms
borrow that cell and retain the original instant, endpoint side and surface
location. The horizontal location is provenance; no phase sum is applied.
History, depth and selection refusals spend no budget. The receipt query
precharges 15,104 source-work credits; the probe query precharges 47,872,
including its bounded history check. Cancellation is inspected after debit,
before the fixed atomic arithmetic call. A later capacity refusal publishes no
partial result and neither query installs state or advances a cursor.
The 256-bit common dyadic input chart and fixed 160-limb registers are assessment
limits, not new restrictions on physical parameters. Source storage allowances
do not assert a compiler-stack or process-memory bound.

#pagebreak()
== Finite-catalogue slope and averaged vertical normal

`ResponseProbe::catalogue_observation` uses normalized full-torus area, with
mass one, at one admitted original cell-local time. It authenticates the
current `ProbedCell` and requires the probe's surface depth to equal one.
The completed observation borrows that actual cell and retains its six row
captures, original time/method/duration, endpoint or interior side, and site.
The site is provenance for `FullNormalizedTorus`; this is not a point reading.
A three-Boolean horizontal mask retains both normalized real phases of each
selected mode without changing physical state or vertical detail.

Let $a_(m,c)$ and $a_(m,s)$ be the exact reconstructed height coefficients,
and $d_m$ be `1,4,5` for the current wave catalogue. Full-torus orthogonality of
the $sqrt(2)(cos,sin)$ phases gives the dimensionless squared slope integral

#align(center)[
  $E=k_0^2 sum_m d_m (a_(m,c)^2+a_(m,s)^2)=E_R+S$.
]

The partition retains signed interpolation before squaring, then assigns each
complete mode to the retained or omitted sum. There is no arbitrary horizontal
complement supplier. The mask is an observation choice, independent of the
solver's vertical truncation. At a vertical transfer join, unchanged height
coefficients give the same slope-energy and normal observation.

For $n_z(s)=1/sqrt(1+abs(s)^2)$, Jensen and the scalar normal-component
Lipschitz bound yield

#align(center)[
  $1/sqrt(1+E) <= overline(n_z) <= 1, quad
    1/sqrt(1+E_R) <= overline(n_(z,R)) <= 1$
  \
  $abs(overline(n_z)-overline(n_(z,R))) <= min(1,sqrt(S))$.
]

These outputs concern averaged vertical normal components, not averaged full
normal vectors. Zero mean slope alone does not force the nonlinear mean normal
to equal its flat value. The acquisition is fixed normalized torus area; local
footprints, visibility, radiance, pixels and physical/PDE accuracy need their
own suppliers. No fitted spectrum or arbitrary unresolved-wave bound is admitted.

`CellLocalTime` preserves an original binary64 word in `[0,1]`, including signed
zero and the smallest subnormal. Time has its own exact chart $T/U$, separate
from the 256-bit height/wave-number chart. Backward Euler uses its exact affine
interpolation; Radau uses

#align(center)[
  $(1-4theta+3theta^2)a_0
    + (9/2)theta(1-theta)a_1 + (1/2)theta(3theta-1)a_2$.
]

The binary64 word for `1/3` is its exact dyadic value and is never snapped to
the rational Radau node. Physical elapsed time is original duration times
theta. Recorded absolute stage clocks remain metadata. No floating diagnostic
or floating root becomes an exact operand.

The six signed coefficients and three exact nonnegative energies use fixed
registers and shared positive denominators. Three fixed 65-step searches apply
integer squared comparisons and round their Q64 endpoints outward. Endpoint
one is exactly representable as the u128 numerator `2^64`, promoted to a limb
register before squaring. Zero slope gives the exact interval `[1,1]`; an empty
omitted contribution gives exact zero difference. Bounds may be wide and do not
assert that the physical surface contains only the three represented modes.

The query precharges 163,840 source-work credits, including the bounded history
check and the 131,072-credit arithmetic allowance. Refused history/depth and
insufficient work do not debit; cancellation is checked after debit and before
publication. Capacity or cancellation returns no partial observation and makes
no state/cursor change. Fixed 96-limb registers cover the separate time and
coefficient charts with explicit checked arithmetic; published live-storage
allowances do not assert ABI stack or process RSS bounds.

The complete new native-used pure root is
`catalogue_observation::kernel::evaluate`, including all six original rows,
time reconstruction, mask partition and outward roots. The
#link("../proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/Producer.lean")[complete source producer]
identifies the actual original-word coefficients, positive denominators, exact
energy partition and rounded comparisons. `catalogue_bounds_successful`
composes the actual successful return with the same whole-torus analytic
observation. Flat and all-retained controls preserve the exact unit/zero
endpoints, and zero coefficients retain canonical signs.

`physical_catalogue_bounds_successful` identifies the full mean with the
existing metre-coordinate slope readout under explicit original positive
parameter admission. It does not assert bitwise floating equality or continuum
adequacy. The
#link("../proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/README.md")[independent source lane]
and #link("../proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/source-receipt.json")[checked receipt]
retain the actual Charon/Aeneas output and recursive type/value audit at the
catalogue checkpoint `559d4f8`, for the exact input set in that receipt. Native
capture, probe authentication, borrowing/budget/lifecycle, floating accuracy,
and physical/PDE or optical suppliers remain separate boundaries. The
qualification is finite-catalogue geometry; it constructs no broader physical
or optical certificate.

Both qualifications depend on the receipts' exact input inventories and
retained archives, including then-present worktree inputs outside the Git
checkpoint. Checking out the commit alone is insufficient. With the recorded
input sets restored or matching, the pinned tools/providers matching and the
retained external evidence available, run:

```sh
node proofs/Navier/FreeSurfaceResponseSurfaceNormalSource/RefreshV2/verify.mjs
node proofs/Navier/FreeSurfaceResponseSurfaceObservationSource/verify.mjs
```

The T9 module and Cargo registrations change the crate-wide compiler-input
inventory. Unchanged selected kernel bytes preserve the recorded equations,
but do not establish fresh compiler contact for this tree or extend
either qualification to the new solver.

#pagebreak()
== Persistent physical probes

`ResponseProbe::bind` fixes exact fractions of the horizontal period, an original
normalized-depth word, and the original physical parameter words. In particular,
the depth and wave-number words fix the physical scale across vertical transfers.
The cursor retains coefficient words, recorded time bits, step count, the full
last-commit payload and cumulative survivors. Original-word-equivalent histories
are equivalent here; the API does not claim a global identity for an operational
event. Binding starts observation at that state and does not authenticate an
earlier cell retrospectively.

One probe's `commit` validates the actual prepared source and precharges its work
before invoking the existing installation. It returns a privately constructed
`ProbedCell` containing the original receipt and full before/after checkpoints.
Other probe locations use `follow_commit` on that same witness; they do not
install it again. A refused probe commit returns the still-owned `Prepared`, so
the caller can retry or cancel. A `ProbePreview` is a numerical candidate reading
and never advances the cursor. It cannot substitute for `ProbedCell`.

After `State::transfer`, each probe uses `follow_transfer` with the returned state
and actual transfer. The cursor verifies the source history, survivor masks and
target words, and retains six complete captured handoff contexts. The next
committed token preserves that context even though physical commit replaces the
state's old history. Matching target values and clock bits alone cannot substitute
a different discarded tail, old duration, or cumulative survivor context.

`sample` reads the latest followed cell at the fixed site. Its instant identifies
start-right, interior, or end-left meaning, normalized-time bits, original
duration and recorded stage clocks. Local elapsed physical time is `D theta`;
rounded absolute clocks do not provide an exact accumulated physical origin.
Numerical height, velocity, pressure and traction are the existing readouts,
without a new floating-evaluation or continuum bound.

`transfer_sample` connects the actual followed handoff and committed successor to
the three numerical observations and six separate mode/phase exact pressure
accounts. Their captured parameters, depth and original durations agree with the
diagnostic context. `ProbeTransferSample::point_bounds` now composes these signed
accounts at that same stored site with the admitted Q48 horizontal phases. Those
phases already enclose $sqrt(2) cos$ and $sqrt(2) sin$; no second normalization
or floating trigonometric evaluation enters the interval arithmetic.

The result borrows the authenticated sample and exports closed signed Q64 Pa
intervals for discarded pressure, discarded normal stress, the successor-rate
correction, total pressure change and total normal-stress change. Each total uses
its exact modal coefficient before phase uncertainty, preserving cancellation
between discarded and rate contributions. Six separate phase rectangles can
widen the sum because physical phase correlations are unused. Per endpoint,
outward product rounding adds at most $6 times 2^(-64)$ Pa; the corresponding
width expansion is at most $12 times 2^(-64)$ Pa, in addition to phase uncertainty.
There is no relative-accuracy promise for tiny changes.

These are finite changes between stored receipt polynomials at the transfer
join. They do not enclose the floating numerical readout or absolute pressure,
and do not supply continuum error. Changed loads remain visible and may contribute
to the rate correction; they are not isolated as a new forcing bound. A bound
wider than a requested tolerance means that tolerance is not established.

Work is bounded and precharged. The six exact accounts use a fixed array; the
published workspace figure is source-level storage accounting, not an ABI stack
or process-memory guarantee. Insufficient work or cancellation changes no
physical owner or probe cursor. A capacity refusal after debit returns no partial
group. Missing accuracy evidence is not a claim that the physical error exceeds a
tolerance.

The point query separately precharges 5,053,952 source credits, each covering a
scalar step or a walk over at most 164 limbs. Its at most 60 fixed-width divisions
have a worst-case total of 309,841,920 limb-scan iterations; each iteration may
read both operands. Cancellation is checked before each division and before
publishing the group, with no check inside a division. The source workspace
includes the live borrowed sample, result and bounded temporaries; it does not
assert a compiler stack or process-memory bound.

This probe wrapper has no selected-source qualification. Existing response and
detail production equations and source spans are unchanged; additive registrations
change the containing files' hashes. The new point consumer has native exact
arithmetic, a mathematical inclusion argument and rational-oracle tests; it has
no mechanically checked pressure-composition theorem. Frozen proof
profiles and receipts remain historical authorities for their named snapshots;
they are not silently updated to qualify this wrapper. The fixed-load Lean
pointwise state/rate theorem still requires supplied state and rate bounds.

#pagebreak()
== Bounded depth polynomial core

The additive `PiecewiseMesh` and `PiecewiseField` types provide exact scalar
polynomial operations independently of the current fluid solver. A mesh has
1 to 15 strictly positive elements on normalized depth `[0,1]`, with integer
nodes over `2^32`. Unit, T9, T11, Full13 and Full15 constructors use the same
admission. This geometry does not contain a slab depth `h` or a physical history.

On `r=a_e+H_e s`, with `s` in `[0,1]`, shared nodal words and local bubbles give

```text
f_e(s) = (1-s)y_e + s y_(e+1) + s(1-s) sum_j b_ej s^j,
j=0,...,p-2,        2<=p<=8.
```

Every finite binary64 input is interpreted exactly, including subnormals.
Both signs of inactive zero are admitted and their original words retained;
nonfinite or nonzero inactive slots refuse. Computed exact zero has a
nonnegative sign. The endpoints share actual node words, so the field is C0.
It is a general scalar field; a zero bottom value is an explicit predicate.

The borrowing `PiecewisePrimitive` defines the integral from the bottom, with
degree bound `p+1<=9`. Its local constant is the exact sum of earlier element
integrals, not a separately admitted word. Consequently `W(0)=0`, `W'=f`,
and both `W` and `W'` agree across joins. `W'(0)=0` additionally needs `f(0)=0`.
Higher derivatives are local and can have different one-sided join values.

For low-to-high power coefficients `c_i` and `d_j`, exact operations use

```text
partial_r^d f = H_e^(-d) partial_s^d f,
integral_e s^k f dr = H_e sum_i c_i/(i+k+1),
integral_e f g dr   = H_e sum_ij c_i d_j/(i+j+1),
W_e(s) = W_e(0) + H_e sum_i c_i s^(i+1)/(i+1).
```

Queries accept an explicit element and exact local Q32 coordinate, including
one. Field and primitive moments and same-mesh products remain rational, with
all cross terms and possibly different degrees; primitive products reach degree
18. No conversion of integrated coefficients back to binary64 is needed.
There is no mesh overlay or arbitrary rational-knot API. Physical derivatives
would additionally require the caller's factor `h^(-d)`.

Admission precharges 4096 scalar source credits; exact queries precharge
4,194,304 credits counting bounded scalar steps or walks over at most 160 limbs.
Fixed arrays and explicit capacity checks cover original words and intermediate
integers. Cancellation is polled between bounded arithmetic chunks and before
return. Insufficient budget spends nothing; later refusal returns no partial
object and changes no input. Storage figures concern source live values rather
than compiler stack or process memory.

The matching Lean lemmas in
`proofs/Navier/FreeSurface/PiecewisePolynomial/README.adoc`
concern the shared-node/bubble denotation, local scaling, moments and cumulative
primitive identities. They are semantic proofs, with no
new source-derived successful-return theorem for this native implementation.
The original basis, `RowWords`, fluid operators, transfer and tube contracts
retain their scope. Piecewise all-test residual lifting, mesh-switch charges
and validated history prediction remain subsequent work. The separate
numerical evolution path below does not discharge those obligations.

#pagebreak()
== T9 numerical flow proposal

`response::piecewise_flow` adds a numerical Galerkin reference for the same
fixed slab, all three existing waves, both normalized $sqrt(2)(cos,sin)$ phases,
and both velocity sectors. `DepthDescriptorV1` fixes degree-six continuous
$V=W'$ and $B$ on nine elements:

```text
T9 = [0, 2^-12, 2^-10, 2^-8, 2^-6,
      1-2^-6, 1-2^-8, 1-2^-10, 1-2^-12, 1].
```

There are 54 coordinates per sector: shared nodes `y1..y9`, with bottom `y0=0`,
then five local integrated shifted-Legendre bubbles per element. On
`r=a_e+ell_e*s`, the original words denote the rational shape

```text
f_e(s)=(1-s)y_e+s*y_(e+1)+sum_(j=1)^5 b_ej*integral_0^s P_j(2t-1)dt.
W(r)=integral_0^r V(x)dx.
```

The bubble coordinates have no extra element-width factor. The primitive
introduces `ell_e` and inherits earlier element integrals. The represented
$V,B$ are C0 and $W$ is C1 with zero bottom velocity. These coordinates differ
from the scalar core's monomial bubbles. Explicit traces
$t_i=W_i (1)$ and $v_i=V_i (1)$ keep normal/kinematic coupling distinct from
longitudinal shear; even a local first bubble has $t_i=-ell_e/6$ and $v_i=0$.

With $Q=q^2h^2$ and $R=rho g+gamma q^2$, the poloidal physical forms are

#align(center)[
  $M_(i j)=rho h integral_0^1 (W_i W_j+V_i V_j/Q) dif r$
  \
  $A_(i j)=(mu/h) integral_0^1 [4V_i V_j+(V_i'+Q W_i)(V_j'+Q W_j)/Q] dif r$.
]

Transverse mass and dissipation retain their $q^2$ weights. Height couples
through $R t eta$ and $dot(eta)=t^T a$. Cartesian longitudinal shear turns
the other phase with signs `(-,+)` and denominator $q^2h$; transverse shear is
the same-phase $k_perp dot tau$. Physical energy includes its single factor
$1/2$, with no additional phase half.

`PiecewiseOperator` assembles the forms; `PiecewiseRadauPlan` caches factors for
one original duration. `PiecewiseState::prepare` exclusively borrows the source
and returns `PiecewisePrepared`. Its receipt view exposes the actual source,
both stages and diagnostics. `commit` installs the stored second stage and
returns its owned receipt; refusal, cancellation and drop preserve the source.
`PiecewiseReceipt::capture` returns `PiecewiseCellWordsV1`, retaining parameter,
descriptor, integer-wave, source/stage, original duration and recorded-clock
words. Original affine endpoint tractions define forcing; actual rounded stage
loads are recorded separately. The quadratic Radau reference uses
`d/dt=D^-1 d/dtheta`.

Field, physical energy and work readouts use floating arithmetic. Element-local
16-point Gauss integrates the spatial polynomial degrees in real arithmetic.
Stage work includes `E(3Y1-Y2-2U0)/4`; continuous polynomial work instead retains
signed momentum/kinematic residual work. Neither diagnostic is an all-test norm.
Fixed heap lengths and a 262144-scalar source workspace allowance bound storage;
setup, plan and step precharges are `2^27,2^27,2^24`. Typed numerical, workspace,
budget and cancellation refusals publish no partial installation. These source
allowances do not bound compiler stack or process RSS.

Run the #link("../examples/piecewise_water_scene.rs")[full scene] from the root:

```sh
cargo run --locked --release --features simulation \
  --example piecewise_water_scene -- --output-dir piecewise-water-output
```

It evolves 2048 cells of `D=1/256` second from rest to eight seconds, using

```text
[h,rho,mu,g,gamma,k0]=[1,1000,.001,9.81,.072,.7].
```

Mode-zero cosine normal
traction rises to 10 Pa at 0.5 seconds, returns to zero at one second, then stays
zero; shear and other phases remain unforced. The example exclusively creates
`height-energy.csv`, `velocity-depth.csv` and diagnostic `receipt-words.csv`.
Without arguments it writes the height/energy series to stdout.

This additive API has no exact `I,K`, continuum error bound or selected-source
qualification of its own. The separate `piecewise_flow::charge` lane assesses
its receipts and carries a conditional state energy radius only: no rate,
pressure or stress radius. It does not broaden the persistent probes, pressure
queries, transfer or tube APIs, and adds no dependency or breaking API change.
