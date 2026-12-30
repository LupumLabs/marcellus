# Signed impulse and retarded cancellation: bounded first milestone

At the pinned manuscript revision, the local identity (6.5) passes 480 exact
rational cases. Removing or reversing its transport term breaks every case.
A separate prescribed magnetic orbit has zero exact net impulse over one turn,
while its accumulated force magnitude is 6*pi. These are useful checks of the
local mechanism and of numerical bookkeeping; neither establishes the
self-consistent PDE estimate or the claimed global existence theorem.

## Placement and source

The original experiment ran in the detached Max worktree
`/Volumes/helio/rs-tgt/minerva-max`, based on
`8b168ce39651229a6bb42e710f2e0ec1ae39a1f3`. Commit `f6867a0` recorded the
checker and measured results. Commit `9d65248` clarified the comparator
mapping.

Max's `PROVENANCE.json` records its projection from the `max` subtree of
Minerva commit `dd289dcdb9a5b5be515983a5151cacb46cb458af`. The experiment is
licensed AGPL-3.0-only under the standalone Max license. The replay is
available in a Max source checkout and excluded from the Cargo package
archive.

The original review used the pinned OpenAI/math revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
It read the manuscript text and rendered manuscript pages 5–6 and 24–28,
the scope note, and the Lean challenge statement. The challenge contains a
`sorry` placeholder. Its comparator configuration names
`OAI.Analysis.VlasovMaxwell.Main` as the solution module. The validation
here covers finite algebra tests and analytic comparisons for prescribed
fields.
[Manuscript](https://github.com/OpenAI/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Global-classical-solutions-of-the-three-dimensional-relativistic-Vlasov-Maxwell-system-September-23-2026/paper.pdf),
[scope note](https://github.com/OpenAI/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/362.md),
[Lean challenge](https://github.com/OpenAI/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/VlasovMaxwell.lean),
[comparator configuration](https://raw.githubusercontent.com/OpenAI/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/VlasovMaxwell.json).

The [source manifest](sources.json) records the original downloads and
their SHA-256 hashes. The original files and page renderings remain at
`/Volumes/helio/rs-tgt/minerva-max/.local-vm/source/`. The experiment's
original review scope is recorded in [REVIEW.md](REVIEW.md).

## What Section 2 requires

The manuscript's normalization is q(v)=sqrt(1+|v|^2), u(v)=v/q(v), with
X'=u(V_X) and V_X'=K=E+u(V_X) cross B. A supported receiver starts in supp f0.
The particle density in the admissible datum of Eq. (1.2) is nonnegative,
smooth and compactly supported in phase space. The smooth initial electric
and magnetic fields have finite L2 energy, satisfy both Gauss constraints,
and are bounded together with every spatial derivative.

A classical solution is a C¹ triple that solves the coupled one-species
equations pointwise without background charge. The fields are continuous
in time with values in L2, and particle phase-space support stays in a
compact set on each compact time interval. Section 2 fixes a finite
horizon `T0 > 0` and considers a compact prefix `[0, t_*]` within the
solution's lifespan, with `t_* ≤ T0`.

Proposition 2.1 asserts the existence of datum/horizon-dependent M,A>=1 and P0.
A dyadic P>=P0 must also satisfy P>=1024*max q over **all supported
characteristics on the actual solution interval**. With L=log(2+P),
S(w)=P^2*L/w, and dyadic receiver energy scale w>=1, the entire interval of
length I must have w/8<=q_X<=8w. Its asserted conclusion is

    |integral K dt| = |V_X(t2)-V_X(t1)| <= M*P*sqrt(I) + A*I*S(w).

The norm is outside the vector integral. It does not bound integral |K| dt by
the same expression. The later nonnegative estimates allow measurable subsets
and lengths bounded by I<= (w/P)^2; the final signed estimate uses an actual
interval and its actual length. These quantifiers matter.

Section 2's conditional continuation argument uses q being 1-Lipschitz to
convert a doubling of maximum energy into a momentum increment. With
P=1024*2^n, w=2^n, the estimate forces a waiting time bounded below by a
constant divided by log(2+1024*2^n). Their divergent sum would exclude
finite-time momentum blowup, provided the proposition and continuation result
are correct. This exploration does not audit their proofs.

P is a solution-support bound, M/A/P0 are existential, and the estimate gives
no numerical truncation, interpolation, quadrature, or field-solver error.
Substituting a computed particle maximum into it cannot certify a discretization.

## What Section 6 cancels, and what remains

For one source label on a retarded branch, use t=s+r, rn=X(t)-Y(s),
d=1-n.u>0, D=1-n.a>0, e=1-a.u, and |n|=1. Here u is source velocity,
a=X' is receiver velocity, and a_t is differentiated in receiver time.
Equations (6.1)-(6.3) give

    dt/ds=d/D, r'=d/D-1,
    r*n'=(d/D)*(a-n)+n-u,
    H=Id+n tensor a/D, g=(u-n)/d, k0=u-(e/D)*n, H*g=k0/d.

Suppressing the common 1/(4*pi), Eq. (6.4) combines the source-acceleration
and transport kernels. The local identity checked here is

    kernel = -(H/r)*partial_s_through_u(g) - H*g/(r^2*q^2*d)
           = -(k0/(r*d))'
             + e/(r^2*D^2)*(n/(q_X^2*D)-a)
             + n*(a_t.k0)/(r*D^2).

The transport term removes a cone-geometry derivative contribution. Estimating
those pieces separately before integration discards this cancellation.
After multiplying by f*D to recover dt dy dv measure, the two residual densities
are f*e/(r^2*D)*(n/(q_X^2*D)-a) and f*n*(a_t.k0)/(r*D).
Their explicit formulas contain no source acceleration or inverse source
deficit d. The primitive still contains 1/d. Receiver deficit D also remains.
Thus this rearrangement moves costs; it does not erase every singularity.

In Proposition 6.3 the initial-cone boundary term enters with a plus sign.
Integration by parts also retains derivatives of the time weight, cutoff,
and varying projection. The Lipschitz time weight vanishes at interval
endpoints.
Lemma 6.2 uses a locally finite partition of unity and a fixed set of
selected small-sector indices. It treats derivatives through the source
variables (q,u) alone or the geometric variables (r,n) alone. The cutoff
cancellation in the force formula requires factoring out the common
physical multiplier.

Section 6 uses a_t=(Id-a tensor a)*K/q_X. The receiver term is therefore an
error involving the unknown receiver force. It must have a sufficiently small
coefficient. The manuscript's later direction/occupation/selection arguments
supply that coefficient; (6.5) alone does not close the signed bootstrap.
Bounded support and subluminal velocities on each compact classical interval
justify the changes of variables, labelwise integration and cone-tip limit.
Those qualitative prerequisites are distinct from the uniform estimates.

## Checker design and measured results

`check.py` needs only the installed Python standard library. It differentiates
the primitive using first-order Fraction-valued automatic differentiation and
evaluates (6.4) separately. The 480 rational geometries include three unit
directions, five source velocities, four receiver velocities, zero/nonzero
source and receiver accelerations, and two radii. The smallest d is 1/1000.
It replaces q^-2 by 1-|u|^2 and q_X^-2 by 1-|a|^2, avoiding irrational square
roots. Every vector component of (6.4)-(6.5) differs by exactly zero.
These are finitely many exact tests, not a universal algebraic proof.

The test set rejects omitted transport in 480 cases, reversed transport sign
in 480, omitted receiver term in 240, and inverted retarded clock in 456.
The checker also removes the source-acceleration term from Eq. (6.4)
with the primitive derivative kept intact and requires a mismatch in a
case with nonzero source acceleration. Degenerate cases can legitimately
hide a mutation. An independently solved inertial retarded branch checks
the primitive derivative by central differences. Halving h gives error
ratios 3.99967, 3.99992, 3.99998.

The distinct ODE experiment evolves position, momentum, signed force integral,
force-magnitude integral and electric work by RK4 in prescribed uniform fields.
For p0=(3,0,0), E=0, B=(0,0,2), q=sqrt(10), the exact angular rate is 2/q,
period pi*q, signed impulse zero, and absolute integral 2*pi*3. This orbit is
ordinary magnetic turning, not a realization of the retarded source cancellation.

| Steps per period | Combined x,p error | Signed impulse norm | Energy drift |
| ---: | ---: | ---: | ---: |
| 128 | 3.0832e-7 | 2.7577e-7 | 2.4634e-8 |
| 256 | 2.1754e-8 | 1.9458e-8 | 7.6999e-10 |
| 512 | 1.4387e-9 | 1.2868e-9 | 2.4063e-11 |
| 1024 | 9.2408e-11 | 8.2650e-11 | 7.5095e-13 |

The state error ratios approach 16: 14.17, 15.12, 15.57. The final absolute
integral is 18.8495559215094, versus 18.84955592153876 exactly.
The combined x,p error uses dimensionless coordinates; it is a reference
comparison, not a certified error bound. Signed impulse and p use the same RK
stages, so their agreement checks bookkeeping; the analytic orbit checks accuracy.

A quarter turn detects charge/cross-product reversal and omission of 1/q in
velocity, with state discrepancies 6.708 and 6.654. A full turn alone can hide
orientation errors. A proper rotation of the quarter-turn reference to
`B=(4/3,-4/3,-2/3)` checks the full position and momentum, signed impulse
and accumulated force magnitude for both charge signs. The pure magnetic
orbits, including a helix with parallel momentum, check for zero electric
work.

A crossed-field drift checks that `E+u cross B=0` preserves the momentum and
gives zero signed impulse, accumulated force magnitude and electric work.
A separate zero-field control checks free streaming. The electric
acceleration check from rest compares the full signed impulse with the
analytic vector (1.4, 0, 0). Its electric work/energy residual is 1.078e-12.
In a separate constant-field case, a negative charge starts with momentum
parallel to the field and decelerates. Analytic references check the
displacement, final momentum, signed impulse, accumulated force magnitude,
energy change and negative work.

Parallel electric and magnetic fields change longitudinal momentum linearly
and rotate its transverse component. For the analytic momentum with
transverse squared norm r² and relativistic factor gamma, the force
magnitude is `abs(charge)*sqrt(E_z^2+B_z^2*r^2/gamma^2)`. Composite
Simpson quadrature integrates that scalar reference on two grids.
The checker compares the full trajectory endpoint, signed impulse,
electric work and accumulated force magnitude with these references.
Holding the initial force magnitude fixed would overestimate the integral
by more than one unit.

Units are dimensionless c=m=charge_unit=1. To restore physical scales choose
a time unit t0: p_unit=m*c, x_unit=c*t0, E_unit=m*c/(charge_unit*t0),
B_unit=m/(charge_unit*t0), energy_unit=m*c^2. No SI values are passed into Max.
A uniform field on all space fails the manuscript's finite-field-energy
hypothesis, and there is no particle distribution or self-consistent Maxwell
coupling in this toy.

Max's `Circuit::evaluate` computes face current from supplied potentials,
velocity and imposed induction, then reuses it for Lorentz force and Ohmic
power. Its `FaceState` and `Power` diagnostics are finite-volume SI accounts.
`Circuit::solve_potential` computes steady circuit potentials. This Python
experiment integrates its own prescribed-field characteristic model in
dimensionless units.

## Reproduce and validate

Run from the repository root with Python 3.10 or later.

```sh
python3 -B experiments/vlasov-impulse/check.py
python3 -O -B experiments/vlasov-impulse/check.py
```

Both commands run all checks and print the original measurement fields
as JSON to standard output. `results.json` preserves the historical
output. Floating-point values can vary slightly by Python version.
The checker uses explicit exceptions, so optimization retains every check.
It uses only the Python standard library.

### Original verification evidence

The original checker runs, with and without optimization, produced the
committed results. The original Rust verifier first failed during package
extraction inside the Cargo workspace. Its rerun on October 7, 2026, passed
with Rust 1.98.0, pinned release archives, and a private offline Cargo cache
on the external volume. That run covered formatting, warning-denied Clippy
and documentation, native tests, the damping example, the archive source
and license, packaged tests, and the pinned consumer closure.

The archived outputs and verifier logs are in
`/Volumes/helio/rs-tgt/minerva-max/.local-vm/evidence/`. The Helen reviews
for both original commits are in that worktree's `.helen/elenchus/`.

The next bounded step is an independently derived symbolic proof of (6.5),
including its integration-by-parts boundary signs and measure conversion. That
would strengthen the local identity check before exploring the substantially
harder uniform occupation and selected-coefficient estimates of Sections 7-9.
