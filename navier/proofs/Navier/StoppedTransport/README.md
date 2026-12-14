# How much must a stopped sampler report?

One qualified bit suffices with an overlap of **3.70% through 4.72%** of the
original cell volume. It requires changing the recovery draws and cuts.
Keeping the same first request, no adaptive policy can reach an overlap
width of 1.027054 percentage points. The exact supremum lies just below it.

## Experiment and scope

The four unit cells A, B, C, D start at a rotation of (4,3,2,1). The first
request at A is `d = 5/102`. Its reading is lost. The withdrawal has
**permanently ended**, with actual fraction `s ∈ [0,d]`. A timeout leaves
this unresolved. A volume bound alone never authorizes the next draw.

Blank refill restores the unit volume after every withdrawal. Only after the
first refill, simultaneously replace each level by five sixths of itself
plus one sixth of its cyclic successor. Two successful attempts remain.
Each report may be any real number within `e = 49/1000` of the solute
removed, including both endpoints. The controller may stop early. After
the last refill, average each level with the four-cell mean. The named
cell must finish **strictly above three**.

The bit certifies low (`s ≤ h`) or high (`s ≥ l`). Both must work throughout
`[l,h]`, including its endpoints. Policies see the bit and subsequent reports.
The first request, transport timing and error bound stay fixed. This result
covers the lost-first-reading branch. Atlantic's `OneBit.lean` separately
handles a successful first reading. We do not optimize the first request.

## Sharp limits

[Overlap.lean](Overlap.lean) proves `Limits.qualified_iff`. A pair of
thresholds works exactly when **a < l ≤ h < b**, where a and b are the
unique roots in [0,5/102] of the following respective polynomials.

```text
128316000 a² + 1297384495 a − 48101654 = 0
13000 b³ − 78608 b² + 107746 b − 4913 = 0

0.0369408994136083 < a < 0.0369408994136084
0.0472114314106500 < b < 0.0472114314106501
```

[Limits.lean](Limits.lean) certifies the brackets and strict monotonicity.
The table gives suprema in percentage points of original cell volume.
Each upper limit is excluded.

| Constraint | Exact width supremum as a fraction | Percentage points |
| --- | --- | ---: |
| Atlantic's recovery draws and cuts unchanged | 151/3206 − 243/5540 | 0.3236373 |
| Adjustable recovery, midpoint fixed at 4.5% | 2(b − 0.045) | 0.4422863 |
| Adjustable recovery and midpoint | b − a | 1.0270532 |

For the unchanged policy, `original_iff` gives `243/5540 ≤ l` and
`h < 151/3206` within the legal range. At the first limit an A report
ties the A/B cut and wins. At the second, A finishes exactly at three.
With adjustable recovery, `Limits.width_iff` proves every smaller
nonnegative width is attainable. `hidden_loss` rules out recovery with
no volume information for this request.

## A rational policy

An estimate with absolute error at most **0.51 percentage points** suffices.
Emit low through 4.21% and high above it. Only the bit reaches the controller.
[Policies.lean](Policies.lean) proves this in `estimate_safe` and verifies
both permitted answers independently in `wide_works`.

| Flag | Possible s | D probe m | Effective D repeat n | Physical repeat n/(1−m) |
| --- | --- | ---: | ---: | ---: |
| Low | [0, 0.0472] | 31/625 | 6023/20000 | 6023/19008 |
| High | [0.037, 5/102] | 2473/50000 | 5603/20000 | 28015/95054 |

For a flag interval [u,v], let D(w,s) be the level at D immediately after
transport when w starts hot. For A, B, C, D in order these levels are
`(9−4s, 11−s, 17−2s, 23−3s)/6`. Define the cut for dose t between openings
i and j as `t (D(i,u) + D(j,v)) / 2`.

1. Probe D. Through the B/D cut for m, repeat D with the physical fraction
   in the table. Use the A/B and B/C cuts for n to choose A, B or C in order.
2. Above that first cut, draw 0.045 at C. Choose D through 0.120 and C above.

Ties go to the lower branch. `terminal_margins` proves the exact minimum
excess above three drops from 1177/2448000 for Atlantic's 4.4% to 4.6% band
to **511/244800000** (about 0.00000209) for the wider band. Both occur with
A hot, full removal, high flag and zero probe error. Use the wider policy
only under the stated exact dosing and total report-error assumptions.
Additional actuator or rounding errors require their own budget.

## Why adaptivity cannot beat the limit

[Physics.lean](Physics.lean) proves mass balance and equivalence between
physical decision trees and the effective doses in [Model.lean](Model.lean).
Only the initial hot site can win. Removing a unit of solute costs one unit
of eight times its terminal excess, or five units when drawn from that site.

For one flag interval [u,v], define

```text
M = 2e / (2 − v/2 + u/6)
N = 2e / (1/3 + 2u/3 − v/6)
T = (4/3 − 52v/3) / (3/2 − 2v/3).
```

[Sufficient.lean](Sufficient.lean) constructs a policy whenever M + N < T.
[Necessary.lean](Necessary.lean) proves necessity for v ≥ 0.047, covering
both limiting thresholds. Shared admissible reports force a first probe at D
with m > M. One possible report then forces a repeat at D. The same repeat
must distinguish A at u from B at v (n > N) and leave A at v strictly above
three (m + n < T). Choosing the repeat adaptively cannot evade those
simultaneous obligations. For smaller v the low interval already satisfies
the sufficient inequality.

## Reproduction

From the repository root run

```sh
cargo test --locked -p navier --test stopped_transport
(cd proofs && lake build Navier.StoppedTransport.Policies)
```

The [independent Rust simulator](../../../tests/stopped_transport/ring.rs)
uses exact rationals and simultaneous fluxes. The [tests](../../../tests/stopped_transport.rs)
replay [both histories](../../../tests/fixtures/stopped_histories.csv), copied
verbatim from Atlantic's `stopped-transport/histories.csv`. Identical admissible
reports make the full-dose rule choose B twice, while only A wins the first
trial and only B wins the second. The repeat removes an effective 20/73 of
D's post-transport solute.

The sweep checks all 2501 fractions k/51000 plus exact bounds and midpoints,
all openings, both flags wherever allowed and extreme admissible reports.
Lean covers the continuum. No correspondence with the existing transport
solver or executable Rust has been assumed or proved.
