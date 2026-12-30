# anchor discovery and native replay measurements

Measured against the Euler word and anchor sources at `60076a8`. Python's exact
rational arithmetic implements the bounded producer. Two Rust executables check
each encodable submission through [`verify_anchors`](../../src/euler_word/window.rs).
One links the unchanged checkout sources. The other copies those sources into
scratch and wraps checked arithmetic to emit its actual operands and call sites.
The harness asserts equality of the two native verdicts for every submission.

## Archived measurements

This directory retains the [native driver](native.rs) and
[compact results](results.json). Commit `83e48b73` retired the Python harness.
Run `git ls-tree -r --name-only 0d769e13 experiments` to locate `profile.py`,
`replay.py` and `test_replay.py` in its parent revision.

The full trace (`--full`) includes the submitted records, maxima and counts for
each checked operation, and the first width refusal. Its keys identify the Rust
call path, line and column in the traced scratch source, along with the stage,
operation kind and operator. The compact results give maxima by stage and
operation, record field widths and the first width refusal if present.
Zero has width zero.
Each fixture exchange has one five-second deadline covering input, trace, and
verdict. The focused regressions exercise stalled reads and writes and a
continuous trace with no verdict.
Trace widths are the exact magnitudes of the attempted operations,
including one overflowing result recomputed in Python from the final operands
emitted by Rust. A skipped operation contributes no observation. Comparisons,
GCD internals, allocations and exact expansion of true weights are outside the
width profile. The diagonal native frames and zero-state admitted steps bind each
test to an exact step duration, spacing and physical deadline.

## Discovery counts

The producer enumerates sorted pure tuples of size `m+1` from the supplied pool.
If enabled after that pass, it enumerates equally spaced endpoint apices in
increasing order and tries the apex with each `m`-subset of the pool. It caches
directed powers by node and degree, rounds interval midpoints onto the specified
fit grids, and inverts every fitted matrix by exact rational elimination. It
submits fits with positive signed mass and a dyadic radius covering twice the
directed displacement. Precision, fit grids, radius exponents, rank and pool
cardinality are bounded in the harness. Pool acquisition is outside these counts.

| Case | Pure / apex tuples | Fits | Power evaluations / cache hits | Selected products / squares | Outcome |
| --- | ---: | ---: | ---: | ---: | --- |
| `(1)` | 1 / 0 | 1 | 2 / 0 | 2 / 0 | Accepted |
| `(1,2)` | 1 / 0 | 1 | 6 / 0 | 6 / 3 | Accepted |
| `(1,2,3)` | 1 / 0 | 2 | 12 / 0 | 16 / 8 | Accepted |
| Positive thick cubic pool | 5 / 1 | 46 | 18 / 54 | 24 / 12 | Accepted with fresh apex |
| Small-node cubic pool | 15 / 920 | 2,805 | 156 / 11,064 | 208 / 104 | Supplied pool and grid exhausted |
| `(1,64)` prescribed triangle | 1 / 0 | 5 | 6 / 0 | 6 / 18 | Supplied tuple exhausted |
| `(1,64)` replacement triangle | 1 / 0 | 1 | 6 / 0 | 6 / 18 | Accepted |
| `(1,1024)` separated degrees | 1 / 0 | 4 | 6 / 0 | 6 / 30 | Accepted |

The all-positive cubic pool is `(1/8, 3/10, 11/18, 33/40, 1)` with `gamma=7/11`.
The harness checks exact positive laws on disjoint index sets `{0,2,4}` and
`{1,3}`. Every four-subset contains one law and is affinely independent, forcing
a zero mass. Exact facet enumeration gives minimum squared distance
`14235529/614125800000`, sufficient for the ball of radius `1/240`. The first
apex `1439/1440` passed with the first base `(1/8, 3/10, 11/18)` on its sixth
fit. Native replay used `p=24` and the fitted dyadic grid exponent was `18`.

The small-node run traversed all 46 apex points and all 20 bases at each point.
No fit reached native replay. For `N` supplied nodes, the analytical candidate
bound is `choose(N,m+1) + (m*choose(N,m-1)+1)*choose(N,m)`. For a completed
directed power at positive degree `d`, the analytical counts are `popcount(d)`
selected products and `bit_length(d)-1` squares. The native `u64::MAX` case
shows 128 selected products and 126 squares for its two node powers. These
counts describe interval products, each of which checks both endpoints.

## Checked widths

The table gives the largest checked width within each replay stage. The detailed
output distinguishes the two GCD-cleared operands, the cleared numerator, the
reduced fraction, and each post-cancellation product numerator and denominator.
At order 32 the widest reduced Taylor sum measured 105 bits, while the cleared
left operand and cleared numerator reached 110 bits. For the fresh-apex facet
check, reduced mass sums reached 54 bits and the cleared left operand reached
55 bits. Reduced norm sums reached 96 bits and the cleared numerator reached
97 bits. The facet stages also include coefficient products.

| Accepted record | Radius square | Taylor sum stage | Target | Facet mass / norm stages | Facet mass square / radius-norm product | Node scale / power square | Coordinate error / displacement accumulation | All |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Intake cubic exact dyadic fit | 19 | 4 | 3 | 10 / 15 | 12 / 24 | 12 / 18 | 9 / 1 | 24 |
| Positive cubic fresh apex | 33 | 6 | 6 | 55 / 97 | 102 / 90 | 35 / 48 | 49 / 49 | 102 |
| Near deadline, order 32 | 77 | 110 | 24 | 61 / 75 | 121 / 76 | 53 / absent | 103 / 103 | 121 |
| Maximum binary degree | 123 | 2 | 61 | 61 / 1 | 122 / 123 | 64 / 127 | 127 / 127 | 127 |

| Native refusal | First overflowing check | Bits |
| --- | --- | ---: |
| Normalized mixed-column weights | GCD-cleared left operand, exact reduced prefix is `7937/15875` | 133 |
| Second normalized mixed column fixture | GCD-cleared addition of two 128-bit operands, exact reduced prefix is `79/99` | 129 |
| Dyadic radius `2^-64` | Squared denominator | 129 |
| Wide support node at power precision 63 | Node numerator times power grid | 191 |
| Large target denominator | Post-cancellation facet mass-square numerator | 186 |
| Thin exact fit with `D=12` | Post-cancellation radius-times-facet-norm denominator | 131 |
| Thin exact fit with `D=16` | Post-cancellation inverse coefficient-square numerator | 154 |
| Near deadline with exact rational fit | Post-cancellation displacement-square denominator | 137 |
| Near deadline with fractional span | Post-cancellation Taylor term numerator | 131 |

With identical physical deadline, nodes and radius, the near-deadline dyadic fit
passed at order 32 and the exact rational fit overflowed. The dyadic fit was refused at
order 31 by the support inequality and at order 33 by the profile cap. The thin
exact fits each have positive masses. The `D=8` fit passed. The `D=64` exact fit
already has a 449-bit fitted denominator and cannot be submitted. The search on
that prescribed triangle exhausted its fitting grid, and the replacement triangle
was accepted for the same input. Each such observation concerns fixed witnesses
or the bounded finder.

The order cap also gives an obstruction independent of a submitted witness. For
degree and spacing 1, deadline 16 and step duration 8,885,000, exact arithmetic
gives `T32(16) < 8,885,001 < 8,885,400 < T33(16) < exp(16)`. The target is
`1/8,885,001` and lies strictly in the feasible interval with lower node
`1/8,885,400`. Every node that native replay can allow at order at most 32 is at
least `1/T32(16)`, which exceeds the target. A convex combination of any such
nodes, including a law produced by mixed anchors, cannot meet the degree-one
moment. The explicit native fixture failed its support check as this predicts.
