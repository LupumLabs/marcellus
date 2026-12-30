# first jets on signed-permutation orbits

No counterexample on this grid. Each active shell can use any nonempty union of
the 20 orbits with squared-coordinate ratios `a:b:c` for coprime integers
`a ≥ b ≥ c ≥ 0`, `1 ≤ a+b+c ≤ 7`. Take all permutations and all signs, then
normalize to unit length. The two shells can share directions. The result
covers all positive weights, all `0 < r ≤ 1` and all degrees. It requires
complete orbits on each shell. It leaves general first-jet injectivity and
noncoexistence of complementary annihilators open.

Commit `83e48b73` retired the Python search and its regression tests. Run
`git ls-tree -r --name-only 0d769e13 experiments` to locate `search.py` and
`test_search.py` in its parent revision.

## Search

The counts are inclusion-maximal defective supports before imposing the
physical moment equations. The last column counts maximal sets after taking
the union of the two families. All 937 received exact separating certificates.

| m | Jet defect | Complementary pair | Combined |
|---:|---:|---:|---:|
| 1, 2 | 0 | 0 | 0 |
| 3 | 1 | 0 | 1 |
| 4 | 4 | 4 | 5 |
| 5 | 4 | 8 | 9 |
| 6 | 33 | 48 | 57 |
| 7 | 35 | 101 | 98 |
| 8 | 416 | 547 | 767 |

At `m ≥ 9` one degree-18 separator excludes the whole grid. At `m = 0`
constants are detected. An empty shell also gives no defect since a single
active shell integrates squares exactly after rescaling each harmonic layer.

Write `X,Y,Z` for squared coordinates. Sign symmetry splits the degree-m
restriction space into parity blocks. Up to permutation, each consists of
the product of the first k coordinates times a homogeneous form g of degree
`floor((m-k)/2)` in X,Y,Z. Homogenization uses `X+Y+Z=1`. With no missing
factor, the jet tests g and every active squared-coordinate partial, by
Euler's identity and the tangent directions within the face. With one
missing factor only the transverse derivative survives and tests g. With
two or more, the jet vanishes. All rows scale to integers.

The recursion skips full-rank extensions, includes all blocks already in the
row span, then branches on the first remaining rank increase. This covers
every defective set by a defective superset. For complementary pairs, take
products of the separate value-defect families in degrees j and m-j.
Every nonempty orbit spans affinely, so each degree is at least two.

For each `2a+3b=n ≤ m`, use the degree-2n harmonic projection H of
`(XY+YZ+ZX)^a (XYZ)^b` with `n ≥ 2`. With `R=r²`, each moment column is
H on the outer shell and `R^n H` on the inner. Choose a threshold t and
multiply each equation by `R^max(t-n,0)`. Divide inner columns by the
common positive `R^t`. A rational simplex search finds a linear combination
strictly positive on each resulting column for all R. The verifier substitutes
`R=u/(1+u)`, clears denominators and checks all integer coefficients are
positive, including the leading coefficient for `R=1`. Such a certificate
excludes every positive rule on every subset. Failure to find one stops
the run as unresolved.

## Represented controls

The tests solve for positive orbit totals, print their integer ratios in
the order of `CONTROLS` and distribute each total uniformly. Independently,
they verify that every degree-d physical power moment
`sum w_i (p_i · u)^d`, `1 ≤ d ≤ 2m`, is divisible by `u · u`. This kills
every harmonic component of degree d by adjointness of multiplication by
the squared norm and the Laplacian. Odd monomials vanish by sign symmetry.

| m | r² | Outer nullity | Both value nullity | Outer values and inner jets |
|---:|---:|---:|---:|---:|
| 3 | 2/13 | 10 | 1 | 0 |
| 5 | 1/20 | 30 | 2 | 0 |
| 6 | 1/8 | 1 | 1 | 0 |
| 7 | 1/8 | 4 | 4 | 0 |

At m=5 the common kernel is spanned by `xyz(X-Y)` and `xyz(Y-Z)`.
At m=6 and 7 **every** outer-kernel vector vanishes on the inner sites.
The generator is `(X-Y)(Y-Z)(Z-X)`, with all affine multiples at m=7.
The reversed m=3 support has a genuine jet defect and fails the physical
moment test. The regressions also compare the recursive cover to direct
subset enumeration and the parity ranks to full ambient rotation rows.
