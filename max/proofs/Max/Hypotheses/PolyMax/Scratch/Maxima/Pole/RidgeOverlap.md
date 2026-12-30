# Overlap of fresh maximum arcs

[The first ridge slice](Ridge.md) proved the graph and arc calculus.
This continuation gives an exact six-site counterexample to a stronger
route to S2. Two distinct A arcs on the same regular ridge overlap on an
open interval of positive pole charges. Neither charge interval approaches
zero. Thus the proposed A-arc bound in Sides C3 fails, as does a monotone
staircase of disjoint charge intervals along a ridge.

The example proves a lower bound of two maxima on a side with one positive
source. S2 permits two. No upper bound on this example and no third maximum
are asserted. The statement that the two identified arcs are consecutive in
radius is also separate from the overlap theorem.

## Proof map

| File | Result |
| --- | --- |
| `RidgeFar` | `Single`, open `OneNear`, B-arc uniqueness and the exact budget `two_iff` |
| `RidgeOverlap` | Staircase statements, `zero_excluded`, `fresh_of_return` and `overlap` |
| `RidgeBoxPlane` | Cartesian field and Hessian, `maximum_of_jets` |
| `RidgeExampleData` | Exact positions, ratios, weights, charges and the two maxima `both` |
| `RidgeExampleSites` | Injectivity, signs, open side, `single` and `at_least_two` |
| `RidgeBoxRange` | Sound signed integer bounds, including reciprocal and square root |
| `RidgeBoxTest` | Angular test, rectangle subdivision, `certified` by `decide +kernel` |
| `RidgeBoxValid` | `sound` and `bounds` for every point of the closed rectangle |
| `RidgeBoxSites` | `fit` for the exact configuration, `estimates`, absence of poles |
| `RidgeBoxField` | Identity with the physical field, derivatives and continuity |
| `RidgeBoxPoint` | Strict circle test, positivity and higher recovered charge at exit |
| `RidgeExampleBranch` | Homeomorphism of the zero set, compact connecting piece, `later` |
| `RidgeExample` | `away_zero`, `both_fresh`, `same_ridge`, `common` and both refutations |

See [the report](reports/RidgeOverlap.txt) for the geometry, tests and remaining gap.
Each file's namespace is its module name. All data are in Lean. There are no
external records or numerical inputs to the proofs.

## Reproduction

Check the actual mounts and use the external environment in AGENTS.md.
Run from `proofs/`. The checker may take much longer than the other modules.

```sh
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Pole
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Pole
lake build "$r.RidgeExample"
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.RidgeExample" > "$work/Audit.lean"
for f in RidgeFar RidgeOverlap RidgeBoxPlane RidgeExampleData RidgeExampleSites \
    RidgeBoxRange RidgeBoxTest RidgeBoxValid RidgeBoxSites RidgeBoxField \
    RidgeBoxPoint RidgeExampleBranch RidgeExample; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$work/Audit.lean"
done
lake env lean -DwarningAsError=true "$work/Audit.lean"
```
