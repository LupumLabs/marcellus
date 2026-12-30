# Circle ridges of a variable Coulomb pole

The pole is label k. Its charge is replaced by a real number, leaving all other
labels fixed. The zero-charge potential is the background. Even at charge zero,
the library equilibrium predicate excludes the pole and every other site.

These proofs cover the ridge calculus, maximum-arc count and background endpoints
in the earlier Sides report. They use the actual ambient field and potential,
their derivatives and the Hessian restricted to the plane.

| File | Main results |
| --- | --- |
| `Ridge.lean` | Charge variation, angular test, uniqueness of charge, radial bound |
| `RidgeCircle.lean` | The circle test is equivalent to a nondegenerate local maximum |
| `RidgeBranch.lean` | P3 slope and reciprocal curvature, P5 strict convexity |
| `RidgeLocal.lean` | Local graph, uniqueness and gluing by the inverse function theorem |
| `RidgeArcs.lean` | P4 whole components, open charge intervals and exact count |
| `RidgeBase.lean` | P7 unique arc from each old maximum, A and B counts |
| `reports/Ridge.txt` | Scope, proof details and remaining questions |

All declarations are in the namespace of their file. From `proofs/` with the external
environment in AGENTS.md, use the following checks.

```sh
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Pole
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Pole
lake build "$r.RidgeCircle" "$r.RidgeBase"
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.RidgeCircle" > "$work/Audit.lean"
echo "import $r.RidgeBase" >> "$work/Audit.lean"
for f in Ridge RidgeCircle RidgeBranch RidgeLocal RidgeArcs RidgeBase; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$work/Audit.lean"
done
lake env lean -DwarningAsError=true "$work/Audit.lean"
```

The arc count uses arbitrary open regions. To count maxima in the strict positive
half-plane, take the open ambient half-space above the marked line. The maximum
predicate itself enforces membership in the plane.
