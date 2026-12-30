# Dominant equilibria and nearby maxima

The goal of this slice is to check the perturbation asserted in the original
`Apart/Zdom.lean`. The earlier Apart report was absent. The proof starts from the
precise definition `Jet.Dominant` and returns actual maxima on the given plane.

| Module | Endpoints |
| --- | --- |
| PerturbAxis | `exists_axis`, `Axis.improves` for negative definite S |
| PerturbBall | `bound_of_unit`, `exists_peak` in a disk with a uniform curvature margin |
| PerturbSeed | `exists_seed`, the first-order vector identity for the physical field |
| PerturbSources | `swap`, `scaled_field`, `residual_tendsto`, `centre_bound` |
| PerturbLimit | `variation_eq`, `variation_zero`, `variation_cont`, `uniform` |
| Perturb | `eventually_extension`, `two_poles`, `straddling` |

See [the argument](reports/Perturb.txt) and
[the independent check](../Campaign/reports/PerturbReview.txt).
The proof uses no numerical search or external record. In `proofs/` with the checkout
environment from AGENTS.md, run the following commands.

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Duality
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Duality
lake build "$r.Perturb"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.Perturb" > "$w/Audit.lean"
for f in PerturbAxis PerturbBall PerturbSeed PerturbSources PerturbLimit Perturb; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$w/Audit.lean"
done
lake env lean -DwarningAsError=true "$w/Audit.lean"
```
