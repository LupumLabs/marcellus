# Two-point separation is exact

At fixed opposite observations and fixed marks, the absence of a separating
functional is equivalent to physical realizability with at most eight positive sites,
zero gradients, and Hessian −I on the plane at **both** observations.
Consequently the universal conjecture S1, the universal separation test, the radial
test, and S1 restricted to such round pairs with m ≤ 8 are equivalent.
All four statements remain open.

| File | Proved endpoints |
| --- | --- |
| ConverseCone | `interior_zero`, `universal` for the actual finite conic hull |
| ConverseSparse | `independent`, `sparse` with at most the linear dimension |
| ConverseSigned | `realize`, `needs_two`, `alternative` for ten real jet entries |
| ConverseLift | `round_lift`, `instance_of_pair`, `copy` on a prescribed plane |
| Converse | `fixed`, `separates_iff_eight`, `radial_iff_eight` |

See [the argument](reports/Converse.txt),
[independent review](../Campaign/reports/ConverseReview.txt)
and [cross-inquiry checks](../Campaign/Checks.md) for the formal equivalence to the
predicates in Reduction. Rebuild in `proofs/` with the AGENTS.md environment.

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Duality
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Duality
lake build "$r.Converse"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.Converse" > "$w/Audit.lean"
for f in ConverseCone ConverseSparse ConverseSigned ConverseLift Converse; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$w/Audit.lean"
done
lake env lean -DwarningAsError=true "$w/Audit.lean"
```
