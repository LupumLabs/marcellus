# Short witnesses for S2

At depth d there are d positive sites on the open side being counted.
The general S2 conjecture is equivalent to testing systems with at most
5d + 8 positive sites in total at each depth d. The one-near case is
equivalent to the restriction with at most thirteen positives.

These are reductions to bounded numbers of labels. The positions and strengths
are arbitrary real parameters. Neither S2 nor the one-near case is settled here.

| Module | Result |
| --- | --- |
| ManyJets | Compression of all r gradients and plane Hessians to at most 5r labels |
| ManyData | Physical reweighting of a subset, retaining the marked sites |
| ManyCount | Finite selection, full count violation, descent to the surviving depth |
| Many | `bound_iff_short`, `through_iff`, `at_iff`, `zero_iff`, `one_iff`, `one_witness` |

[The argument](reports/Many.txt), [independent review](../Campaign/reports/ManyReview.txt)
and [cross-inquiry tests](../Campaign/Checks.md) include the fixed-triple refinement.
The tests also discharge the depth-zero condition of `one_iff` using the closed
far-side theorem in Pole. From `proofs/` with the AGENTS.md environment run

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Duality
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Duality
lake build "$r.Many"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.Many" > "$w/Audit.lean"
for f in ManyJets ManyData ManyCount Many; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$w/Audit.lean"
done
lake env lean -DwarningAsError=true "$w/Audit.lean"
```
