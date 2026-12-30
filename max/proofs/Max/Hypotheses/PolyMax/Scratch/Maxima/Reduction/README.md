# Flow P7 for nondegenerate maxima

The top-level result is `Assembly.p7 : S1 → S2 → M`. Both side conjectures remain open.
The count uses the actual potential, its equilibrium set and its restricted Hessian.
The proof works for all finite injective site configurations in a containing plane.

| File | Formal contents |
| --- | --- |
| Statement | `M`, `S1`, `S2`, `T1`, signed heights, source labels and in-plane maxima |
| Geometry | Strict lightness, axis exclusion, field projection and opposite source |
| Count | Exact partitions, side reversal, collinear and empty cases |
| Assembly | P7, the m + 2 variant from S2, and the one-sided consequence of T1 |
| Local | Restricted local maximum equivalences, ambient regularity and finiteness |
| OneSided | Gated T1 applied to actual local maxima, including zero or one positive site |

Every name belongs to the namespace of its file. The dependency order is
Statement → Geometry → Count → Assembly and Geometry → Local. Both feed OneSided,
which imports the library result in Offplane.Side.Count. The proof of P7 is independent of T1.
There are no numerical data or dependencies on other scratch inquiries.

## Reproduction

Use the mounted volumes and exports in the repository's AGENTS.md. Run from `proofs/`.

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Reduction
lake build "$r.OneSided"
for f in Statement Geometry Count Assembly Local OneSided; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || break
done
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
{
  echo "import $r.OneSided"
  for f in Statement Geometry Count Assembly Local OneSided; do
    awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' "$d/$f.lean"
  done
} > "$work/Audit.lean"
lake env lean -DwarningAsError=true "$work/Audit.lean"
```

The author's report in `reports/Reduction.txt` is preserved as written. The independent review
is in `../Campaign/reports/ReductionReview.txt`. No existing report was changed.


The OneSided extension is reported in `reports/OneSided.txt`. Its review is
recorded alongside the cycle comparisons in `../Campaign/reports/CycleReview.txt`.
