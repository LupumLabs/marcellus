# Level comparisons and ridges at one near pole

Use the chart of inverse distances to the two marked sites. The directed source
defect Ψ is its tangent gap minus the two kernel pairings. If there is one positive
source on the same open side as the candidates, the proposed method compares
levels using its six directed defects. A charge strength multiplies every entry.
Compatibility only assigns real numbers to the levels. It does not solve the
equilibrium or the Hessian conditions.

## Level comparisons

| File | Scope |
| --- | --- |
| `Chain.lean` | Inherited Lean arithmetic from pairings to path and cycle inequalities |
| `Cycles.lean` | Weak and strict five-cycle equivalences, exact greatest common slack |
| `reports/Cycles.txt` | Proof and conventions for the level comparisons |
| `Psi.lean` | Inherited Float evaluations of source defects and cycles |
| `Plant.lean` | Inherited Float tests on gridded far sources |

The inherited source comments refer to a Pole report absent from the incoming
checkout. No claim is inferred from those references. The programs take arguments
directly and need no records. The oriented comparisons use `Ψ i j ≤ c i - c j`.
All proof names belong to the namespace of their file.

From `proofs/` with the external exports in AGENTS.md, check the proofs with

```sh
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Pole
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Pole
lake build "$r.Cycles"
for f in Chain Cycles; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
done
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
{
  echo "import $r.Cycles"
  for f in Chain Cycles; do
    awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' "$d/$f.lean"
  done
} > "$work/Audit.lean"
lake env lean -DwarningAsError=true "$work/Audit.lean"
```

The following are examples of the inherited programs. Their full command syntax is
in their module comments. The grid result is numerical, with no conclusion about
the continuum of far sources.

```sh
for f in Psi Plant; do
  lake env lean -DwarningAsError=true -c "$work/$f.c" "$d/$f.lean"
  lake env leanc -O2 "$work/$f.c" -o "$work/$f"
done
"$work/Psi" cyc 0 8 0 0.75 0 1.3333333333333333 0 0.4166666666666667
"$work/Plant" pts 0 0 3 0 0.75 0 1.3333333333333333 0 0.4166666666666667 - 0 8
```

## Variable pole and maximum arcs

[Ridge](Ridge.md) maps the six ridge modules to their proofs and audit commands.
The regular circle locus and the open locus of positive strengths giving local
maxima use different connected components. The number of active components of
the latter equals the number of actual maxima in the open region. See the
[report](reports/Ridge.txt) and [review](../Campaign/reports/RidgeReview.txt).

## The physical defect

| File | Scope |
| --- | --- |
| `DefectBasic.lean` | Nodes, graph recovery, two pairings and directed defect |
| `DefectWall.lean` | Nonnegative defects for sources on the closed far side |
| `DefectForm.lean` | Strict base and weak tip pairings at physical maxima |
| `Defect.lean` | Actual levels, `strict_drop`, `empty_near`, `one_near` and `five_near` |
| `DefectExample.lean` | Six rational strict comparisons, exact margin and `not_obstructs` |
| [Report](reports/Defect.txt) | Mathematical details, exact coordinates and limits |

The [physical review](../Campaign/reports/DefectReview.txt) and
[example review](../Campaign/reports/DefectExampleReview.txt) are separate.
Using the same external environment as above, run from `proofs/` as follows.

```sh
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Pole
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Pole
lake build "$r.DefectExample"
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
echo "import $r.DefectExample" > "$work/Audit.lean"
for f in DefectBasic DefectWall DefectForm Defect DefectExample; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || exit 1
  awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' \
    "$d/$f.lean" >> "$work/Audit.lean"
done
lake env lean -DwarningAsError=true "$work/Audit.lean"
```

## A counterexample on one connected ridge

[RidgeOverlap](RidgeOverlap.md) gives six exact sites. Two distinct fresh maximum
arcs on the same branch share an open interval of pole charges. Both stay away
from zero charge. This refutes the proposed nonoverlap test. Two maxima are
permitted by S2. See the [report](reports/RidgeOverlap.txt) and
[review](../Campaign/reports/RidgeOverlapReview.txt).
