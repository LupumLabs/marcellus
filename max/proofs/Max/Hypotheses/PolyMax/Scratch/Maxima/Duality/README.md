# Paired jets and exclusion

This inquiry concerns S1, the exclusion of two planar maxima on opposite open sides
of the marked line. Its starting point is the numerical model in Apart. None of
Apart's programs, data or claims are used as hypotheses.

The first slice proves the implication from the precise open proposition
`Exclusion.Separates` to physical S1. It gives an unconditional certificate for reflected
pairs. A second certificate handles observations on the perpendicular bisector of
the marks, including unequal heights. A third covers rectangles where the marks and
observations are opposite pairs. All computations use real numbers. Each file’s
namespace is its module name.

| File | Contents |
| --- | --- |
| Jet | Ten-dimensional linear paired jet, invertible matrix coordinates |
| Cone | Rank-one sign conditions and abstract strict exclusion |
| Limits | Sign extension, marked zeros, two near-source limits |
| Exclusion | Signed source sums, `no_dominant`, `Separates` and `no_opposite` |
| Actual | Actual potential, projected gradient, Hessian and conditional `s1` |
| Mirror | A universal source inequality and unconditional `eq_of_equidistant` |
| Dipole | Marked dipoles as genuine derivatives of the source jet |
| Far | Constant gradients from actual distant charges |
| Rank | Eight necessary equations, dimensions and exact `adjust_iff` |
| MirrorRank | Rank seven and test dimension three for all normalized reflected pairs |
| Ratio | A scalar supporting line and directional square for prescribed distances |
| Bisector | Perpendicular bisector certificate and physical opposite-side exclusion |
| Inversion | The source chart and the equivalence of straddling and circle conditions |
| Pencil | Exact radial polynomial characterization of `Separates` |
| Schur | Certifying a positive matrix path by determinant and isolated pivot checks |
| Angular | The general angular quadratic and one rational multiplier criterion |
| RectPoly | Bernstein certificate for a bivariate polynomial on the unit square |
| RectBlock | Exact factorization and pivot signs for the rectangle |
| RectRay | Global radial positivity and two reciprocal contacts |
| Rectangle | A third physical exclusion, without a marked-distance equality |

The main dependency chain is Jet → Cone → Limits → Exclusion → Actual → Mirror.
The other branch is Limits → Dipole → Far → Rank. Rank also needs Exclusion.
MirrorRank depends on Rank. Ratio and Mirror feed Bisector. A third branch is
Exclusion → Inversion → Pencil. Schur and Pencil feed Angular, then RectPoly
and Angular feed RectBlock → RectRay → Rectangle. Rectangle also uses Mirror.
Reports in `reports/` cover each of these slices.

Two companion arguments have separate module maps and reproduction commands.
[Dominance perturbations](Perturb.md) construct nearby maxima.
[The converse](Converse.md) relates failure of a certificate to physical realizability.

## Reproduction

Check the external volumes and use the exports in AGENTS.md. Use Bash or Zsh in `proofs/`.

```bash
r=Max.Hypotheses.PolyMax.Scratch.Maxima.Duality
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Duality
modules=(Jet Cone Limits Exclusion Actual Mirror Dipole Far Rank MirrorRank Ratio Bisector
  Inversion Pencil Schur Angular RectPoly RectBlock RectRay Rectangle)
lake build "$r.Bisector" "$r.MirrorRank" "$r.Rectangle"
for f in "${modules[@]}"; do
  lake env lean -DwarningAsError=true "$d/$f.lean" || break
done
work=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
{
  echo "import $r.Bisector"
  echo "import $r.MirrorRank"
  echo "import $r.Rectangle"
  for f in "${modules[@]}"; do
    awk -v ns="$r.$f." '/^theorem / {print "#print axioms " ns $2}' "$d/$f.lean"
  done
} > "$work/Audit.lean"
lake env lean -DwarningAsError=true "$work/Audit.lean"
```
