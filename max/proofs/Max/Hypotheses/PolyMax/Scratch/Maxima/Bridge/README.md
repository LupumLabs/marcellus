# The Lean bridge: round two of the attack on M ≤ m

Fifteenth session (19 December 2026), round two. The bridge from the library's crests (local
maxima in their plane of the potential of sites with two marked negative charges and every other
charge positive) to the charge map F = (α, β) of the half-plane coordinates, and the statement
T1 (M ≤ 1 for one-sided configurations) proved in Lean conditionally on the support inequality
(GK). Also the abstract injectivity lemmas (the derivative of a strictly concave function,
Lemma A) and the concavity of the elevated power mean, which were open statements of round one
(`Maxima/Sheets/Stmt.lean`). Everything in `Chart.lean` is proved; (GK) and (U) stay open. The
program `GK.lean` is a Lean `Float` program whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.EqVEivMQ`: the Lean agent. `REPORT.txt` (now
  `reports/Chart.txt`), `DESIGN.txt` (definitions, statements and proof plans; now
  `reports/Design.txt`), `Chart.lean` (everything, namespace
  `Max.Hypotheses.PolyMax.Offplane.Chart`; now `Chart.lean`), `Abstract.lean` and `Mean.lean`
  (copies of the first part of `Chart.lean`, Mathlib only).
- `/Volumes/helio-clytie/scratch/max/tmp/max.DM8sVN6I`: the reviewer. `REPORT.txt` (now
  `reports/ChartCheck.txt`), copies of `Chart.lean` (with `#print axioms` lines),
  `Abstract.lean`, `Mean.lean`, `DESIGN.txt`, the log `chart.out` of its check, and `gk/`: the
  Float check `GK.lean` (now `GK.lean`) and a variant `GK2.lean`.

## Files

| file | binary | from | role |
| --- | --- | --- | --- |
| `Chart.lean` | | `max.EqVEivMQ/Chart.lean` | every Lean claim (takes about three minutes) |
| `GK.lean` | `gk` | `max.DM8sVN6I/gk/GK.lean` | the reviewer's non-vacuity check of (GK) |

`Chart.lean` imports `Mathlib` and the library modules `Offplane.Hessian`,
`Offplane.Twin.Count.Scale`, `Offplane.Three.Line`; it copies no library code. Its declarations
are now in `Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart`. The old namespace sat inside
`Offplane`, so the change forced these edits: `open Line` became `open Offplane.Line`, and the
library names `fold` (in the def `region` and in `region_open`), `frame` (in `perp_zero`,
`place_surj`), `side`, `Twin.Count.apart`, `Twin.Count.apart_side` (in `one_sided`) got the
prefix `Offplane.`. Statements and proofs are otherwise unchanged; a module docstring is added.

`GK.lean` imports nothing. Changed: a namespace, the old `main : IO Unit` renamed `trials`, a
top-level `main (_args : List String)` that calls it, the unused bindings `X`, `Y` written `_`,
and the header comment moved into the module docstring. It computes and prints the same.

No records: the program draws its twelve configurations from a fixed seed, and the Lean file
reads none.

Reports: `reports/Chart.txt` (Lean agent), `reports/ChartCheck.txt` (reviewer),
`reports/Design.txt` (the agent's design note). Verbatim; no line is longer than 100 characters
and none had trailing spaces. Paths in the reports name the source directories.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
D=Max/Hypotheses/PolyMax/Scratch/Maxima/Bridge; B=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $D/Chart.lean
lake env lean -c $B/gk.c $D/GK.lean && $L/leanc -O2 $B/gk.c -o $B/gk && $B/gk
```

## Claims

Labels of the agent: Lean, Conjecture. "Verdict" is that of `reports/ChartCheck.txt`, which
checked a copy of `Chart.lean` with `#print axioms` (propext, Classical.choice, Quot.sound for
every main theorem) and found every declaration sound. Every Lean claim is in `Chart.lean`,
reproduced by `lake env lean -DwarningAsError=true $D/Chart.lean`.

- **1a** (Lean; sound). `grad_injOn_of_strictConcave`: on a convex set of a real normed space,
  the derivative of a strictly concave function is injective (through `concave_le_tangent`,
  `strictConcave_lt_tangent`). Proves `Sheets.Stmt.GradInjOnOfStrictConcave` (the case `ℝ × ℝ`).
- **1b** (Lean; sound). `injOn_of_support_pairing` (Lemma A): the support inequality, the
  critical relation, u injective and DF surjective on an open K give F injective on K;
  corollaries `injOn_of_support_inner`, `injOn_of_support` (`ℝ × ℝ` with `Line.dot`).
- **1c** (Lean; sound). `elevated_concave`: `(la / u₁ ^ 2 + lb / u₂ ^ 2 + lc) ^ (-1/2)` is
  concave on the open positive quadrant (via `mean_le_tangent`, `mean_eq_tangent`). Proves
  `Sheets.Stmt.ElevatedConcave`.
- **2 (i)** (Lean; sound). `equilibrium_iff`: `place z` is an equilibrium of the charges with
  -c at the marked sites iff `charge z = c`.
- **2 (ii)** (Lean; sound). `crest_iff_region`: at such an equilibrium the Hessian is negative
  on the plane iff z is in `region`.
- **2 crit** (Lean; sound). `pot_fderiv`: D pot z w = dot (charge z) (D chart z w).
- **2 (iii)** (Lean; sound). `hessian_eq`: D² (V_{charge z} ∘ place)(z)[w, w'] =
  dot (D charge z w) (D chart z w'); also `hessian_place`.
- **2 (iii')** (Lean; sound). `fderiv_charge_injective`: D charge z is injective on the region.
  With them `place_surj`, `chart_injOn`, `region_open`, `differentiableAt`, `chart_contDiffAt`,
  `potential_charges`, `field_charges`, `cramer`, `gram_place`.
- **2 (iv)** (Lean; sound). `charge_injOn`: (GK) on the region gives the charge map injective
  there; `crest_subsingleton`: (GK) gives at most one crest with given charges on the side e.
- **2 (v)** (Lean; sound). `one_sided`: positives strictly on the side -e, some positive site,
  c ≥ 0 and (GK) give a subsingleton set of crests (the shape of `three_crest_any`): T1
  conditional on (GK). (GK) is the hypothesis `support` of `one_sided` and `charge_injOn`:
  V_{F(z)}(place z') ≤ V_{F(z)}(place z) for all z, z' in the region.
- **(U) ⇒ (GK)** (Lean; sound, with a gap named by the reviewer). `support_of_concave`: a Q
  concave on `chart '' region` with Q ∘ chart = pot and DQ (chart z) = dot (charge z) gives
  (GK). The gap: Q = P ∘ u⁻¹ and the step from Hess_u P < 0 on a convex open set to concavity
  are not formalised.
- **(GK), (U)** (Conjecture; open). For one-sided configurations; the only missing input for T1
  in Lean. Not stated in Lean beyond the hypothesis `support` above.
- **Non-vacuity of (GK)** (reviewer, Float). The hypothesis `support` holds on a nonempty region:
  `gk` (sites (-1, 0), (1, 0), 1 to 3 random positives below the line, grid 90 × 45): 11 of 12
  configurations have a nonempty region (27 to 306 points), F > 0 on it, and the largest
  relative V_{F(z)}(z') - V_{F(z)}(z) is 0 (trial 9 has an empty region). Command: `$B/gk`.

## Smoke runs (this move)

- `lake env lean -DwarningAsError=true` on `Chart.lean` (exit 0, no output, about a minute
  here) and `GK.lean`. A copy of `Chart.lean` under `$TMPDIR` with `#print axioms` for the
  fourteen theorems named in the reports: propext, Classical.choice, Quot.sound for each.
- `gk` compiled from `GK.lean` and run in full (under a second): output identical, byte for
  byte, to the reviewer's binary `max.DM8sVN6I/gk/gk`; region sizes 34, 84, 94, 306, 61, 42,
  293, 27, 136, 0, 55, 83, worst value 0 wherever the region is nonempty, least F 0.013216.

## Left behind

- `Abstract.lean`, `Mean.lean` (both directories): copies of the first part of `Chart.lean`.
- The reviewer's copies of `Chart.lean` (with `#print axioms`) and `DESIGN.txt`; its log
  `chart.out` (the axiom lists, given in `reports/ChartCheck.txt` and above).
- `gk/GK2.lean`: a variant of `GK.lean` with 2 to 4 positives on both sides of the line and 16
  trials, cited by no claim of either report.
- The binaries `gk`, `gk2` and the files `GK.c`, `GK2.c`.
