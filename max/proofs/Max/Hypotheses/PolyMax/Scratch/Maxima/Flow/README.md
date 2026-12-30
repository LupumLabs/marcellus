# Flow and topology: round one of the attack on M ≤ m

Fifteenth session (19 December 2026). The flow angle: the side criterion f_y = Y - W y, the
Poincaré-Hopf relations on each half-plane, the gradient form F = grad_u P in the coordinates
u = (1/r_a, 1/r_b), the conjecture (U) that the one-sided crest region is u-convex (with the Lean
lemma `Cap.lean` that turns (U) into M ≤ 1), the Descartes bounds on geodesics, the route
(S1) + (S2) ⇒ M ≤ m, and the optimisers that test (S1) and (S2). Nothing here is proved beyond
`Cap.lean`; every program is a Lean `Float` program whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.JVwtkogh`: the prover. `REPORT.txt` (now
  `reports/Flow.txt`); `lean/Cap.lean` (now `Cap.lean`); Float programs built by `mk.sh` from
  parts: the shared library `PLib.lean` (copied from the verifier library of the session,
  `max.lXX9Hzzk`), `KCore.lean` (charge map and crest test), `LabelComps.lean` (components),
  `Head.lean` (the import of `Std.Data.HashMap`) and one `XMain.lean` per program; `Pc.lean` (the
  census tool of `max.lXX9Hzzk`, copied unchanged); the planted configurations `gen30/`,
  `gen21/`; the R3 example `equi.txt`; output logs.
- `/Volumes/helio-clytie/scratch/max/tmp/max.pjQNtprT`: the adversarial verifier. `REPORT.txt`
  (now `reports/FlowCheck.txt`), `V.lean` (own code; the binaries `v`, `v2`, ..., `v7` are builds
  of successive versions, `v7` is the final file and has every subcommand), a copy of `Cap.lean`
  with `#print axioms`, output logs and `rerun/` (the prover's binaries rerun).
- Records read by the commands but kept elsewhere: the test beds `gadA_m2` ... `gadD_m7` of
  `max.Img9lYq6`, `m3c5`, `m4c7`, `m5c9b` of `max.qJM8pI2z` and the 47 random M = 2
  configurations `max.Nkf0KpTI/rnd/r1.txt` ... `r47.txt`. They are copied into `records/` (other
  inquiries may hold the same beds).

## Files

Programs (each self-contained: the parts it was built from are inlined, in the order `mk.sh`
concatenated them; nothing is changed but the namespace, the name `run` for the old `main`, a
top-level `main` that calls it, wrapped lines and, in `One`, the unused `yhi` renamed `_yhi`):

| file | binary | built from | role |
| --- | --- | --- | --- |
| `Cap.lean` | | `lean/Cap.lean` | Lean lemma behind P4 (axioms: propext, choice, Quot.sound) |
| `Sides.lean` | `sides` | PLib, SidesMain | census by side of the line ab |
| `VarChk.lean` | `varchk` | PLib, KCore, VarChkMain | identities of P3 |
| `Ucx.lean` | `ucx` | PLib, KCore, LabelComps, UcxMain | u-convexity of K |
| `One.lean` | `one` | PLib, KCore, OneMain | components of K and planted censuses |
| `Ucy2.lean` | `ucy2` | PLib, LabelComps, Ucy2Main | the same for masses on Sigma |
| `ULine.lean` | `uline` | PLib, KCore, ULineMain | P'' along u-lines |
| `Norm.lean` | `norm` | PLib, KCore, NormMain | normalisations of the u-Hessian |
| `LineMax.lean` | `linemax` | PLib, KCore, LineMain | maxima of f on semicircles |
| `Both.lean` | `both` | PLib, BothMain | light equilibria on both sides |
| `Opp.lean` | `opp` | Head, PLib, KCore, OppMain | charges with maxima on both sides |
| `Box.lean` | `box` | PLib, KCore, BoxMain | ranges of F on the two sides |
| `Sym.lean` | `sym` | PLib, KCore, SymMain | point-symmetric pairs, (rho, t) scan |
| `Sym4.lean` | `sym4` | PLib, KCore, Sym4Main | random point-symmetric pairs |
| `Two.lean` | `two` | PLib, KCore, TwoMain | optimiser, two maxima |
| `Tri.lean` | `tri` | PLib, KCore, TriMain | optimiser, three maxima |
| `Push.lean` | `push` | PLib, PushMain | continuation from a bed |
| `Gen.lean` | `gen` | PLib, KCore, GenMain | planted configurations |
| `Pc.lean` | `pc` | `Pc.lean` | planar census of one configuration |
| `Verify.lean` | `v` | the verifier's `V.lean` | all the verifier's checks |

`Opp.lean` imports `Std.Data.HashMap` (shipped with the Lean toolchain); the others import nothing.

Records (`records/`, rows `x y z q`, negative sites first; a `CFG` line longer than 100
characters is written as rows, with the same number tokens, and its comment kept as a `#` line):

- `gen30/c0.txt` ... `c29.txt`: one-sided m = 3 configurations with a planted maximum
  (`gen 3 0 30 5 DIR`, seed found again here; converted to rows).
- `beds/`: the 24 test beds `gadA_m2` ... `gadA_m6`, `gadB_m2` ... `gadB_m5`, `gadC_m2` ...
  `gadC_m7`, `gadD_m2` ... `gadD_m7` (rows already), `m3c5`, `m4c7`, `m5c9b` (converted).
- `rnd/r1.txt` ... `r47.txt`: the random M = 2 configurations (converted).
- `equi.txt`: the R3 example. `r1_example.txt`, `r2_example.txt`: the R1 and R2 examples of the
  report. `r5_uline.txt`, `r6_pair.txt`, `r4_sigma.txt`: the configurations of R5, R6, R4 (the
  last one is not planar and only documents the masses on Sigma). `p3_counterexample.txt`: the
  verifier's configuration with M = 3 where T is not injective on K. The verifier's checks have
  these configurations hard-coded; `pc` and `sides` read the planar ones.
- `kmap2_gen30.txt`: a log (2 kB), the only record of the frontier census of the lobe on
  `gen30` (the tool `kmap2` belongs to `max.dnofoxjV`, another inquiry; copied, trailing spaces
  stripped).

Reports: `reports/Flow.txt` (prover), `reports/FlowCheck.txt` (verifier). Trailing spaces
stripped, separator lines of 101 `=` or `-` cut to 100, other lines longer than 100 characters
broken at a space (continuation indented by two); the words are those of the source. Paths in the
reports name the source directories.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
F=Max/Hypotheses/PolyMax/Scratch/Maxima/Flow; R=$F/records; B=$TMPDIR/flow; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $F/Cap.lean
lake env lean -c $B/ucx.c $F/Ucx.lean && $L/leanc -O2 $B/ucx.c -o $B/ucx
```

and the same for every program with the binary name of the table. In the commands below a
binary `x` is `$B/x`. The commands of the reports (`./x ...`) are the same with the record paths
below; the verifier's `./v2`, `./v4`, `./v7` are all `v`.

## Claims

Labels of the prover: Paper, Sketch, Float, Conjecture, Refuted. "Verdict" is that of
`reports/FlowCheck.txt`. A Paper claim has no program of its own; the programs listed are its
float checks.

- **P1** (Paper; valid, with two precisions). Side criterion f_y = Y - W y; convexity in cos θ
  on circles about ab; mirror gap f(Rx) - f(x) ≥ 2 y² |W| at a light equilibrium. Check:
  `v ident 200000 1`; `v censp 150 m m 0 0 60` (m = 1..4) for the gap.
- **P1(c)** (Paper; valid). One-sided: no equilibrium on ab, light iff in Π+, none off the
  plane. Check: the 699 one-sided censuses of `v censp` / `v cens`.
- **P2** (Paper; valid). Half-plane Poincaré-Hopf, one-sided: S_light = M + 2 (Q > 0). Check:
  `sides 2500 $R/gen30/c0.txt ... $R/gen30/c7.txt` (1 maximum, 3 light saddles in Π+, 2 heavy
  saddles in Π-); `v cens 100 1 2 0 0 60`; `v censp 150 m m 0 0 60`, m = 1..4.
- **P2b** (Sketch; valid as a statement, by the verifier's own degree argument). S_light =
  M + 2 + n_2 - n_1. No program.
- **P3, variance form** (Paper; valid). v^T H v = -3 Σ om_k Var(z) - W |v|², alpha/r_a =
  Σ om_k t_a^k, W = Y/y. Check: `varchk 20000 1` (1.3e-10); `v ident 200000 1`.
- **P3, gradient form** (Paper; valid except one clause, false). F = grad_u P, T = gradient of a
  1-homogeneous function; FALSE: "M is the number of points of T(K) on the vertical line".
  Counterexample `$R/p3_counterexample.txt`: `v fixed2` (M = 3, two maxima with equal charges and
  level), found by `v symgad`.
- **P4** (Paper, Lean-checked; valid). A u-convex set where Hess_u P < 0 carries at most one
  critical point. `Cap.lean`, theorem `Cap.eq_of_isLocalMaxOn_of_strictConcaveOn` (the step
  from a negative definite Hessian to `StrictConcaveOn` is not in the file).
- **P5(a)** (Paper; valid). At most 5 critical points of V on a geodesic of the upper half-space.
  Check: `v geo 3000 1 1500`.
- **P5(b)** (Paper; valid, sharp). One-sided: at most 5 extrema of f on a semicircle centred on
  ab, 3 on circles about a, b and Apollonius circles. Float: `linemax 2 0 40 2 0 61 40 800`,
  `linemax 3 0 40 3 0 61 40 800` (at most 2 local maxima on one semicircle). Check:
  `v chord 4000 1 1500 0`; control with positives on both sides `v chord 4000 2 1500 1`; the 5
  extrema on the R2 semicircle `v fixed`.
- **P6** (Paper; valid). (N1), (N2) at a maximum; (**) for two light equilibria. Check:
  `v ident 200000 1` (N1, N2), `v cens` / `v censp` (**).
- **P7** (Paper; valid). (S1) + (S2) ⇒ M ≤ m. No program.
- **P8** (Paper; valid as a sketch). Hyperbolic and circle canonical forms. No program.
- **(U)** (Conjecture, Float; open). One-sided crest region u-convex. Float: `ucx 1 0 300 2 140
  400 0`, `ucx 2 0 300 3 140 400 0`, `ucx 3 0 300 4 140 400 0`, `ucx 4 0 200 5 140 400 0`,
  `ucx 6 0 150 6 140 400 0`, `ucx 8 0 100 24 200 1500 0`, mode 1: `ucx 2 0 200 16 140 400 1`,
  `ucx 1 0 300 23 200 1500 1`, `ucx 3 0 300 21 200 1500 1`, `ucx 5 0 200 22 200 1500 1` (2257
  configurations, 1.83 million pairs, 0 failures). Check, wider ranges: `v ucv 100 1 1 20000 2000
  0 0`, `v ucv 400 2m m 20000 2000 0 0` for m = 2, 3, 5 (893 configurations, 0 failures); control
  `v pair` (on `$R/r6_pair.txt`).
- **One-sided M ≤ 1** (Float; open). `one 2 0 600 11 1500 140 2`, `one 3 0 400 12 1500 140 2`,
  `one 4 0 300 13 1500 140 2` (always M = 1). Check: 591 planted censuses `v censp 150 m m 0 0
  60`, m = 1..4, none with M ≥ 2.
- **Frontier of the lobe** (Float; not checked). 30 of 30 one-sided lobes on `$R/gen30/` have one
  frontier loop, kernel turning -π, 3 cusps. Record only: `$R/kmap2_gen30.txt` (tool of
  `max.dnofoxjV`).
- **(S1)** (Conjecture, Float; open, no uniform margin). The maxima lie on one side of ab.
  Float: `sides 3000 $R/beds/gadD_m2.txt $R/beds/gadD_m3.txt $R/beds/gadD_m4.txt $R/beds/m3c5.txt
  $R/beds/m4c7.txt $R/beds/m5c9b.txt`; `sides 3000 $R/rnd/r*.txt` (47 of 47 on one side);
  `opp 1 1 4000 2 160`, `opp 2 2 3000 3 160`, `opp 3 3 2000 4 160` (0 coincidences);
  `box 1 1 1200 2 160`; `sym 14 12 200 3000`; `sym4 2 1500 1 160 3000`, `sym4 3 1500 2 160 3000`;
  `two 1 3 300 20000 3`, `two 1 3 300 20000 7 1`, `two 1 3 300 20000 8 2` (0 successes). Check:
  `sides 3000` on all 24 beds of `$R/beds/`; `v sym 40 30 160` (log(alpha/beta) of one sign on
  K, least |log| 3.6e-3, tending to 0 with the height); 599 two-sided planted censuses.
- **(S2)** (Conjecture, Float; open). M+ ≤ 1 + m+. Float: tight on the beds (`sides`);
  `one 1 1 500 21 1500 160 2`, `one 2 1 400 22 1500 160 2`, `one 2 2 300 23 1500 160 2`;
  `two 0 3 300 20000 12 2` (19 successes, tight), `two 0 3 300 20000 11 3` (0). Check: tight on
  all 24 beds and on `$R/p3_counterexample.txt` (M+ = 3, m+ = 2).
- **Section 7 table** (Float; not checked). `two 0 3 300 20000 2` (14), `two 0 3 300 20000 12 2`
  (19), `two 0 3 300 20000 11 3` (0), `two 1 3 300 20000 3` (0), `two 1 3 300 20000 7 1` (0),
  `two 1 3 300 20000 8 2` (0).
- **Inconclusive** (Float, no weight; not checked). `tri 3 250 30000 2`, `tri 4 250 30000 3`,
  `tri 2 250 30000 5` (no success); `push $R/beds/gadD_m2.txt MODE IDX 250000 SEED` and the same
  on `gadD_m3.txt` (MODE 0 with IDX the pushed positive site, MODE 1 with IDX the pushed maximum;
  the seeds and indices of the five runs are not recorded): no crossing.
- **R1** (Refuted; valid). Light equilibria lie on both sides: `both 2 300 1 1200` (16 of 300),
  example `$R/r1_example.txt` (`pc $R/r1_example.txt 3000 1 0 v 0`). Check: `v fixed`, rerun.
- **R2** (Refuted; valid). f unimodal on semicircles: example `$R/r2_example.txt` with the
  semicircle of its comment (`linemax`). Check: `v fixed` (local maxima at θ = 0.1785, 1.2623).
- **R3** (Refuted; valid). A maximum need not be the global maximum on Π+: `$R/equi.txt`,
  `pc $R/equi.txt 3000 1 0 v 0` (M = 1, 3 light saddles). Check: `v fixed`.
- **R4** (Refuted; valid). (U) fails for masses on Sigma: `ucy2 2 200 2 120 300 0.02` (37 of 99),
  `ucy2 3 200 3 120 300 0.02` (55 of 116); `$R/r4_sigma.txt`. Check: `v sigma`.
- **R5** (Refuted; valid). P'' < 0 on an interval of each u-line: `uline 1 0 20 1 200 500` (19
  of 4000); `$R/r5_uline.txt`. Check: `v uline`.
- **R6** (Refuted; valid on the grid, finer grid too). Two-sided components of K u-convex, at
  most 1 + m+ of them: `ucx 1 1 300 12 140 400 0` (82/27/11, 77 failing pairs), also `ucx 2 1`,
  `ucx 1 2`, `ucx 2 2`; `$R/r6_pair.txt`. Check: rerun, grid 280 (`ucx 1 1 300 12 280 400 0`),
  `v pair`.
- **R7 / normalisation** (Refuted, Float; rerun only). No matrix-convex normalisation in the
  family: `norm 6 1 600 0` (best 372 of 2798), `norm 10 2 4000 1` (best 16 of 647).
- **R8, R9** (discarded; not checked). No program.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`; every program was compiled and
run from this directory with binaries in `$TMPDIR`:

- `sides 2500 $R/gen30/c0.txt $R/gen30/c1.txt $R/beds/gadD_m2.txt $R/rnd/r1.txt $R/rnd/r10.txt`:
  the same lines as the verifier's rerun and `sides_rnd.txt` (no empty `[1]` line now that the
  files are rows).
- Exact agreement with the report: `varchk 20000 1`, `uline 1 0 20 1 200 500` (19 of 4000),
  `norm 6 1 600 0` (the verifier's `rerun/norm.txt`), `pc $R/equi.txt 3000 1 0 v 0` (M = 1,
  Sl = 3, Sh = 0), `gen 3 0 30 5 DIR` (the 30 files of `gen30/`, and the rows of `$R/gen30/`),
  `v fixed`, `v fixed2`, `v pair`, `v sigma`, `v uline`, `v symgad` (the verifier's logs).
- `pc $R/r1_example.txt 3000 1 0 v 0`: light saddles at (-1.281935, 0.041164) and (2.125132,
  -0.076562), as in the verifier's `fixed.txt`; `pc $R/p3_counterexample.txt 3000 1 0`: M = 3,
  Sl = 7, as in `fixed2.txt`.
- Shortened runs, identical output to the source binaries: `ucx 1 0 20 2 140 400 0`,
  `one 2 0 15 11 1500 140 2`, `ucy2 2 15 2 120 300 0.02`, `linemax 2 0 3 2 0 61 40 800`,
  `both 2 30 1 1200`, `box 1 1 60 2 160`, `opp 1 1 40 2 160`, `sym 3 3 100 1000`,
  `sym4 2 20 1 160 3000`, `two 0 3 3 2000 2`, `tri 3 2 2000 2`,
  `push $R/beds/gadD_m2.txt 1 0 2000 1`, `v ident 3000 1`, `v censp 6 1 2 0 0 40`,
  `v geo 200 1 300`, `v chord 200 1 300 0`, `v ucv 6 1 2 4000 300 0 0`, `v sym 4 3 60`.

## Left behind

- `Ucy.lean`, `UcyMain.lean`: an earlier test of masses on Sigma (direct kernel), superseded by
  `Ucy2` and cited by no claim.
- The parts `PLib.lean`, `KCore.lean`, `LabelComps.lean`, `Head.lean`, the `XMain.lean` files and
  `mk.sh`: inlined into the programs (each `X.lean` of the source is their concatenation).
- `gen21/` (`gen 2 1 30 6 DIR`): cited by no claim.
- `lean/Cap.out` and the verifier's `Cap.lean`, `Cap.out`: the same lemma (the verifier's copy
  adds `#print axioms`); the axioms are listed above.
- The binaries and `.c` files of both directories (`v`, `v2` ... `v7` included).
- Logs not copied (each is reproduced by the command of its claim, and its counts are in the
  reports): the prover's `one_*.txt`, `ucx_two.txt`, `ucx_one_fine.txt`, `line_*.txt`,
  `sides_rnd.txt`, `opp_*.txt`, `sym4_*.txt`, `two_*.txt`, `tri_*.txt`, `push_*.txt`; the
  verifier's `fixed.txt`, `fixed2.txt`, `ident1.txt`, `cens_m2_one.txt`, `censp_one.txt`,
  `censp_two.txt`, `geo.txt`, `chord_one.txt`, `chord_two.txt`, `ucv_m1.txt`, `ucv_ext.txt`,
  `ucv_two_control.txt`, `sym.txt`, `symgad.txt`, `pair.txt`, `sigma.txt`, `uline.txt` and
  `rerun/`. The configurations they name are in `records/`.
