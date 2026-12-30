# Sheets of the charge map (M ≤ m, round one)

Fifteenth session, 19 December 2026, round one of the attack on M ≤ m: the number M of local
maxima, in their plane, of the potential of two negative and m positive coplanar charges. Angle
"sheets of the charge map": the frame a = (0,0), b = (d,0), the charge map F(x) = (α, β), the set
K where the Hessian at the charges F(x) is negative definite, its convexity in the inverse
distances u = (1/r_a, 1/r_b), and the edge-weight form of the Hessian in u.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.QMxaxmiE`: the prover. `REPORT.txt` (now
  `reports/Sheets.txt`), `Stmt.lean`, a Float library in parts (`Lib`, `A`/`A2`, `B`/`B0`, `C` to
  `I`) concatenated by `build.sh` with one of `Main1` to `Main8` into `S1.lean` to `S8.lean`
  (binaries `s1` to `s8`), output logs `*.txt`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.9oZCM9Ay`: the adversarial verifier. `REPORT.txt`
  (now `reports/SheetsCheck.txt`), `V.lean` (binaries `v`, `vb`, `vc`, `vd`, `ve`: successive
  builds of the same file), `Ax.lean`, `Ya.lean`, a copy of `Stmt.lean` with its compiler output
  `stmt.out`, output logs `*.txt`.
- Records read by the commands but kept elsewhere: the 24 beds of the census inquiry
  (`max.Img9lYq6/gad*_m*.txt`, `max.qJM8pI2z/m3c5.txt`, `m4c7.txt`, `m5c9b.txt`) and the scout
  files r1 to r6 of F2, which are `max.Nkf0KpTI/rnd/r1.txt` to `r6.txt` (the random M = 2
  configurations of the invariants angle).

## Files

- `Stmt.lean` (namespace `Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets`): the theorems
  `edge_form` and `triangle_form_pos` (E1, proved), the open statements `ElevatedConcave` (A1) and
  `GradInjOnOfStrictConcave` (P15) as `def`s of type `Prop`. In the source the open two were
  theorems `elevated_concave`, `grad_injOn_of_strictConcave` with placeholder proofs; the source
  imported all of Mathlib, the file here imports six Mathlib modules.
- `ChargeMap.lean`: the prover's program. It is the last version of the library (parts `Lib`,
  `A2`, `B0`, `C` to `I`, as in `S8.lean`) with one `main` dispatching every mode of `s1` to `s8`
  (`id`, `p2`, `loc`, `side`, `ovf`, `ovc`, `fam`, `ucx`, `mcx`, `pcx`, `geo`, `ucz`, `edge`,
  `off`). `A2` differs from `A` only by heights of sites off the plane, zero unless mode `off`
  sets them.
- `ChargeMapCheck.lean`: the verifier's `V.lean` (the last build, `ve`, has every mode).
- `AxisFamily.lean`: the verifier's `Ax.lean` (axis family against C3).
- `LimitCone.lean`: the verifier's `Ya.lean` (limiting cone of K at a when Y(a) = 0, V1).
- `records/`: the 24 beds (`gad*_m*.txt` as copied, `m3c5.txt`, `m4c7.txt`, `m5c9b.txt`
  converted from one `CFG` line to rows), the scout files `rnd_r1.txt` to `rnd_r6.txt` (converted
  to rows), the R4 counterexample `r4_counterexample.txt` and the two F3 hits
  `fam_two_hit1.txt`, `fam_two_hit2.txt` (rows extracted from the `CFG` strings of the logs
  `ucx_two.txt` and `fam_two.txt`). Rows `x y z q`, negative sites first; the reader takes the
  same numbers from rows as from the `CFG` line.
- `reports/Sheets.txt`, `reports/SheetsCheck.txt`: the two reports. Trailing spaces stripped and
  lines longer than 100 characters broken at a space (continuation indented by two); the words
  are those of the source.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`, `S` the directory of this file and
`R=$S/records`:

```
S=Max/Hypotheses/PolyMax/Scratch/Maxima/Sheets; R=$S/records
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $S/Stmt.lean
lake env lean -c $TMPDIR/chargemap.c $S/ChargeMap.lean
$L/leanc -O2 $TMPDIR/chargemap.c -o $TMPDIR/chargemap
```

and the same for `ChargeMapCheck` (`chargemapcheck`), `AxisFamily` (`axisfamily`) and `LimitCone`
(`limitcone`). In the commands below `cm` is `$TMPDIR/chargemap`, `cmc` is
`$TMPDIR/chargemapcheck`. The source commands are given in the reports (`./s1 ...` to `./s8 ...`
are modes of `cm`; `./v`, `./vb`, `./vc`, `./vd`, `./ve` are modes of `cmc`; `./ax` is
`axisfamily`, `./ya` is `limitcone`).

## Claims

Labels of the prover: Paper, Sketch, Float, Conjecture, Refuted. "Verdict" is that of
`reports/SheetsCheck.txt`. A Paper claim has no program of its own; the program listed is its
float check.

- **P1** (Paper; valid). η W = Y at an equilibrium off ab, tr H = W. Check: `cm id $R/BED 0 20000
  1` (column relErr(etaW=Y), 24 beds); `cmc ident M 2000 100 SEED` for M = 3, 1, 6 (seeds not
  recorded).
- **P2** (Paper; valid, a slip in det Hess r is immaterial). Hess_t P ≥ (3/P) g gᵀ on
  {η Y ≤ 0}. Check: `cm p2 300 1 3`, `cm p2 300 1 6`, `cm p2 300 1 1`; `cmc ident`.
- **P3, P4** (Paper; valid, "P4 feeds Rims.rim" is an overstatement). H ≤ 0 ⇒ α, β ≥ 0;
  D_x F = J^(-T) H, so the frontier of K is in {det DF = 0}. Check: `cmc ident`.
- **P5–P8** (Paper; the corollary is valid, the sentence on Y(a) = 0 is false by V1 and the crease
  remark unfounded). The closure of K is compact if Y(a), Y(b), Σ q_k η_k ≠ 0 and no site is on
  ab. Check: `cmc ident` (P5, P6).
- **P9** (Paper; valid). Kelvin moments; K = {λ_min(D) > tr D/3}. Check: `cmc ident`.
- **P10** (Paper; valid). Hyperbolic form with sech and csch. Check: `cmc ident`.
- **P11** (Paper; valid). One-sided: x ↦ (A, B) is injective on H-. No program.
- **P15** (Paper; valid, with two tacit conditions). K is the strict concavity set of P in u;
  K u-convex ⇒ F injective on K. Lean: `GradInjOnOfStrictConcave` in `Stmt.lean` (open).
- **E1** (Paper; valid, Lean compiles). Edge-weight form of Hess_u P and the criterion
  e2(E) > 0, E_b + E_c > 0 for K. Lean: `edge_form`, `triangle_form_pos` in `Stmt.lean`. Check:
  `cm edge 1 60 1`, `cm edge 3 60 2`, `cm edge 6 60 3`; `cmc ident`.
- **B1** (Paper; valid). On H- a one-sided P is a positive mixture of (λ·y)^(-1/2). Check:
  `cmc poisson 6 600 1`.
- **A1** (Paper; valid). Charges of PI' over the segment and outside the sphere on ab give at
  most one critical point in each half-plane. Lean: `ElevatedConcave` in `Stmt.lean` (open).
  Check: `cm off 2 3 30 35` (not rerun by the verifier).
- **A2** (Paper; valid, its last sentence an interpretation). The other points of PI' give
  functions concave in u nowhere. No program.
- **L1** (Paper; valid, a model only). A small charge on a quadratic background adds at most one
  maximum near it. Check: `cm loc 40000 1`; `cmc loc 20000 3000 1`.
- **S1, S2, S3** (Sketch; gap, as labelled). Kelvin inversion at b, minimum over circles,
  hierarchical charges. No program.
- **F1** (Float; corroborated on gadD_m3). On the 24 beds M = m, S = 2m + 1 and all maxima lie on
  the side opposite the big charge. `cm id $R/BED 0 20000 1` for each bed of `records/`
  (`gad*_m*.txt`, `m3c5.txt`, `m4c7.txt`, `m5c9b.txt`).
- **F2** (Float; not rerun). Scout files r1 to r6: (M+, M-) of the known double sheets, 4 of 6
  found. `cm ovc 260 260 7 $R/rnd_r1.txt $R/rnd_r2.txt $R/rnd_r3.txt $R/rnd_r4.txt
  $R/rnd_r5.txt $R/rnd_r6.txt`.
- **F3** (Float; not rerun). Two-site family: one-sided sheets 0/1/2 = 6/1594/0, one site each
  side 204/1394/2. `cm fam 0 160 110`, `cm fam 1 160 110`; the two hits are
  `$R/fam_two_hit1.txt`, `$R/fam_two_hit2.txt` (`cm id $R/fam_two_hit1.txt 0 20000 1`).
- **F4** (Float; corroborated by the verifier's C1 test). One-sided K is u-convex: 1 431 886
  pairs, no failure. `cm ucz 1 120 21`, `cm ucz 2 120 22`, `cm ucz 4 120 23`, `cm ucz 8 80 24`;
  coarse runs `cm ucx 0 1 60 1`, `cm ucx 1 2 80 2`, `cm ucx 1 3 80 3`.
- **F5** (Float; not rerun). K convex in (r_a^p, r_b^p) for p ≥ -1, not for p = -2, -3.
  `cm pcx 0 1 60 5`, `cm pcx 1 3 60 6`.
- **F6** (Float; not rerun). Two-sided m = 3: K u-convex in 28 of 30. `cm ucx 2 3 150 7`.
- **F7** (Float; not rerun). f is not unimodal on the geodesics of H-. `cm geo 1 1 40 1`,
  `cm geo 1 3 40 2`.
- **F8** (Float; not rerun, weak). Charges in PI': no double sheet. `cm off 0 2 100 31`,
  `cm off 1 2 100 33`, `cm off 0 3 100 32`, `cm off 1 3 100 34`.
- **F9** (Float). The runs of R2, R3.
- **C1** (Conjecture; no counterexample, 640 000 new pairs). One-sided: K convex in u, hence
  M ≤ 1. The runs of F4; `cmc c1 1 80 240 200 4000 1`, `cmc c1 2 80 240 200 4000 2`,
  `cmc c1 4 80 240 200 4000 3`.
- **C1'** (Conjecture; not rechecked). The same for positive charges anywhere in PI'. The runs
  of F8.
- **C2** (Conjecture; not rechecked). M_s ≤ m_s + 1 if m_(-s) ≥ 1. Evidence F1, F2, F3, L1.
- **C3** (Conjecture; attacked, not refuted). The maxima lie on one side of ab. Axis family:
  `axisfamily 3000000 1 2`, `axisfamily 4000000 2 3`, `axisfamily 4000000 3 4`,
  `axisfamily 4000000 4 5`. Point-symmetric family: `cmc psym 30 20 360`. Random rasters:
  `cmc c3 2 300 480 1 2`, `cmc c3 2 1500 300 5 2`, `cmc c3 3 1000 300 6 2`; refined
  `cmc c3f 3 700 200 300 6 2`, `cmc c3f 2 1500 200 300 5 2`; hill-climb
  `cmc c3opt 1 400 140 140 2`, `cmc c3opt 0 400 140 140 1`.
- **R1** (Refuted; the inference is sound, its input of 3 lobes on gadD_m2 not rechecked). The
  Rims route with Λ(n) ≤ 2m + 1. No program.
- **R2, R3** (Refuted; not rechecked). e·Hess_u P e and λ_max(Hess_u P) are not convex along
  u-segments. `cm mcx 0 1 300 1`, `cm mcx 1 3 300 2`.
- **R4** (Refuted; confirmed). K within a half-plane is not always u-convex: config #20 of
  `cm ucx 2 3 150 7`, kept as `$R/r4_counterexample.txt`; the verifier's
  `cmc r4 300 300 5000` has the configuration built in.
- **R5** (Refuted, paper argument; not rechecked). A local maximum in H- need not be the maximum
  over H-. No program.
- **R6** (Refuted; not rechecked). f is not unimodal on geodesics: the runs of F7.
- **R7** (Refuted; confirmed by hand). U = u(H-) is not convex. No program.
- **V1** (the verifier's claim, Paper). K misses a punctured disc at a, with no hypothesis on
  Y(a). Check: `limitcone 20000 S M` for M = 2, 3, 4 and S = 1, 2, 3; `cmc ya 300 1`;
  `cmc yam 2 1500 1`, `cmc yam 3 1500 2`, `cmc yam 5 1500 3`.

The modes `side` and `ovf` of `ChargeMap` back no claim.

## Smoke runs (this move)

Each kept program was checked with `lake env lean -DwarningAsError=true`, compiled, and run on a
short command (the machine was loaded; long runs were cut):

- `cm edge 1 60 1`: the first line of the source log `edge.txt`, character for character (E1).
- `cm id $R/gadD_m3.txt 0 20000 1`: the two summary lines of gadD_m3 in the source log
  `id_beds.txt`, character for character but the path: (m+,m-) = (1,2), M = 3, S = 7,
  (M+,M-) = (0,3) (F1, P1, P2).
- `cm ovc 260 260 7 $R/rnd_r1.txt`: m = 4, (m+,m-) = (2,2), two confirmed sheets,
  (M+,M-) = (2,0), as F2 says for r1.
- `cm id $R/fam_two_hit1.txt 0 20000 1`: M = 2, (M+,M-) = (0,2), as F3 says for the first hit.
- `cm ucz 1 3 21` gives the same output as the source binary `s7` (built with part `A`, not
  `A2`); a weak test, the three configurations have no cell of K.
- `cmc poisson 6 600 1`: the source log `poisson.txt`, character for character (B1).
- `cmc ident 3 200 10 1` gives the same output as the source binary `ve`.
- `cmc r4 300 300 5000`: 16 765 points of K in H+, 413 of 5000 u-midpoints inside U and
  outside K, as the verifier reports for R4.
- `limitcone 20000 1 2`: limiting cone nonempty in 0 of 20 000 configurations (V1), the same
  output as the source binary `ya`.
- `axisfamily 300000 1 2` (cut from 3 000 000): 97 566 positive solutions, none with maxima on
  both sides (C3), the same output as the source binary `ax`.

## Left behind

- Programs: `S1.lean` to `S7.lean` and the parts `A.lean`, `B.lean`, `Main1.lean` to
  `Main8.lean`: superseded by `ChargeMap.lean` (same code, `A2` and `B0` the last versions, one
  `main` for all modes); `S8.lean`, `Lib.lean`, `B0.lean`, `C.lean` to `I.lean`, `A2.lean` are in
  `ChargeMap.lean`. `build.sh` (concatenation script). The verifier's copy of `Stmt.lean`
  (identical to the prover's) and `stmt.out`. The verifier's `ya.txt`, `ya2.txt`, `sci.txt`,
  `ucx.txt`, `ref.txt`, `opt.txt`, `psym.txt` are code fragments of `V.lean`, not outputs.
- Binaries and C files (`s1`–`s8`, `S*.c`, `v`, `vb`–`ve`, `V*.c`, `ax`, `Ax.c`, `ya`, `Ya.c`).
- Output logs, all reproducible by the commands above: prover `edge.txt`, `fam_one.txt`,
  `fam_two.txt`, `geo.txt`, `id_beds.txt`, `loc.txt`, `mcx.txt`, `off_k*.txt`, `p2.txt`,
  `pcx.txt`, `side_*.txt`, `ucx_one.txt`, `ucx_two.txt`, `ucz_m*.txt`; verifier `c1_m*.txt`,
  `c3_*.txt`, `c3f_*.txt`, `c3opt_*.txt`, `loc.txt`, `poisson.txt`. The
  configurations in `ucx_two.txt` and `fam_two.txt` are kept as records.
