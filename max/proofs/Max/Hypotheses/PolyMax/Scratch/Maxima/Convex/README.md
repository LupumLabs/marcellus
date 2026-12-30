# Convexity of K: round two of the attack on M ≤ m

Fifteenth session (19 December 2026), round two. The conjecture (U) of round one (`../Flow/`:
the one-sided crest region K is convex in the chart u = (1/r_a, 1/r_b), which with `Cap.lean`
gives M ≤ 1) is FALSE already for m = 1: two exact certificates, checked in Lean. What replaces
it: closed forms of K in the cotangent coordinates of the triangle (a, b, x) (Theorems A to E),
convexity of K in the angle chart for one charge, the weaker conjectures (U1) and (GK) that
still imply T1, a no-go lemma for sum-stable linear conditions, and the frontier calculus of the
u-chart (cusps, turning). The Lean files are proofs; every program is a Lean `Float` program
whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.6uwah8D8`: the prover. `REPORT.txt` (now
  `reports/Convex.txt`); `lean/CexU.lean`, `lean/CexField.lean`, `lean/Ident.lean` (now
  `CexU.lean`, `CexField.lean`, `Ident.lean`); Float programs built by `build.sh` from parts:
  `Jet.lean` (4-jets in two variables), `Lib.lean` (P in the u-chart and its jet), `Fast.lean`
  (planar membership test, frontier tracing, p_-, p_+), `ScanLib.lean`, `GkLib.lean`,
  `SumLib.lean`, `CuspLib.lean` and one `XMain.lean` per program, concatenated into `X.lean`;
  output logs `m1_24.txt`, `sum_runs.txt`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.7QrDMqtq`: the checker. `REPORT.txt` (now
  `reports/ConvexCheck.txt`); `lean/FieldDeriv.lean` (now `FieldDeriv.lean`) and copies of the
  prover's three Lean files with their outputs; Float programs built by `build.sh` from the parts
  `VLib.lean` (the raw method: planar Hessian by the chain rule, rays uniform in the angle chart),
  `VLibN.lean` (the corrected method: rays spread evenly, whitened polygons), `ALib.lean`,
  `ALibN.lean`, `ALibM.lean` (one lobe), `GenLib.lean` (generators) and the mains `V1Main.lean`
  ... `V11Main.lean`, concatenated into `V1.lean` ... `V11.lean`; output logs.
- No program reads a file: configurations are on the command line, generated from a seed or
  hard-coded. `records/` holds the counterexamples and extreme cases transcribed from the reports
  and the seven small logs that are the only record of a claim.

## Files

Lean proofs (namespace `Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.<File>`; axioms of every
theorem: propext, Classical.choice, Quot.sound):

- `CexU.lean` (prover, `lean/CexU.lean`): certificate 1, `g_lt`, `lt_g`, `mid`, `cex`.
- `CexField.lean` (prover, `lean/CexField.lean`): certificate 2, `cexField`, `cexField_closed`,
  `mdet_eq`, `midField`.
- `FieldDeriv.lean` (checker, `lean/FieldDeriv.lean`): the derivatives of the functions of
  `CexField`, `d_fe_a`, `d_fe_b`, `d_fea_a`, `d_fea_b`, `d_feb_a`, `d_feb_b` (and `dInv2`,
  `dInv3`).
- `Ident.lean` (prover, `lean/Ident.lean`): `sum_tau_z`, `e2_single`, `e2_sum`, `pair_x`,
  `heron_mixed`, `tau_tau`, `centre_shape`.

Statements and proofs unchanged; `#print axioms` dropped, long lines wrapped (in `FieldDeriv` the
macro `dfin` is written one alternative per line). `FieldDeriv.lean` repeated the seven
definitions of `CexField.lean` character for character; it now imports `CexField` and opens its
namespace instead, so its derivatives are those of the certificate's very functions. With the
default build `CexField` is compiled first; to check `FieldDeriv.lean` alone, `CexField` must
have been built.

Programs (each self-contained: the concatenation `X.lean` the binary was built from, unchanged but
for the namespace, the name `run` for the old `main`, a top-level `main` that calls it and wrapped
lines; none imports anything):

| file | binary | built from | role |
| --- | --- | --- | --- |
| `Ang.lean` | `ang` | Jet, Lib, Fast, ScanLib, AngMain | min cot A_k on frontiers, D_B |
| `Cert.lean` | `cert` | Jet, Lib, Fast, CertMain | numbers of certificate 1 |
| `Cex.lean` | `cex` | Jet, Lib, Fast, CexMain | one u-chord in detail |
| `Check.lean` | `check` | Jet, Lib, CheckMain | (C2), (C3), (N1) |
| `Chord.lean` | `chord` | Jet, Lib, Fast, ChordMain | chord test of (U), one charge |
| `Cusp1.lean` | `cusp1` | Jet, Lib, Fast, ScanLib, CuspLib, Cusp1Main | cusps, curvature |
| `Field.lean` | `field` | FieldMain | criterion of the uniform field |
| `Gen.lean` | `gen` | Jet, Lib, Fast, GenMain | random lobes, p_-, p_+ |
| `Gk1.lean` | `gk1` | Jet, Lib, Fast, ScanLib, GkLib, Gk1Main | (U), (U1), (GK), one charge |
| `Lim.lean` | `lim` | Jet, Lib, Fast, ScanLib, LimMain | charges (1 - c h, -h) |
| `M1.lean` | `m1` | Jet, Lib, M1Main | grid of shapes B, (C1) against jets |
| `Mc.lean` | `mc` | Jet, McMain | (N3) |
| `Scan.lean` | `scan` | Jet, Lib, Fast, ScanLib, ScanMain | grid of single charges |
| `Sum.lean` | `sum` | Jet, Lib, Fast, ScanLib, GkLib, SumLib, SumMain | sums |
| `V1.lean` | `v1` | VLib, V1Main | Theorems A, B, E, (C1)-(C3) |
| `V2.lean` | `v2` | VLib, ALib, V2Main | certificates, lobes (raw) |
| `V2n.lean` | `v2n` | VLibN, ALibN, V2Main | certificates, lobes (corrected) |
| `V3b.lean` | `v3b` | VLib, V3bMain | sums, global rasters |
| `V4.lean` | `v4` | VLib, V4Main | (N1), (N3) |
| `V5n.lean` | `v5n` | VLibN, ALibN, V5Main | one configuration, p_-, p_+ |
| `V5r.lean` | `v5r` | VLib, ALib, GenLib, V5rMain | frontier data of sums (raw) |
| `V5m.lean` | `v5m` | VLibN, ALibM, GenLib, V5mMain | frontier data of sums (corrected) |
| `V7.lean` | `v7` | VLib, V7Main | search for a failure of (U1) (raw) |
| `V7b.lean` | `v7b` | VLibN, V7bMain | the same (corrected), and `fam` |
| `V8.lean` | `v8` | VLib, V8Main | worst (GK) pairs |
| `V9.lean` | `v9` | VLibN, ALibN, GenLib, V9Main | hill climb, angle chart |
| `V10.lean` | `v10` | VLibN, V10Main | pocket analysis, one lobe |
| `V11.lean` | `v11` | VLibN, V11Main | the scan `near` redone |

The parts are those found in each concatenation (the prover's report lists `Fast` and `ScanLib`
in some builds that do not contain them). Raw and corrected versions are both kept where the
claims cite outputs of both: the raw method (`VLib`) is the evidence of the artefacts the checker
reports (2 or 4 cusps, reflex vertices of order 1e-7, (U1) "failures" of order 1e-6), and the
grid and hill-climb numbers of (U1) come from `v7`, which `v7b` does not reproduce.

Records (`records/`):

- `cex_u.txt`: certificate 1, the charge q = 1 at (1, -1/10) (rows, transcribed).
- `cex_field.txt`: certificate 2, the approximant q = h² at (0, -h), h = 10^5 of `v2 cert`.
- `extremes.txt` (`CFG` lines): the charge of sup p_- (1, -1e-4), the birth of the (U1) pocket
  (1.000268, -1e-4), the worst (GK) pair (-0.999717, -0.000107), and cfg 17 of
  `sum 1 60 2 360 0 48` (4 cusps at 360 rays, 3 at 2880).
- Logs of the checker, each under 4 kB and the only record of its claim (the command lacks a
  seed or parameters, or the lines were extracted by hand), trailing spaces stripped:
  `k_climb1.txt`, `k_climb2.txt` (the two hill climbs of `v7 climb`), `c_m2.txt`, `c_m3.txt`
  (`v9`, 13 starts), `prange_out.txt` (lines extracted from `v2n lobe ... 1440 ...`),
  `recheck_cusps.txt` (`v5n` at 1440 rays on ten configurations of `sum_runs.txt`),
  `g_near.txt` (`v7 near`, parameters not recorded: the artefact R > 0 of item 5 of section 4
  of the checker report).

Reports: `reports/Convex.txt` (prover), `reports/ConvexCheck.txt` (checker), verbatim (neither
had trailing spaces; long lines kept as written). Paths in the reports name the source
directories.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
C=Max/Hypotheses/PolyMax/Scratch/Maxima/Convex; B=$TMPDIR/convex; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $C/CexU.lean
lake env lean -c $B/v2.c $C/V2.lean && $L/leanc -O2 $B/v2.c -o $B/v2
```

and the same for every program with the binary name of the table. In the commands below a binary
`x` is `$B/x`; the reports' `./x ...` are the same commands. Arguments in millionths (`chord`,
`cusp1`, `gk1`, `lim`) or hundredths (`scan`) are as in the reports.

## Claims

Labels of the prover: Paper, Sketch, Lean, Float, Conjecture, Refuted. Ids are the checker's
(section 3 of `reports/ConvexCheck.txt`), followed by its verdict. A Paper claim has no program of
its own; the programs listed are float checks.

- **U-refuted-finite** (Refuted; Lean + Float; VALID). (U) is false for m = 1, certificate 1:
  charge q = 1 at (1, -1/10), u₁, u₂ in K, their midpoint not (via the closed form (C1)).
  `CexU.lean` (`cex`); record `$C/records/cex_u.txt`. Float, independent of (C1): `cert`;
  `chord 1000000 100000 720 999500` (5531 of 172080 chords, worst g/(9/2) 1.000322) and the other
  charges of section 5; `cusp1 1000000 100000 720` (3 cusps, negative curvature on 35 of 720
  points); `gk1 1000000 100000 240 8 1 999000` ((U) fails on 150 of 57360 pairs);
  `scan 9 8 180 0 400 -200 50`; `lim 1000 360`; `m1 24 240 360 1` (69 of 253 shapes B). Check:
  `v2 cert` (chain rule, the same digits); `v2 lobe 1.0 0.1 720 16 1 1.0` (16 reflex vertices in
  the u-chart).
- **U-refuted-field** (Refuted; Lean; VALID, with remark (a)). Certificate 2, the uniform field
  P = -η: `CexField.lean` (`cexField`, `cexField_closed`, `mdet_eq`) and the checker's
  `FieldDeriv.lean` (the hand-written derivatives are the derivatives). Float search:
  `field 0.875 0.7583333333 0.7583333333 0.875`. Check: `v2 cert` (for q = h² at (0, -h) the
  three signs need h of order 10^3: yes at h = 4000, 10^5, no at 40, 400; record
  `$C/records/cex_field.txt`); `v2 lobe 0.0 40.0 720 16 1 1.0` (a different witness at h = 40).
- **A-distance** (Theorem A, Paper; VALID). |x - p|² = η h e₂(x + y). Check: `v1 400000 3`.
- **B-hessian** (Theorem B, Paper; VALID). The Hessian of any one-sided coplanar configuration,
  (2.1), (2.2), (2.3). `Ident.lean` (`sum_tau_z`, `heron_mixed`, `e2_sum`, `pair_x`). Float:
  `m1 8 120 90 1` (0 mismatches of 8526). Check: `v1 400000 3` (6.0e-11; 0 sign mismatches).
- **C1-closed-form** ((C1), Paper; VALID). K = {g < 9/2} for one charge. `Ident.lean`
  (`e2_single`). Check: `v1 400000 3`.
- **C2-C3-hyperbolic-centre** ((C2), (C3), Paper; VALID). g = 4 cosh² d(x, c(x)), the centre
  (π - B)/2. `Ident.lean` (`tau_tau`, `centre_shape`). Float: `check 200000 1` (min g 4.000019);
  `m1 24 240 360 1` (grid minimiser, g/(9/2) = 0.888889). Check: `v1 400000 3`.
- **C4-angle-bound** ((C4), Paper; VALID). cot A_k > -1/(2√2) on K for one charge. Float:
  `ang 1 60 2 240 1`, `ang 1 60 3 240 4` (min -0.3520). Check: `v2 rand 200 1 240 8 1 0`,
  `v2n rand 150 2 240 8 1 1`, `v2n rand 150 3 240 8 1 2`, `v5m 1 200 44 4 720` (min -0.343705,
  -0.353524, -0.353471, -0.353537); for sums the bound fails: the `v3b` runs of U1-conjecture.
- **D-angle-convex** (Theorem D, Paper; VALID). One charge: K convex in the angle chart. Check:
  0 reflex vertices in the angle chart in the `v2 rand`, `v2n rand`, `v5m` runs above.
- **E-charge-map** (Theorem E, Paper; VALID). F = (γ₁, γ₂) in shape variables. Check:
  `v1 400000 3` (3.5e-11).
- **P8-U1-implies-T1** (Proposition 8, Paper; VALID). (U) ⇒ (U1) ⇒ (GK) ⇒ T1. No program.
- **L6-chart-exponent** (Lemma 6, Paper formula, Float data; VALID). Convexity in the chart
  (r_a^p, r_b^p) for p in [p_-, p_+]. Float: `gen`, `scan`, `lim`, `sum` (section 6). Check:
  `v2 lobe 1.0 0.1 720 16 1 1.0` (p_- = -0.7845, p_+ = 21.6); `v5n 1440 NT STRIDE 0 px h q`
  on the configurations of `$C/records/recheck_cusps.txt` (p_+ = 27.18, 18.30, 19.80).
- **p-range** (Float, and the Conjecture "K convex in the log chart"; VALID (Float)). sup p_- ≈
  -3/4, inf p_+ ≈ 18.3. Float: `lim 1000 360` (-0.7504). Check: `v2n lobe PX H 1440 NT STRIDE
  1.0` for the charges of `$C/records/prange_out.txt` (-0.75008 at (1, -1e-4); record
  `$C/records/extremes.txt`).
- **L7-cusp-count** (Section 7, Paper, (7e) Sketch; GAP: Lemma 7 needs K inside C, and the
  index remark is a sketch; right for m = 1). Float: `cusp1 1000000 100000 720` (Lam > 0, S > 0
  at the 3 cusps). Check: tangent rotation 2π, kernel rotation -π, 3 cusps in the `v2 rand`,
  `v2n rand`, `v5m` runs.
- **N-no-linear-condition** (Lemma N, Paper; VALID). (N1) refuted: `check 200000 1`
  (d⁴P/du_b⁴ = -3015.5); check `v4 n1` (limits -3612.8, -7324.2). (N2): Paper, no program.
- **N3-matrix-concavity** (Refuted, Float; VALID). `mc 400000 1 1`, `mc 100000 2 0`. Check:
  `v4 n3 400000 7`.
- **N4-inclusions** (Refuted, Float; VALID). `ang 2 80 5 240 4`, `ang 3 80 8 240 1`,
  `ang 5 60 9 240 1`. Check: the `v3b` runs below (K points outside D_B of a charge).
- **U1-conjecture** (Conjecture, Float; UNCHECKED, not refuted; remark (c): sup R ≈ -5.8e-3).
  Float: `gk1 1000000 100000 240 8 1 999000` (0 failures); `cex 1 -0.1 0.449204 0.293747
  0.584990 0.334461`; the nine `sum` runs of section 9 (`sum 1 60 2 360 0 48`,
  `sum 1 60 3 360 4 48`, `sum 2 60 4 360 0 48`, `sum 2 60 5 360 4 48`, `sum 2 60 6 360 5 48`,
  `sum 3 60 7 360 0 48`, `sum 3 60 8 360 5 48`, `sum 5 40 9 360 0 48`, `sum 5 40 10 360 1 48`).
  Check: m = 1: `v2 rand 200 1 240 8 1 0`, `v2n rand 150 2 240 8 1 1`, `v2n rand 150 3 240 8 1
  2`; `v7 grid 40 240 8`; the hill climbs `$C/records/k_climb1.txt`, `k_climb2.txt` (`v7 climb`,
  ITER and SEED not recorded); `v7b fam` and `v7b fam 0.0001 2.1 2.6 26` (pocket for c >=
  -2.68, R = -5.9e-3; record `$C/records/extremes.txt`); `v11 6 7 180 6`; `v10 PX H N NT` on
  the lobes `v7 near` flagged (`$C/records/g_near.txt`, an artefact of the raw method). Sums
  (2800 configurations, 6 749 149 chords): `v3b 2 400 11 0`, `v3b 3 400 12 0`,
  `v3b 3 400 13 2`, `v3b 2 300 14 3`, `v3b 2 400 21 4`, `v3b 3 400 22 4`, `v3b 4 300 23 4`,
  `v3b 5 200 24 1` (the first three were run with the checker's earlier `v3`, which lacked the
  rounding guard of (GK): here the configuration counts are the same, the numbers of pairs a few
  fewer and the (GK) maxima may differ).
- **GK-conjecture** (Conjecture, Float; UNCHECKED, not refuted). The same runs. The rounding
  trap: `v8 -0.999717 0.000107 240` (the integral of (1 - s) P'' is -8.2e-19).
- **angle-convex-sums** (Conjecture, Float; UNCHECKED, not refuted). K convex in the angle chart
  for sums. Float: the `sum` runs (0 lobes angle-nonconvex). Check: the `v3b` runs (0 chords
  leave K in the angle or log chart); `v5m` (1535 lobes of sums, 0 reflex vertices); `v9`, records
  `$C/records/c_m2.txt`, `c_m3.txt` (objective down to 0.34, never negative; ITER, SEED, N, MODE
  not recorded).
- **rim-data-sums** (Section 9, Float; VALID (Float), with a correction: remark (b)). Turns,
  Lam > 0, S > 0, 3 cusps on every lobe of a sum. Float: the `sum` runs;
  `cusp1 -2901717 1330487 2880` (3 cusps where `sum` saw 4). Check, corrected method:
  `v5m 2 300 31 0 720`, `v5m 3 300 32 4 720`, `v5m 4 200 34 4 720`, `v5m 5 200 33 1 720` (the
  checker's `rn_*.txt`, made with its `v5rn`: the same lines without the field `cuspTurn`) and
  `v5m 1 200 44 4 720`, `v5m 2 200 41 0 720`, `v5m 3 200 42 4 720`, `v5m 5 150 43 1 720` (its
  `m_*.txt`): 3 cusps in all 1735 lobes; `$C/records/recheck_cusps.txt` (`v5n` at 1440 rays).
  The artefact, raw method: `v5r 2 150 31 0 720`, `v5r 3 150 32 4 720`, `v5r 5 100 33 1 720`
  (the checker's `r_*.txt`: 2 or 4 cusps in 8/150, 36/150, 1/98 lobes).
- **lean-identities** (Lean; VALID). `Ident.lean`, see B-hessian, C1, C2-C3.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`. Every program was compiled,
and its output compared with that of the source binary on the same short command (identical in
all 34 cases): `ang 1 4 2 120 1`, `cert`, `cex 1 -0.1 0.449204 0.293747 0.584990 0.334461`,
`check 2000 1`, `chord 1000000 100000 120 999500`, `cusp1 1000000 100000 180`,
`field 0.875 0.7583333333 0.7583333333 0.875`, `gen 1 4 1 120 0`,
`gk1 1000000 100000 60 8 1 999000`, `lim 1000 90`, `m1 4 30 60 1`, `mc 4000 1 1`,
`scan 2 2 90 0 400 -200 50`, `sum 1 3 2 120 0 8`, `v1 4000 3`, `v2 cert`,
`v2 lobe 1.0 0.1 120 4 1 1.0`, `v2 rand 3 1 120 4 1 0` (the same three for `v2n`),
`v3b 2 3 11 0`, `v4 n1`, `v4 n3 4000 7`, `v5n 240 4 1 0 1.0 0.1 1.0`, `v5r 2 4 31 0 240`,
`v5m 2 4 31 0 240`, `v7 grid 8 120 4`, `v7 climb 1.242966 0.176525 120 4 3 1`,
`v7b fam 0.0001 -2.8 -2.3 3 120 4`, `v8 -0.999717 0.000107 60`, `v9 2 1 3 1 120 0`,
`v10 1.0 0.1 120 4`, `v11 2 2 90 4`.

The programs are fast, so these report commands were also run in full with the new binaries:
identical to the source logs: `v1 400000 3` (`v1_out.txt`), `v4 n1` and `v4 n3 400000 7`
(`n_out.txt`), `v2 cert` (`cert_out.txt`), `v2 rand 200 1 240 8 1 0` (`rand_m0.txt`),
`v2n rand 150 2 240 8 1 1` (`randn_m1.txt`), `v5m 1 200 44 4 720` (`m_m1_mode4.txt`),
`v5m 5 200 33 1 720` (`rn_m5_mode1.txt`, once the new field is removed), `v5r 5 100 33 1 720`
(`r_m5_mode1.txt`), `v3b 5 200 24 1` (`t_m5_mode1.txt`), `v7b fam` and
`v7b fam 0.0001 2.1 2.6 26` (`fam_neg.txt`, `fam_pos.txt`), `v11 6 7 180 6`
(`g_near_stable_small.txt`), `sum 1 60 2 360 0 48` (its block of `sum_runs.txt`), the first
configuration of `recheck_cusps.txt` with `v5n 1440 8 1 0 -2.901717 1.330487 1.139494`, and
`v2n lobe 1.0 0.0001 1440 2 40 1.0` (p_- and p_+ of the first line of `prange_out.txt`); with
the numbers of the reports: `cert`, `chord 1000000 100000 720 999500`,
`gk1 1000000 100000 240 8 1 999000`, `cusp1 1000000 100000 720`, `m1 8 120 90 1`,
`check 200000 1`, `mc 400000 1 1`, `v2 lobe 1.0 0.1 720 16 1 1.0`, `v8 -0.999717 0.000107 240`.

## Left behind

- The prover's parts `Jet.lean`, `Lib.lean`, `Fast.lean`, `ScanLib.lean`, `GkLib.lean`,
  `SumLib.lean`, `CuspLib.lean`, the `XMain.lean` files and `build.sh`, and the checker's parts
  `VLib.lean`, `VLibN.lean`, `ALib.lean`, `ALibN.lean`, `ALibM.lean`, `GenLib.lean`, the mains
  and `build.sh`: inlined into the programs.
- The checker's earlier programs: `V3.lean` (superseded by `V3b`, see U1-conjecture), `V5.lean`
  (`V5Main` on the raw library, cited by no claim), `V5rn.lean` (superseded by `V5m`, which prints
  the same plus one field).
- The checker's copies of `CexU.lean`, `CexField.lean`, `Ident.lean` (identical to the prover's)
  and the `.out` files (`#print axioms` outputs; the axioms are listed above).
- The binaries and `.c` files of both directories.
- Logs not copied (each is reproduced by the command of its claim, and its counts are in the
  reports): the prover's `m1_24.txt` (40 kB, `m1 24 240 360 1`) and `sum_runs.txt` (the nine
  `sum` commands, written in it); the checker's `v1_out.txt`, `cert_out.txt`, `n_out.txt`,
  `rand_m0.txt`, `randn_m1.txt`, `randn_m2.txt`, `rand_m1.txt` and its identical copy
  `rand_m1_old_with_rounding_GK.txt` (the (GK) false alarms of section 4 of the checker report),
  `rand_m2.txt` (empty), `s_*.txt`, `t_*.txt`, `r_*.txt`, `rn_*.txt`, `m_*.txt`, `g_grid.txt`,
  `g_near_stable.txt`, `g_near_stable_small.txt`, `fam_neg.txt`, `fam_pos.txt` and
  the `*_done.txt` markers.
