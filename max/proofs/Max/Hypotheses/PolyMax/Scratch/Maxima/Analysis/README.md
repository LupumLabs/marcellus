# M ≤ m, round one, angle "analysis": moment identity, conformal criterion, far side

Fifteenth session (19 December 2026), round one of the attack on M ≤ m (local maxima of the
potential of coplanar charges in their plane, two of them negative). Two agents worked in
external scratch directories:

- `/Volumes/helio-clytie/scratch/max/tmp/max.ivxhYXmf`: the prover, angle "analysis, induction
  and inversion". Its report is `reports/Analysis.txt`: Paper results P1–P10, sketches S1–S3,
  the far-side conjecture T1 and its Float evidence (T1+, GK, RIM-far, H1), refutations R1–R10,
  a route to M ≤ m and Lean-ready statements L1–L8.
- `/Volumes/helio-clytie/scratch/max/tmp/max.ppAZeYjO`: its verifier. Its report is
  `reports/AnalysisCheck.txt`: verdicts on every claim, defects D1–D3, Lemmas A and B, three
  attacks A1–A3 on T1, the beds, and a note on Float literals in Lean 4.31.

Paths in the reports name those directories and the old file names; the table below says where
each program and record now lives. All numerical statements are evidence only. Nothing here is
proved in Lean.

The reports are copied with trailing spaces stripped and, to keep lines within 100 columns,
every longer line broken at a space (each continuation keeps the indentation of its line) and
the rules of `=` cut from 101 to 100 characters. No word is changed.

## Programs

Each program is one self-contained file (the agents built them by concatenating library parts;
the parts are inlined unchanged, only reflowed to 100 columns). Its module docstring gives the
arguments and what it prints.

| file | old name | built from | author |
|---|---|---|---|
| `FarSideRaster.lean` | `T1.lean`, `t1` | Lib, RastLib, T1Main | prover |
| `FarSidePlanted.lean` | `T1b.lean`, `t1b` | Lib, RastLib, T1bMain | prover |
| `LobeConvexity.lean` | `E4.lean`, `e4` | Lib, RastLib, E4Main | prover |
| `ConcaveIntervals.lean` | `E5.lean`, `e5` | Lib, RastLib, E5Main | prover |
| `HessianConvexity.lean` | `E6.lean`, `e6` | Lib, RastLib, E5Lib, E6Main | prover |
| `MaxPairSearch.lean` | `E7.lean`, `e7` | Lib, RastLib, E7Main | prover |
| `Sides.lean` | `Side.lean`, `side` | Lib, RastLib, SideMain | prover |
| `Laguerre.lean` | `X1.lean`, `x1` | Lib, X1Main | prover |
| `ChartHessian.lean` | `X2.lean`, `x2` | Lib, RastLib, E5Lib, X2Main | prover |
| `WallSources.lean` | `Wall.lean`, `wall` | Lib, WallMain | prover |
| `WallSupport.lean` | `Wall2.lean`, `wall2` | Lib, Wall2Main | prover |
| `FrontierLoop.lean` | `Bd.lean`, `bd` | Lib, BdMain | prover |
| `FoldPolynomials.lean` | `Bd2.lean`, `bd2` | Lib, BdHead, Bd2Part, Bd2Main | prover |
| `XiDegree.lean` | `Xi2.lean`, `xi2` | Lib, BdHead, XiHead, Xi2Main | prover |
| `BedLobes.lean` | `BdFile.lean`, `bdfile` | Lib, BdHead, Bd2Part, XiHead, BdFileMain | prover |
| `IdentityCheck.lean` | `V.lean`, `v` | one file | verifier |
| `LaguerreWallCheck.lean` | `V2.lean`, `v2` | one file | verifier |
| `SymmetricSearch.lean` | `Sym2.lean`, `sym2` | SymLib, SymMain | verifier |
| `MonkeyChain.lean` | `Monkey.lean`, `monkey` | SymLib, MonkeyMain | verifier |
| `MonkeyRandom.lean` | `Monkey2.lean`, `monkey2` | SymLib, MonkeyHead, Monkey2Main | verifier |
| `ConvexityCheck.lean` | `KC.lean`, `kc` | SymLib, KCMain | verifier |

The verifier's census commands use the census of the scouts, now
`Max/Hypotheses/PolyMax/Scratch/Census/Census.lean` (binary `census` below).

Build, from `proofs/`, each binary under `$TMPDIR` (never in the tree):

```
export TMPDIR=/Volumes/helio-clytie/scratch/max/tmp
D=Max/Hypotheses/PolyMax/Scratch/Maxima/Analysis
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -c $TMPDIR/FarSideRaster.c $D/FarSideRaster.lean
$L/leanc -O2 $TMPDIR/FarSideRaster.c -o $TMPDIR/farSideRaster
```

and the same for the others; the binary of `X.lean` is called `x` with a lower-case first
letter (`farSideRaster`, `wallSupport`, ...). The commands below are run from `proofs/` with `D`
as above.

## Records

In `records/`, plain text, trailing spaces stripped:

- `gadB_m2.txt`: the scouts' bed gadB_m2 (rows `x y z q`, a = (-1,0), b = (1,0) first; one
  large far charge, one small near charge), from `max.Img9lYq6/gadB_m2.txt`.
- `gadB_scaled_1.txt` … `gadB_scaled_5.txt`: gadB_m2 with the small charge times 10^K, K = 1..5
  (prover).
- `gadD_m2.txt`, `gadD_m3.txt`: the scouts' beds with M₊ = m₊ + 1 (from `max.Img9lYq6`), read
  by the verifier's censuses.

No output log is kept. Five one-line logs of the prover were the only record of the seed and
size of a run that the report quotes without its command (T1, m = 5 and part of m = 3, 4); their
seeds and sizes are written into the commands of T1 below, and their results are in the report.

## Claims

Label as in the prover's report; verdict from the verifier's report (sections 1 and 2). "No
program" means the evidence is the written proof alone.

### Paper results (prover, section 2)

- **P1**, Paper. Moment identity y W + f_y = m(x); at a maximum in H+ some positive charge lies
  strictly below ab; none below means no maximum in H+. Verdict: valid (non-collinearity must be
  in the statement; `Count.apart` covers slightly less). Program: `IdentityCheck` (line P1).
  `$TMPDIR/identityCheck 40 400 1 0` and `$TMPDIR/identityCheck 40 400 2 1`.
- **P2**, Paper. In the s-chart s = (r_a², r_b²), P^-2 is concave for far-side positives;
  Hess_s P ≥ 0 wherever m ≤ 0. Verdict: valid. Programs: `ChartHessian`,
  `$TMPDIR/chartHessian 3 40 1 3000 2` and `$TMPDIR/chartHessian 3 40 2 3000 0`;
  `IdentityCheck` (lines P2), commands as for P1.
- **P3**, Paper. Hyperbolic form of the potential (far charges sech(d/2), near charges
  csch(d/2)) and the representation of a far-side P by wall sources; Stewart form (*).
  Verdict: valid (positives on ab are omitted from the displayed sum). Programs:
  `IdentityCheck` (line P3); `LaguerreWallCheck` (wall integral, (*)),
  `$TMPDIR/laguerreWallCheck 3000 1`.
- **P4**, Paper. Conformal criterion for a maximum (images θ_j of the mirror points in the unit
  disc). Verdict: valid (needs h ≥ 0, given by `Twin.plane_pos`). Program: `IdentityCheck`
  (line P4).
- **P5**, Paper. Wall sources over the ideal triangle Δ: at most one strict local maximum; a
  single source inside Δ has K = H+, outside or on ∂Δ K is empty. Verdict: valid. Programs:
  `WallSources`, `$TMPDIR/wallSources 2 40 5 200 10000 2` and
  `$TMPDIR/wallSources 1 30 1 240 10000 0`; `LaguerreWallCheck` (line P5 single source).
- **P6**, Paper. (GK) ⇒ (Mon) with ≤, strict (Mon) ⇒ F injective on K. Verdict: valid as
  stated; its later use "(GK) implies T1" is gap D1, repaired by Lemma A. No program.
- **P7**, Paper. Laguerre rule for Σ c_j (t + a_j)^(-s) and its corollary on arcs orthogonal to
  the plane. Verdict: valid; the remark on limits (bound 5 on a geodesic through two maxima) is
  gap D3. Programs: `Laguerre`, `$TMPDIR/laguerre 5 20000 1` and `$TMPDIR/laguerre 8 20000 2`
  (the verifier stopped these after ten minutes); `LaguerreWallCheck` (lines P7).
- **P8**, Paper. Bipolar rectangles: D_λ F = 2 diag(s^(3/2)) M diag(s) with M > 0 on K, so F is
  injective on rectangles in K (Gale–Nikaido). Verdict: valid ("F5" should be F4). Program:
  `IdentityCheck` (line P8).
- **P9**, Paper. Radial inequality (E - 1)(E - 3) P ≥ 0 where m ≤ 0. Verdict: valid (the
  verifier redid the general case). Programs: `ChartHessian` (C2), commands as for P2;
  `IdentityCheck` (line P9).
- **P10**, Paper. Slot symmetry: inversions centred on ab permute (α, β, h). Verdict: valid
  for nondegenerate maxima (an inversion keeps each half-plane). Program: `IdentityCheck`
  (line P10).

### Sketches (prover, section 3)

- **S1**, Sketch. Two Morse relations (A), (B) for Q > 0. Verdict: gap in the derivation, but
  (A), (B) are equivalent to F3 (Lemma B). Program: the census of gadD_m3 under Lemma B.
- **S2**, Sketch. V_* = P_* - N with P_* convex in (ξ, σ). No verdict. No program.
- **S3**, Sketch. m = 1 by Kelvin inversion at the positive site; not completed. No verdict. No
  program.

### Conjectures and Float evidence (prover, section 4)

- **T1**, Conjecture + Float. Far-side theorem: if every positive charge lies in one closed
  half-plane of ab, then M ≤ 1. Verdict: unchecked, not refuted; 2148 of the 8000 raster
  configurations have no point of K. Programs: `FarSideRaster`,
  `$TMPDIR/farSideRaster 2 1500 2 200 240 0`, `... 2 1500 3 200 240 1`,
  `... 3 1500 4 200 240 0`, `... 3 1500 5 200 240 1`, and for m = 5
  `$TMPDIR/farSideRaster 5 1000 6 200 240 0` and `... 5 1000 7 200 240 1` (seeds 6, 7 and
  1000 configurations from the logs `t1_m5_mode0.txt`, `t1_m5_mode1.txt`; N = 200 and P = 240
  are assumed from the other runs, neither the report nor the logs give them);
  `FarSidePlanted`, `$TMPDIR/farSidePlanted 2 1500 20 4000 0 2500`,
  `... 2 1500 21 4000 1 2500`, `... 3 1500 30 4000 0 2500`, and with seeds and sizes from the
  logs `t1b_m3_y1.txt`, `t1b_m4_y0.txt`, `t1b_m4_y1.txt`: `... 3 1500 31 4000 1 2500`,
  `... 4 1500 40 4000 0 2500`, `... 4 1500 41 4000 1 2500` (NPLANT and STARTS assumed as in
  the other runs).
- **T1+**, Conjecture + Float. K is convex in the u-chart and in the s-chart for planar
  far-side configurations. Verdict: Float confirmed independently (A3). Programs:
  `LobeConvexity`, `$TMPDIR/lobeConvexity 1 30 11 500 20000 0`, `... 1 30 12 500 20000 1`,
  `... 2 30 13 400 20000 0`, `... 2 25 24 360 20000 1`, `... 3 25 23 360 20000 0`,
  `... 3 25 25 360 20000 1`, `... 5 20 26 360 20000 0`; `ConvexityCheck` (A3).
- **GK**, Conjecture + Float. Tangents at points of K support P on K, also for sources off the
  plane in the far half-space. Verdict: Float confirmed independently (A3); "implies T1 by P6"
  is gap D1, repaired by Lemma A. Programs: `WallSupport`, `$TMPDIR/wallSupport 1 30 1 160 10000 3`,
  `... 3 60 7 160 10000 3`, `... 2 60 3 160 10000 0`, `... 3 60 4 160 10000 0`,
  `... 2 60 6 160 10000 1`, control `... 2 60 8 160 10000 4`; `WallSources` for (Mon),
  `$TMPDIR/wallSources 2 60 3 200 10000 0`, `... 3 60 4 200 10000 0`, `... 2 60 6 200 10000 1`,
  `... 1 30 2 240 10000 3`; `ConvexityCheck` (A3).
- **RIM-far**, Conjecture + Float. The Lean proof of m = 1 (`Rim.injOn`) should generalise: (i)
  Ξ maps K one to one onto the disc of radius 1/3, (ii) the frontier of K is one loop with
  turning π and three cusps, (iii) Δ, T, G₋ of `Moment.Anti` are positive at every fold point.
  Verdict: Float, three commands reproduced; caveat: `Offplane/Three/Disc` uses barycentric
  coordinates of three sites, so "verbatim" needs a new chart. Programs: (i) `XiDegree`,
  `$TMPDIR/xiDegree 1 8 1 200 0`, `... 2 30 2 200 0`, `... 3 30 3 200 0`, `... 5 24 4 200 0`;
  (ii) `FrontierLoop`, `$TMPDIR/frontierLoop 1 40 1 240 0`, `... 2 40 2 240 0`,
  `... 3 40 3 240 0`, `... 5 24 6 200 0`, two-sided controls `... 2 30 5 200 2`,
  `... 3 30 7 200 2`; (iii) `FoldPolynomials`, `$TMPDIR/foldPolynomials 1 6 1 120 0`,
  `... 2 30 2 120 0`, `... 3 30 3 120 0`, `... 5 24 4 120 0`, two-sided controls
  `... 2 80 11 120 2`, `... 3 80 12 120 2`, `... 4 80 13 120 2`; lobes of the bed gadB_m2,
  `BedLobes`, records `gadB_m2.txt`, `gadB_scaled_K.txt`:
  `$TMPDIR/bedLobes $D/records/gadB_m2.txt 0 -0.16 0.04 0.60 0.84 500` and
  `$TMPDIR/bedLobes $D/records/gadB_scaled_K.txt 0 -1.2 1.2 0.05 2.45 600` for K = 1, 2, 3
  (and 5: one lobe left).
- **H1**, Conjecture. M₊ ≤ m₊ + 1, M₋ ≤ m₋ + 1 and M₊ + M₋ ≤ m. Verdict: unchecked; gadD_m2
  saturates M₊ = m₊ + 1 (verifier's census). Program: `Sides`,
  `$TMPDIR/sides 2 300 1 3000 2500`.

### Refuted or discarded (prover, section 5)

- **R1**, Refuted. "Along every u-line {d²P/dt² < 0} is an interval": 75 of 10 000 lines have
  two intervals (337 on F > 0). Verdict: reproduced. Program: `ConcaveIntervals`,
  `$TMPDIR/concaveIntervals 1 10 1 1000 0`.
- **R2**, Refuted. "u ↦ vᵀ Hess_u P v is convex on K": negative at 54 of 5681 samples. Verdict:
  reproduced, method sound. Program: `HessianConvexity`,
  `$TMPDIR/hessianConvexity 1 8 1 2000 0 0`.
- **R3**, Refuted. "K is convex for every far-side mixture of wall sources". Verdict:
  reproduced. Program: `WallSources`, `$TMPDIR/wallSources 1 30 1 240 10000 0`,
  `... 3 60 4 200 10000 0`, `... 2 60 6 200 10000 1`.
- **R4**, Refuted. "The tangent at x in K dominates P on all of H+": 127 275 of 290 000 points
  violate it. Verdict: reproduced. Program: `WallSupport`, `$TMPDIR/wallSupport 1 30 1 160 10000 3`.
- **R5**, Refuted. (GK), (Mon) for positives on both sides. Verdict: count reproduced
  (`foldPolynomials 2 80 11 120 2`), not verified independently. Programs: `WallSupport`
  control `$TMPDIR/wallSupport 2 60 8 160 10000 4`; `FoldPolynomials`
  `$TMPDIR/foldPolynomials 2 80 11 120 2`.
- **R6**, Refuted. "M₊ ≤ m₋", by the scouts' gadD_m2. Verdict: valid, verified independently
  by the census of gadD_m2 (verifier, section 5).
- **R7**, Discarded. Single geodesics and an elimination operator. Verdict: see D3. No program.
- **R8**, Discarded. "Convex minus convex in the s-chart". No verdict. No program.
- **R9**, Inconclusive, not used. Search for two maxima of max(q₁/r₁, q₂/r₂) - N. No verdict.
  Program: `MaxPairSearch`, `$TMPDIR/maxPairSearch 20 1 240`.
- **R10**, Discarded. The maximum principle alone. No verdict. No program.

Sections 6 and 7 of the prover's report (route to M ≤ m, the gap, Lean-ready statements L1–L8)
restate the claims above and carry no new evidence.

### Verifier's own claims (`reports/AnalysisCheck.txt`)

- **D1, Lemma A**, Paper. (GK) on an open K with Hess_u P invertible implies F injective on K.
  No program.
- **D2, Lemma B**, Paper given F3. S1's (A) and (B) are half the sum and half the difference
  of F3 and `Index.signed_balance`. Census of gadD_m3: M = 3, S = 7, S_h = 0, μ = 0, two
  off-plane pairs of index 2. Program: `Scratch/Census/Census.lean`,
  `$TMPDIR/census $D/records/gadD_m3.txt 0 6000 3`.
- **D3**, gap in P7's remark on limits. No program.
- **A1**, Float. Symmetric far-side configurations: D = α - β < 0 at no grid point of K.
  Program: `SymmetricSearch`, `$TMPDIR/symmetricSearch 2 200 60 1 1 400 300 2 600`,
  `... 3 30 14 14 14 200 120 110 500`, `... 3 24 12 12 12 200 120 5 105`.
- **A2**, Sketch + Float; new conjecture: for collinear sites, two of them negative, at most one
  monkey point (DF = 0) with α, β > 0 in the half-plane, none for m ≤ 2. Programs:
  `MonkeyRandom`, `$TMPDIR/monkeyRandom 1 400 1 160`, `... 2 400 2 160`, `... 3 400 3 160`,
  `... 5 400 5 160`; `MonkeyChain`, `$TMPDIR/monkeyChain 30 30 200 105 600` and
  `$TMPDIR/monkeyChain 8 8 200 105 600 30 100`.
- **A3**, Float. T1+, (GK), (Mon) with heights down to 10⁻³: no failure. Program:
  `ConvexityCheck`, `$TMPDIR/convexityCheck 1 300 1 200000 3000`, `... 2 300 2 200000 3000`,
  `... 3 300 3 200000 3000`, `... 5 300 5 200000 3000`.
- **Beds** (section 5). Census of gadD_m2: two crests, both on the side of the small charge,
  so M₊ = 2, m₊ = m₋ = 1 (R6 refuted, H1 saturated). Program: `Scratch/Census/Census.lean`,
  `$TMPDIR/census $D/records/gadD_m2.txt 0 4000 3`.
- **Float literal trap** (section 6). A Float literal in a hot loop of Lean 4.31 can compile to
  a call of `Float.ofScientific` at each evaluation; hoist to top-level constants. A note on the
  toolchain, not a claim of the inquiry; its benchmarks were not kept (see below).

## Checked in this move

Every `.lean` file passes `lake env lean -DwarningAsError=true` and was compiled to a binary
under `$TMPDIR`. Each program was run once, on a load average near 300, and its output compared
with the report or, for shortened runs, byte for byte with the agent's own binary on the same
arguments:

| program | command | result |
|---|---|---|
| `FarSideRaster` | `2 20 2 200 240 0` | identical to `t1` |
| `FarSidePlanted` | `2 5 20 4000 0 300` | identical to `t1b` |
| `LobeConvexity` | `2 2 24 360 20000 1` | identical to `e4`; cfg 0, 1 lines as in the agent's log |
| `ConcaveIntervals` | `1 10 1 1000 0` | report: 10 000 lines, 75, 337 |
| `HessianConvexity` | `1 8 1 2000 0 0` | report: 54 of 5681 |
| `MaxPairSearch` | `20 1 240` | report: no hit in 20 configurations |
| `Sides` | `2 5 1 3000 300` | identical to `side` |
| `Laguerre` | `5 200 1` | identical to `x1`; 0 violations |
| `ChartHessian` | `3 40 1 3000 2`, `3 40 2 3000 0` | report: 43 232 / 0 fails; 120 000 / 0 |
| `WallSources` | `1 30 1 240 10000 0` | report: K whole grid in 5 cases, 4418 u-nonconvex, Mon 0 |
| `WallSupport` | `1 30 1 160 10000 3` | report: 290 000 pairs, GK 0, G 127 275 |
| `FrontierLoop` | `2 3 2 240 0` | identical to `bd`; 0 big jumps, 3 cusps |
| `FoldPolynomials` | `1 6 1 120 0` | report: 1186 points, minima 0.32, 0.16, 2.69 |
| `XiDegree` | `1 8 1 200 0` | report: 6 configurations, degree in [0.99995, 1.00036] |
| `BedLobes` | `$D/records/gadB_m2.txt 0 -0.16 0.04 0.60 0.84 500` | report: G₋ ≤ 0 14/128, 17/134 |
| `IdentityCheck` | `40 400 1 0` | verifier: 15 965 points, P1 7e-6, P2 6e-5, all counts 0 |
| `LaguerreWallCheck` | `300 1` | identical to `v2`; 0 violations |
| `SymmetricSearch` | `2 200 60 1 1 400 300 2 600` | verifier: 12 000, 1 423 133 in K, D < 0 at 0 |
| `MonkeyChain` | `8 8 200 105 600 30 100` | verifier: 41 monkey points in 64 configurations |
| `MonkeyRandom` | `3 40 3 160`; `3 400 3 160` | = `monkey2`; verifier: [334, 66, ...] |
| `ConvexityCheck` | `2 20 2 200000 3000` | identical to `kc`; 0 failures |

## Left behind

In `max.ivxhYXmf`:

- The library parts `Lib.lean`, `RastLib.lean`, `E5Lib.lean`, `BdHead.lean`, `Bd2Part.lean`,
  `XiHead.lean` and the `*Main.lean` files: inlined in the programs above. `E5.lean` was built
  before `E5Lib.lean` gained `fromRadii` and `hessU`, so `ConcaveIntervals` inlines no `E5Lib`.
- `E8.lean` (`e8`, range of F and position of K for one charge): no claim cites it.
- `Xi.lean`, `XiMain.lean` (`xi`): superseded by `Xi2` (`XiDegree`), which the report uses.
- `build.sh`, all `.c` files and binaries.
- Output logs `t1_m*_mode*.txt`, `t1b_m*_y*.txt`, `e4_m*_mode*.txt`, `bd_m*.txt`,
  `bd2_two_sided.txt`, `wall2_runs.txt`, `xi2_runs.txt`: the report quotes their results. The
  seeds and sizes that only the logs `t1_m5_*`, `t1b_m3_y1`, `t1b_m4_*` give are written into
  the T1 commands above (the logs have lines over 100 columns).

In `max.ppAZeYjO`:

- `Sym.lean` (`sym`): the first, slow version of `Sym2` (`SymmetricSearch`).
- `Census.lean`: a copy of the scouts' census, already in `Scratch/Census/Census.lean`.
- `Bench.lean`, `BenchMain.lean`, `B2.lean`, `B3.lean`: timing of the Float literal trap
  (section 6), a note on the toolchain rather than a claim of the inquiry; its timings depend on
  the machine load and the fast build it compares with was not kept.
- `rerun.txt`, `rerun2.txt`: outputs of the prover's commands run again; the report quotes the
  counts.
- All `.c` files and binaries.
