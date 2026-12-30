# Counterexample hunt: round two of the attack on M ≤ m

Fifteenth session (19 December 2026), round two. A hunter stress-tested the conjectures of round
one, (S1) (the maxima lie on one side of ab), (S2) (M_side ≤ 1 + m_side), T1 and (GK), and an
independent checker verified it with its own code. No counterexample survived. The closest
approach to (S1) is a higher line umbilic s** of a near-collinear configuration, where the
images of the two lobes are separated by a gap of relative order sqrt(h): gap/(rad sqrt h) = c
with c > 0 in every case computed, down to c = 0.019 (hunter) and c = 0.0063 (checker, with
the hunter's bound on s** relaxed). Those near misses are kept as records. There are no Lean
proofs here: the two Paper claims (P-1, P-2) were not written in Lean, and every program is a
Lean `Float` program whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.uSr7SBPg`: the hunter. `REPORT.txt` (now
  `reports/Hunt.txt`). Float programs built by `mk.sh NAME BIN parts...`, which concatenates
  parts into `NAME.lean`: the library `Lib.lean` (changed at 18:45 from 2 to 8 Newton iterates
  below the tolerance; programs built before carry the first version), `Pre.lean` (prescribed
  maxima), `FlagRL.lean`, `FlagSK.lean`, `FlagSL.lean` (margin variants), `SearchMain.lean`,
  `SearchCore.lean`, `BedSCore.lean`, `BedSMain.lean`, `GeoMain.lean`, `ColMain.lean`,
  `LineCore.lean`, `LineMain.lean`, `HFromMain.lean`, `HFrom2Main.lean`, `OneMain.lean`,
  `OneMain7.lean`, `GKModelMain.lean`, `ChkMain.lean`, `T1RefMain.lean`, `T1RefDMain.lean`,
  `ModelMain.lean`, `BedMain.lean`; the run scripts `run1.sh` ... `run4.sh`; the T1 candidates
  `t1cand1.txt`, `t1cand2.txt`; output logs in `out/`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.mK7iMSxv`: the adversarial checker. `REPORT.txt`
  (now `reports/HuntCheck.txt`). Own code, built the same way from `VLib.lean` and `Lobe.lean`
  with one main each (`LobeMain`, `HClimbMain`, `CenMain`, `TuneMain`, `GKMain`); the
  configurations `ctl.txt`, `conf22.txt`, `bednm.txt` and copies of `t1cand1.txt`,
  `t1cand2.txt`; output logs in `out/`.
- Records read by the commands but kept elsewhere: the test beds `gadD_m2`, `gadD_m3` of
  `max.Img9lYq6` and `m3c5`, `m4c7` of `max.qJM8pI2z`, copied into `records/beds/` unchanged
  (the round-one directory `Flow/` holds converted copies of the same beds).

## Files

Programs (each is the concatenation that built its binary, the source file named in the table;
nothing is changed but the namespace, the name `run` for the old `main`, a top-level `main`
that calls it, the module docstring, and lines wrapped at 100 characters: long string literals
are split into `s!"..." ++ s!"..."` with the same characters, end-of-line comments moved above
their line; every definition that changed under the wrapping was checked to contain a split
string, and the outputs below were compared with the source binaries):

| file | binary | source file | role |
| --- | --- | --- | --- |
| `LineB.lean` | `lineb` | hunter `LineB4.lean` | lobes and image gaps near ab (five modes) |
| `HFrom.lean` | `hfrom` | hunter `HFrom2.lean` | climb of c from a given higher line umbilic |
| `SearchRL.lean` | `searchRL` | hunter `SearchRL.lean` | prescribed maxima, scale-free margin |
| `SearchSK.lean` | `searchSK` | hunter `SearchSK.lean` | prescribed maxima, S-normalised margin |
| `SearchSL.lean` | `searchSL` | hunter `SearchSL.lean` | prescribed maxima, S-margin, lex. |
| `BedS.lean` | `beds` | hunter `BedS.lean` | prescribed maxima from a test bed (RL) |
| `BedSK.lean` | `bedsSK` | hunter `BedSK.lean` | prescribed maxima from a test bed (SK) |
| `One.lean` | `one` | hunter `One.lean` | T1 and (GK), extreme regimes, first round |
| `One3.lean` | `one3` | hunter `One3.lean` | T1 and (GK), second round, regimes 0 ... 7 |
| `GKModel.lean` | `gkmodel` | hunter `GKModel.lean` | (GK) in the D4 model |
| `Chk.lean` | `chk` | hunter `Chk.lean` | polished census of the T1 candidates |
| `T1RefD.lean` | `t1refd` | hunter `T1RefD.lean` | pushing the two candidate maxima apart |
| `CheckLobe.lean` | `lobe` | checker `LobeX.lean` | lobes and gaps, `hu` and `iu` |
| `CheckClimb.lean` | `hclimb` | checker `HClimbX.lean` | climb of c with a relaxed bound |
| `CheckCen.lean` | `cen` | checker `CenX.lean` | census and ridge scan |
| `CheckTune.lean` | `tune` | checker `TuneX.lean` | Z = grad Z = 0 at an interior umbilic |
| `CheckGK.lean` | `gk` | checker `GKX.lean` | spot check of (GK) |

The module docstring of each file gives its arguments, the claims it backs and the parts it was
built from. No program imports anything.

Records (`records/`):

- Planar configurations, one `CFG x y z q ...` line each (negative sites first) after `#`
  comment lines; the checker's reader skips the words before the first `CFG`, so no comment
  contains that word: `t1cand1.txt`, `t1cand2.txt` (the T1 candidates of R-1), `conf22.txt`
  (configuration 22 of the hunter's regime 6 run, R-1), `ctl.txt` (the (S2) control success of
  F-3), `bednm.txt` (the closest bed near miss, F-3). Leading spaces of the sources removed.
- `beds/gadD_m2.txt`, `gadD_m3.txt` (rows `x y z q`), `beds/m3c5.txt`, `m4c7.txt` (a `CFG` line):
  the test beds of the bed searches, as in their sources.
- Collinear near-collinear bases, rows `xi q eta` after `#` comments (the positive k sits at
  (xi_k, h eta_k) with charge q_k; the negative charges are the line charges at s**, computed by
  the programs): the higher line umbilics `hu_ex1.txt` (first example), `hu_far.txt` (far
  example), `hu_c046.txt` (least c of the random survey), the near misses for (S1)
  `hu_c068.txt` (c = 0.068), `hu_c019.txt` (c = 0.019, the hunter's least), `hu_c0081.txt`
  (c = 0.0081) and `hu_c0063.txt` (c = 0.0063, the least known; the last two from the checker's
  relaxed climbs, 12 digits as printed), and the interior umbilic `iu_conf6.txt` (CONF 6). The
  comments give s**, Z(s**) and the values of c. The programs take these as arguments:
  `$(tri FILE)` below.
- `logs/hscan_m3.txt` ... `logs/hscan_m6.txt` (13-14 kB each): the logs of the survey of 160
  random higher line umbilics (F-2), the only record of it (its seeds are not recorded and the
  checker did not recompute it). `logs/oneR_r6.txt` (16 kB): the log of regime 6 of the second
  round (F-4), the only record of the two positive normalised (GK) values the checker found in
  it (configurations 22 and 32; the run was stopped, a final newline is added). Trailing
  spaces stripped.

Reports: `reports/Hunt.txt` (hunter), `reports/HuntCheck.txt` (checker), as written (lines up to
about 120 characters kept), trailing spaces stripped. Paths in the reports name the source
directories.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
F=Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt; R=$F/records; B=$TMPDIR/hunt; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true -c $B/lineb.c $F/LineB.lean
$L/leanc -O2 $B/lineb.c -o $B/lineb
tri() { grep -v '^#' "$R/$1"; }
```

and the same for every program with the binary name of the table. In the commands below a binary
`x` is `$B/x`. The commands of the reports (`./x ...`) are the same with the paths below; the
hunter's `lineb2`, `lineb3`, `lineb4` are all `lineb`, `hfrom2` is `hfrom`, `one2` is `one3`.

## Claims

Labels of the hunter (section 7 of `reports/Hunt.txt`): Paper, Sketch, Float, Refuted,
Conjecture. "Verdict" is that of `reports/HuntCheck.txt`. The checker's F labels are shifted by
one: its F-1 checks the hunter's F-2, its F-2 the hunter's F-3, its F-3 the hunter's F-4 and its
F-4 the hunter's F-5; it checks the hunter's F-1 under S-1.

- **P-1** (Paper, model; verdict VALID). The order-eps³ boundary layer model at a generic line
  umbilic, g = a s - 2b s² - (2/3)s³ + (b + s)y² + (s + k)y, has no nondegenerate local maximum.
  The checker gives a shorter proof (det Hess g = -8D² - (2y + 1)² < 0 except at one point); the
  reduction of f to the model stays a Sketch. No program.
- **P-2** (Paper, model; verdict VALID). In the D4 model f = Re(a z³) + (w/2)|z|² + l.z, w < 0,
  K = {|z| < |w|/(6a)} and the charge map l(z) = -(3a conj(z)² + w z) is injective on K. No
  program (see F-5 for (GK) in the model).
- **S-1** (Sketch; verdict VALID as a Sketch, numerics reproduced). At an interior umbilic with
  heights h eta, W± = ±h Z(x0)/t0 + h²(kappa + 3S) + O(h³); both lobes need Z(x0) = 0 and give
  a first-order gap; Z = grad Z = 0 gives no lobe. Float: `lineb gap M N SEED TUNE 120` (below,
  F-1). Check: `tune 1.2234776659715148 0.95038083491623664 $(tri iu_conf6.txt | awk '{print
  $1, $2}')` (no lobe; ratios to -1.5 h² S/s3 tend to 1); `lobe iu 720 1e-1:1e-2:1e-3
  1.2234776659715148 0.95038083491623664 3 $(tri iu_conf6.txt)` (gap/h = 1.70250, 1.704557,
  1.704578).
- **S-2** (Sketch; verdict GAP, as the report says). At a higher line umbilic the order-h² model
  is centrally symmetric, F(K-) is the reflection of F(K+), and the sign of the gap is decided at
  relative order sqrt(h); that the leading images touch is inferred from data only. Float:
  `lineb show H 0.42996 0.27*sqrt(H) $(tri hu_ex1.txt)` for H = 1e-1 ... 3e-6 (the table of
  2.2, for example `lineb show 1e-2 0.42996 0.027 $(tri hu_ex1.txt)`: gap 2.6168e-4,
  gap/diam 1.753); `lineb zscan 1e-3 0.43 T1,T2,... $(tri hu_ex1.txt)` (V-shaped in Z(s**)).
  Check: `lobe hu 720 1e-1:1e-2:1e-3:1e-4:1e-5 0.43 free $(tri hu_ex1.txt)` (gap/rad 21.056 ...
  0.034010, c = 10.86, 10.78, 10.76; the closest points sit at a cusp of one image).
- **F-1** (Float; checked under S-1, VALID). TUNE 2 (Z = grad Z = 0) kills both lobes (53
  configurations, mu/h² = -1.5 S/sc3 to 3 digits); TUNE 1 (Z(x0) = 0) gives both lobes in 2 of
  61 interior cases with gap/h constant (1.70458, 1.43544); TUNE 0 never both. Float:
  `lineb gap 5 N SEED 2 120`, `lineb gap M N SEED 1 120` (M = 4, 5, 6), `lineb gap 4 N SEED 0
  120`; seeds not recorded (logs `out/col_*.txt`, `out/colI_*.txt`, `out/col_pred_*.txt` of the
  source). CONF 6 is `records/iu_conf6.txt`. Check: as S-1.
- **F-2** (Float; verdict (checker's F-1) GAP: the numbers are right, the minimum is a constraint
  artefact). gap/diam = c sqrt(h), c independent of h; 160 random higher line umbilics, 35 with
  both lobes, c in [0.459, 250]; climbed down to c = 0.0191, never below 0. Float: the survey
  `lineb hscan M 40 SEED 120` for M = 3 ... 6 (seeds not recorded; logs
  `records/logs/hscan_m3.txt` ... `hscan_m6.txt`, least c 0.459 = `records/hu_c046.txt`); the
  random climbs `lineb hclimb M 2 SEED 150 90 1e-3` (M = 4 with SEED 11, 12, 13, M = 5 with
  SEED 14, as the log names say; 8 climbs, gap/diam down to 0.0185 ... 0.24); the climbs from given
  umbilics `hfrom 1e-3 400 90 1 0.83501788526256752 0 $(tri hu_c046.txt)` (c -> 0.019088,
  `hu_c019.txt`), `hfrom 1e-4 300 90 2 0.83501788526256752 0 $(tri hu_c046.txt)` (c ->
  0.06832, `hu_c068.txt`), `hfrom 1e-3 300 90 3 -26.733 0 $(tri hu_far.txt)` (c -> 0.4487; the
  run was stopped after step 300). Check: `lobe hu 720 1e-3:1e-4 0.835 free $(tri
  hu_c046.txt)` (c = 0.4634, 0.4589); `lobe hu 720 1e-3:1e-4 0.95 -6.9188327884032464e-6 $(tri
  hu_c068.txt)` (c = 0.06950, 0.06830); `lobe hu 720 1e-3 0.95 -2.9674178944757824e-5 $(tri
  hu_c019.txt)` (c = 0.019067), the same at 1e-4 with -2.9674178944757824e-6 and at 1e-5 with
  -2.9674178944757824e-7 (c = 0.019514, 0.019640), and `lobe hu 720 1e-3:1e-4:1e-5 0.95
  -2.9674178944757824e-5 $(tri hu_c019.txt)` (Z(s**) held fixed: c = 741 at h = 1e-4); the
  relaxed climbs `hclimb 1 400 1e-5 0.01 -0.029674178944757824 0.95 $(tri hu_c019.txt)` and
  `hclimb 2 ...` (c -> 8.07e-3 and 6.27e-3) and their recomputation `lobe hu 720 1e-5 0.95
  -8.03072744678e-7 $(tri hu_c0081.txt)` (c = 8.0658e-3), `lobe hu 720 1e-5 0.95
  -9.78727665426e-7 $(tri hu_c0063.txt)` (c = 6.2684e-3), and at h = 1e-6 with Z(s**) = that h
  (c = 8.1228e-3, 6.3166e-3). The hunter's "diam" is a radius; the low-c cases have beta/alpha
  -> 0 and a positive site at a; the survey was not recomputed.
- **F-3** (Float; verdict (checker's F-2) VALID as stated, weak power). The prescribed-maxima
  control (two maxima above one positive, allowed by (S2)) succeeds in 15 of 72 restarts, all
  census-confirmed; the 3-point control `searchRL "+++--" "---" 20 15000 36 1 1e-4` fails (0 of
  20). Float: `searchRL "+--" "++" 24 20000 SEED 1` (7 of 24), `searchSL ...` (5), `searchSK
  ...` (3), seeds not recorded; the attacks of `run2.sh` (`searchRL "000" "+-" 40 20000 31 1`,
  `"0000"`, `"00000"`, `"---" "++"`, `"----" "++"`, `"++++-" "---"`, seeds 32 ... 37) and of the
  beds (`beds $R/beds/gadD_m3.txt 2 6 8 8000 12`, `bedsSK $R/beds/gadD_m3.txt 2 6 8 8000 11`,
  `bedsSK $R/beds/m3c5.txt 2 6 8 8000 13`, `bedsSK $R/beds/gadD_m2.txt 2 5 8 8000 14`,
  `bedsSK $R/beds/m4c7.txt 2 6 8 8000 15`, and `run4.sh`: the same with `2 6 6 30000` or
  `2 5 6 30000` and seeds 21 ... 26): 0 candidates. Check: `cen cen $R/ctl.txt 7 99` (max+ 2,
  max- 0, 6 saddles, PH true, seeds agree; the two maxima nondegenerate); `cen cen
  $R/bednm.txt 5 77` (the near miss of `bedsSK $R/beds/m3c5.txt 2 6 8 8000 13`, objective
  -1.48e-11, is degenerate: hundreds of ridge "maxima", no decision in double precision; the seeds
  are those of the checker's log `out/cen_bednm.txt`). The (S1)
  searches with m = 4, 5 stop at -1/3 exactly: they never left the axis.
- **F-4** (Float; verdict (checker's F-3) GAP: totals overstated, near-collinear coverage thin,
  regime 6 positive values unreported). T1 and (GK) in extreme one-sided regimes, no failure.
  Float: first round `one REGIME 200 SEED 2 10 NCAND 200 6` (REGIME = 0 ... 5; seeds and NCAND
  not recorded; the checker counts 974 configurations with K, not 1174); second round
  `one3 REGIME 80 SEED 2 10 40000 60 6` (REGIME = 0 ... 7, seeds not recorded; the table of 6.2).
  Regime 6 has two normalised (GK) values above 0 after the climb, 9.40e-7 (configuration 22)
  and 5.36e-8 (configuration 32), with raw differences 2.4e-26 and 2.7e-25 at pairs 5e-9 apart,
  below rounding (`records/logs/oneR_r6.txt`). Check: `gk 60 5`, `gk 200 6`, `gk 200 7` (399
  configurations, 725 652 pairs, 0 failures, generic regime only).
- **F-5** (Float; verdict (checker's F-4) VALID, in fact Paper). (GK) holds in the D4 model:
  `gkmodel 60` (largest value 0, at z1 = z2). The checker's proof: the difference is
  a Re(d²(2 z1 + z2)) + (w/2)|d|² < 0 for d ≠ 0 in the open disc.
- **R-1** (Refuted as candidates; verdict VALID, settled further). The T1 candidates
  `records/t1cand1.txt`, `records/t1cand2.txt` and configuration 22 (`records/conf22.txt`) are
  duplicated flat maxima. Float: `chk $R/t1cand1.txt` (max+ 1, 12 saddles, PH true, seeds agree)
  and `chk $R/t1cand2.txt` (max+ 1, 11 saddles); `t1refd $R/t1cand1.txt NSTEP SEED` (pushing the
  pair apart with the first Newton gives 30-32 "maxima" along a ridge; NSTEP and SEED not
  recorded). Check: `cen cen $R/t1cand1.txt 3 41` (max+ 1, 12 saddles; the close pair is a
  maximum and a saddle 4.2e-7 apart), also on `t1cand2.txt` and `conf22.txt`; the ridge scans
  `cen ridge $R/t1cand1.txt -6.89496138931e-2 7.11972930440e-1 3e-6 4000`, `cen ridge
  $R/t1cand2.txt 1.12825265399 1.59375672398 2e-5 8000`, `cen ridge $R/conf22.txt 1.33091828261
  1.56612977249 4e-6 8000` (conf 22 sits on a fold of F: at most one maximum and one saddle).
- **C-1** (Conjecture, open; verdict GAP, not refuted). c > 0 at every higher line umbilic with
  both lobes, which is (S1) in that regime to the order computed. Every case computed has
  c > 0, but c falls below the hunter's minimum once the bound |s** - 1| ≥ 0.05 of the climb is
  relaxed, towards a degenerate corner: beta/alpha -> 0, s** -> b, a positive charge at a. The
  near misses `records/hu_c019.txt`, `hu_c0081.txt`, `hu_c0063.txt` and the commands of F-2.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`. Every program was compiled from
this directory, binaries under `$TMPDIR`, and run on the records here; the outputs were compared
with the source binaries (the same command) and with the logs:

- Identical to the logs: `lobe hu 720 1e-3 0.835 free $(tri hu_c046.txt)` (the h = 1e-3 lines of
  `out/c046_free.txt`), `lobe hu 720 1e-3 0.95 -2.9674178944757824e-5 $(tri hu_c019.txt)`
  (`out/minc_t.txt`, h = 1e-3), `lobe hu 720 1e-5 0.95 -8.03072744678e-7 $(tri hu_c0081.txt)`
  (`out/my1_h1e-5.txt`), `lobe hu 720 1e-5 0.95 -9.78727665426e-7 $(tri hu_c0063.txt)`
  (`out/my2_h1e-5.txt`), `lobe iu 720 1e-2 1.2234776659715148 0.95038083491623664 3 $(tri
  iu_conf6.txt)` (`out/conf6.txt`, h = 1e-2), `cen cen $R/ctl.txt 7 99` (`out/cen_ctl.txt`); the
  first lines of `hfrom 1e-3 1 90 1 0.83501788526256752 0 $(tri hu_c046.txt)`, `hfrom 1e-4 1 90
  2 ...` and `hfrom 1e-3 26 90 3 -26.733 0 $(tri hu_far.txt)` (the seeds and NR were found again
  this way), and `lineb hclimb 4 1 11 0 90 1e-3` (the start of `out/hclimb2_m4_s11.txt`).
- Identical to the source binaries: `gkmodel 12`, `gkmodel 60` (as the report),
  `tune 1.2234776659715148 0.95038083491623664 ...` (as the checker's verdict S-1),
  `lineb show 1e-2 0.42996 0.027 $(tri hu_ex1.txt)` (against `lineb` and `lineb4`; the row
  h = 1e-2 of the report), `lineb zscan 1e-3 0.43 0,3e-5 $(tri hu_ex1.txt)` (`lineb`),
  `lineb gap 4 8 6 1 120` (`lineb3`), `lineb hscan 3 3 1 120` (`lineb2`),
  `lineb hclimb 4 1 11 4 120 1e-3` (`lineb4`), `hfrom 1e-3 3 120 1 0.835 0 $(tri hu_c046.txt)`
  (`hfrom2`), `searchRL "+--" "++" 1 300 41 1` and the same for `searchSK`, `searchSL`,
  `beds $R/beds/gadD_m2.txt 2 5 1 300 14` and the same for `bedsSK`, `one 0 2 1 2 4 2000 60 2`,
  `one3 0 2 1 2 4 2000 60 2` (also against `one2`), `chk $R/t1cand1.txt` (max+ 1, 12 saddles),
  `t1refd $R/t1cand1.txt 20 1`, `hclimb 2 3 1e-5 0.01 -0.029674178944757824 0.95 $(tri
  hu_c019.txt)` (its start line is that of `out/myclimb_s2.txt`), `gk 4 5`,
  `cen ridge $R/t1cand1.txt -6.89496138931e-2 7.11972930440e-1 3e-6 400` (`out/ridge1.txt` with
  4000 steps differs only in the resolution of the sign changes).

## Left behind

- No Lean proof files: neither directory has one (the hunter: "Nothing here is Lean-ready except
  perhaps P-2 and P-1").
- Earlier versions: `LineB.lean`, `LineB2.lean`, `LineB3.lean` (binaries `lineb`, `lineb2`,
  `lineb3`; same modes, same output, see the smoke runs), `HFrom.lean` (`hfrom`, equal to
  `hfrom2` with T0 = 0), `One2.lean` (`one2`, equal to `one3` on regimes 0 ... 6), `T1Ref.lean`
  (`t1ref`, the first score of `t1refd`), `Search.lean` (`search`, the first SK build with an
  earlier `Pre.lean`; the runs of `run1.sh`, including `out/s1_m3.txt`, `out/t1_m3.txt`,
  `out/s2_41.txt` and the 3 of 12 earlier control successes), `Col.lean` (`col`, the first
  build of the `gap` mode).
- Programs cited by no claim: `GeoS.lean`, `GeoSK.lean` (`geo`, `geoSK`: the prescribed
  formulation started from the lobe near miss `conf4_h1e-3.geo`, infeasible at once, "what
  failed" of the report), `Model.lean` (`model`, the boundary layer scan superseded by the proof
  of P-1), `Bed.lean` (`bed`, a census of the beds), `PTx.lean`, `PTy.lean`, `T.lean` and the
  checker's `T.lean` (tests of the number format), `PT.lean`, `PT2.lean`.
- The parts (`Lib.lean`, `Pre.lean`, the flags, the mains, `VLib.lean`, `Lobe.lean`) and both
  `mk.sh`: inlined into the programs. The run scripts `run1.sh` ... `run4.sh`: their commands are
  cited above.
- The binaries and `.c` files of both directories.
- Logs not copied (each is reproduced by a command above, or its counts are in the reports):
  the hunter's `out/` (`col_*`, `colI_*`, `col_pred_*`, `line_*`, `model.txt`, `ctl_*`,
  `ctl2_pmm_pp.txt`, `R_*`, `s1_*`, `s1c_*`, `s2_*`, `t1_*`, `bed_*`, `bed2_*`, `hclimb_*`,
  `hclimb2_*`, `hfrom_*`, `one_r*`, `oneQ_r*`, `oneR_r0` ... `oneR_r5`, `oneR_r7`, `tim.txt`) and
  `ctl_pmm_pp.txt`; the checker's `out/` (`c046_free`, `c068_t`, `cen_bednm` (108 kB),
  `cen_ctl`, `cen_t1` (389 kB), `conf6`, `ex1_free`, `gk_s5` ... `gk_s7`, `minc_*`, `my1_*`,
  `my2_*`, `myclimb_s1`, `myclimb_s2`, `ridge1`, `ridge2`, `ridge22`). The configurations they
  name are in `records/`.
