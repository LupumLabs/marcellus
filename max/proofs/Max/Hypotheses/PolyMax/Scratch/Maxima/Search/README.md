# Maxima/Search: a counterexample search for M ≤ m, and its verifier

Round one of the attack on M ≤ m (fifteenth session, 19 December 2026): local maxima of the
potential f = Σ q_j / |x - p_j| of coplanar charges, in their plane, with k = 2 negative charges
and m positive ones. Two agents worked in external scratch directories:

- `/Volumes/helio-clytie/scratch/max/tmp/max.WlR6PDap`, the scout: tried to refute M ≤ m by
  censuses, raster searches over the charges of the negative pair, walks, add-scans, local
  models, a far-field family and a Q < 0 survey, and looked at k = 1 and k = 3. Its report is
  `reports/Search.txt`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.lXX9Hzzk`, its adversarial verifier: rewrote the
  census, the flow and the component count from scratch, rechecked every record, and refuted the
  scout's local-model claim. Its report is `reports/SearchCheck.txt`.

Everything here is Lean `Float` evidence, not proof. The reports name files by their old paths;
this README says where each program and record now lives. The reports are copied word for word;
only lines longer than 100 characters were broken at spaces (the overflow joined to the next line
of the same paragraph) and rules of `=` were cut to 100 characters.

## Programs

Each program is one self-contained file (the agents built them by concatenating a library and a
main; the kept file is the concatenation that was compiled). The module docstring gives the
arguments. Compile from `proofs/`, with `F=Max/Hypotheses/PolyMax/Scratch/Maxima/Search` and
`LEANC=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc`:

    lake env lean -c $TMPDIR/cen.c $F/PlanarCensus.lean && $LEANC -O2 $TMPDIR/cen.c -o $TMPDIR/cen

| File | Binary | Old name | Author |
| --- | --- | --- | --- |
| `PlanarCensus.lean` | `cen` | `Cen.lean` | scout |
| `PlateauWalk.lean` | `walk` | `Walk.lean` | scout |
| `Pit.lean` | `pit` | `Pit.lean` | scout |
| `Gadget.lean` | `gad` | `Gad.lean` | scout |
| `Flow.lean` | `flow` | `Flow.lean` | scout |
| `RasterSearch.lean` | `srch` | `Srch.lean` | scout |
| `AddScan.lean` | `addscan` | `Add.lean` | scout |
| `LocalQuadratic.lean` | `loc` | `Loc.lean` | scout |
| `LocalCubic.lean` | `loccub` | `LocCub.lean` | scout |
| `OverlapDescent.lean` | `gw` | `GW.lean` | scout |
| `ComponentSurvey.lean` | `surv` | `Surv.lean` | scout |
| `FarField.lean` | `far` | `Far.lean` | scout |
| `NegativeTotal.lean` | `qn` | `Qn.lean` | scout |
| `MaximumStats.lean` | `stat` | `Stat.lean` | scout |
| `Components.lean` | `comp` | `Comp.lean` | scout |
| `CheckCensus.lean` | `pc` | `Pc.lean` | verifier |
| `CheckFlow.lean` | `fl` | `Fl.lean` | verifier |
| `CheckComponents.lean` | `kc` | `Kc.lean` | verifier |
| `CheckLocalQuadratic.lean` | `vloc` (was `loc`) | `LocMain.lean` | verifier |
| `CheckLocalModel.lean` | `locb` | `LocBF.lean` | verifier |
| `CheckSearch.lean` | `vsrch` (was `srch`) | `Sr.lean` | verifier |

The 3-D census the scout used (`census3d`, a copy of `max.PWmZR56p/Census.lean`) is
`../../Census/Census.lean`.

## Records

`records/` holds the configurations the claims and commands read (rows `x y z q`, the negative
sites first, comments after `#`). Ten files that were one `CFG ...` line (`k2m2_M2_rand`,
`k3m1_M3`, `k3pit_m2..m4`, `m3c5`, `m4c7`, `m5c9b`, `qneg_M1_m2`, `w1`) are written as rows, with
the line's comment kept; the numbers are the same tokens and the programs read both forms alike
(checked: `cen` on `m3c5` and `pc` on `k3m1_M3` give the same output as on the `CFG` line).

- Test beds, k = 2, M = m, from `max.Img9lYq6`: `base1` (m = 1), `gadA_m2..m6`, `gadB_m2..m5`,
  `gadC_m2..m7`, `gadD_m2..m7`; from `max.qJM8pI2z`: `m3c5`, `m4c7`, `m5c9b`.
- k = 2 records of the searches: `k2m2_M2_rand` (raster search, configuration #1093, M = 2),
  `w1` (plateau walk, M = 2; the second of the walk's M = 2 finals), `qneg_M1_m2` (Q < 0, M = 1).
- k = 3 records: `k3m1_M3` (walk, m = 1, M = 3), `k3gad_m2..m5` (gadgets on it, M = m + 2),
  `k3pit_m2..m4` (a pit on gadD_m2..m4, M = m + 2), `tri_0.003` (triangle, M = 3) and
  `tri_0.03`, `tri_0.1`, `tri_0.3` (M = 0).
- k = 4, 5, 6, m = 1: `poly4_0.001`, `poly4_0.003`, `poly5_*`, `poly6_*` (M = k).
- k = 1 (the verifier's sanity check of C1): `k1_a`, `k1_b`, `k1_c`, `k1_d`.

## Claims

Run from `proofs/` with `R=Max/Hypotheses/PolyMax/Scratch/Maxima/Search/records` and the binaries
in `$TMPDIR`. Labels are those of `reports/Search.txt` (scout) and `reports/SearchCheck.txt`
(verifier); the verifier's C6, C8 and C9 are parts of the scout's C5 and its C6. Commands
recovered from the agents' sessions are marked (session); the reports state the rest.

**V1** [Float] The planar census is valid: on the 25 test beds M = m, Sh = mu = 0, S = 2m + 1,
Poincaré-Hopf true, seeds 1 and 2 agree; the 3-D census agrees on `k3m1_M3`, `k3gad_m2`,
`tri_0.003`. Verifier V1: REPRODUCED (own census and an independent ascent counter on 46 files).

    for f in m4c7 m5c9b gadA_m2 gadA_m3 gadA_m4 gadA_m5 gadA_m6 gadB_m2 gadB_m3 gadB_m4 gadB_m5 \
      gadC_m2 gadC_m3 gadC_m4 gadC_m5 gadC_m6 gadC_m7 gadD_m2 gadD_m3 gadD_m4 gadD_m5 gadD_m6 \
      gadD_m7; do $TMPDIR/cen $R/$f.txt 0 10000 1; $TMPDIR/cen $R/$f.txt 0 20000 2; done
    $TMPDIR/census $R/k3m1_M3.txt 0 20000 1        # ../../Census/Census.lean (session)
    $TMPDIR/pc $R/<f>.txt 20000 1 0 v 6000; $TMPDIR/pc $R/<f>.txt 30000 2 0 q 0    # verifier
    $TMPDIR/pc $R/<f>.txt 8000 3 0 q 8000          # verifier's ascent check, every record

**C1** [Paper] k = 1: f has no local maximum off the sites (five-line proof in the report).
Verifier C1: VALID; Float check on `k1_a..k1_d`, M = 0:
`$TMPDIR/pc $R/k1_a.txt 6000 1 0 q 3000` (session).

**C2** [Float] A regular k-gon of charges -1 with k(1 + eps) at the centre has M = k at m = 1
(k = 3, eps = 0.003; k = 4, 5, 6, eps = 0.001, 0.003); the k = 2 exclusion is a sketch.
Verifier C2: VALID for the records; the k = 2 sketch has a gap (finite Q, D ≠ 0).
`$TMPDIR/cen $R/tri_0.003.txt 0 20000 1` (likewise `tri_*`, `poly*`).

**C3** [Float] k = 3: M = m + 2 for m = 1..5, by a walk, a pit and gadgets; nothing above m + 2
found. Verifier C3: VALID for the records (nit: the three maxima of `k3m1_M3` are not at 120°);
"nothing above" not rechecked.

    $TMPDIR/walk 3 1 21 1000 200 400 20            # finds k3m1_M3 (stopped at 14 restarts)
    $TMPDIR/walk 3 2 13 1200 200 400 15            # k = 3, m = 2, best 3 (session)
    $TMPDIR/pit $R/gadD_m2.txt                     # M = 4; likewise gadD_m3, gadD_m4 (session)
    $TMPDIR/gad $R/k3m1_M3.txt 4 $TMPDIR/k3gad     # writes k3gad_m2..m5 (session)
    $TMPDIR/cen $R/k3gad_m5.txt 0 20000 1          # and seed 2 with 40000 starts

**C4** [Refuted] Conjecture F6 (the ascending branch separates the maxima) is false: on gadD_m2,
gadD_m3, gadD_m4 and m3c5 every branch ends at site 2. Verifier C4: VALID (108 runs, 24 lateral
offsets per maximum).

    $TMPDIR/flow $R/gadD_m2.txt; $TMPDIR/flow $R/gadD_m2.txt 0 0.005 1e-8    # (session)
    $TMPDIR/fl $R/gadD_m2.txt 6000; $TMPDIR/fl $R/gadD_m2.txt 6000 0 lat     # verifier (session)

**C5** [Float] k = 2: no raster count above m was ever confirmed by the census. Verifier C5: GAP
(consistent, not reproduced); its own planted search of 5689 configurations has no M > m. The
searches, with the scout's commands:

- random raster search, m = 2, stopped after ≥ 1093 configurations, gives `k2m2_M2_rand`:
  `$TMPDIR/srch rand 2 2 30000 101 160 320`;
- plateau walks (session): `$TMPDIR/walk 2 2 11 1200 200 400 20` (gives `w1`),
  `$TMPDIR/walk 2 3 12 1200 200 400 15`, Q < 0: `$TMPDIR/walk 2 2 31 1200 200 400 12 - qneg`;
- one added charge on base1, 12 radii × 16 angles × 10 charges, at the negative sites, the
  positive site, the base maximum (unfinished), the three light saddles and (-1.64, 0.64)
  (unfinished): `$TMPDIR/addscan $R/base1.txt CX CY 0.02 1.5 12 16 1e-4 3 10 300 500` with
  (CX, CY) = (-1.33739555536858e-1, 9.28384720546903e-1), (2.42855264685701e-1,
  -3.39612533617100e-1), (6.99838061265984e-1, -8.99964514160021e-4), (-1.58910747935887e0,
  3.66339819546130e-1), (-7.24817212465784e-1, 2.63172926176088e-1), (-1.72905089303566e0,
  -7.05087656858810e-1), (-1.69272791359143e0, 9.14441992650188e-1), (-1.64, 0.64);
- local quadratic model, "at most one maximum": `$TMPDIR/loc 3000`. Verifier C6: FALSE, two
  maxima for a soft background maximum (0 < -mu1 < 0.1, missed by the grid):
  `$TMPDIR/locb one -0.015811 0.121819 1.926851`, `$TMPDIR/locb one -0.000427 0.055851 2.132873`,
  `$TMPDIR/vloc 60 80 30`, `$TMPDIR/locb max 30 50 60`, `$TMPDIR/locb sad 30 50 60`; what
  survives is one new maximum per charge besides the displaced background one;
- local cubic model, at most one new maximum: `$TMPDIR/loccub 2000 1`, `$TMPDIR/loccub 4000 3`;
- descent on delta_3, stalled at 0.0044, 0.016, 0.017 (session):
  `$TMPDIR/gw $R/gadD_m2.txt 3 600 1 1000 300`, `$TMPDIR/gw $R/w1.txt 3 400 2 500 300`,
  `$TMPDIR/gw $R/k2m2_M2_rand.txt 3 400 3 500 300`;
- survey of components and delta_(m+1), stopped after ≥ 4821 and ≥ 2431 configurations (session):
  `$TMPDIR/surv 2 2 20000 7 300 300`, `$TMPDIR/surv 2 3 8000 8 300 300`;
- far-field family, m = 2 histogram [1499, 1, ...]; m = 3 unfinished (session):
  `$TMPDIR/far 2 1500 1`, `$TMPDIR/far 3 1000 2`;
- Q < 0 survey (session): `$TMPDIR/qn 2 1 1500 1`, `$TMPDIR/qn 2 2 1500 2`,
  `$TMPDIR/qn 2 3 1000 3`; its m = 2 hit #1449 with the pair's charges set to
  (0.157, 0.0145) is `qneg_M1_m2` (M = 1, Q = -1.87e-3; made by `Set.lean`, see below):
  `$TMPDIR/cen $R/qneg_M1_m2.txt 0 20000 1`. Verifier C8: VALID (census, both seeds, branch to
  site 2: `$TMPDIR/pc $R/qneg_M1_m2.txt 20000 1 0 v 6000`, `$TMPDIR/fl $R/qneg_M1_m2.txt 6000`);
- statistics of Q and f at maxima (session): `$TMPDIR/stat 2 1 3000 5`,
  `$TMPDIR/stat 2 2 3000 6`, `$TMPDIR/stat 2 3 2000 7`;
- the verifier's planted search (session): `$TMPDIR/vsrch 1 3000 13 2000`,
  `$TMPDIR/vsrch 2 3000 11 2500`, `$TMPDIR/vsrch 3 2000 12 2500`.

**C6** [Conjecture] k = 2: M ≤ m; M(1, m) = 0, M(2, m) ≤ m, M(k, m) can reach m + k - 1 for
k ≥ 3. Verifier C9: UNCHECKED as a conjecture; its data recomputed; the local-model heuristic must
use the corrected C6. No program beyond those above.

**C7** [Float] The crest region K of gadD_m3 and m3c5 (m = 3) has 5 components, each injective
under the charge map, so "at most m lobes" fails. Verifier C7: VALID (N = 800, 1600, 3000, margin
1 and 4, zooms; at most one maximum per component).

    $TMPDIR/comp $R/gadD_m3.txt 1600 800; $TMPDIR/comp $R/m3c5.txt 400 800     # (session)
    $TMPDIR/kc $R/gadD_m3.txt 800 1.0; $TMPDIR/kc $R/gadD_m3.txt 1600 4.0      # verifier (session)
    $TMPDIR/kc $R/gadD_m3.txt 1600 1.0 6 3000      # samples per component (session)

## Smoke runs (19 December 2026, after the move)

Every kept file checks with `lake env lean -DwarningAsError=true` and compiles. One command per
program, on the records here:

- `cen gadD_m2 0 10000 1`: M = 2, S = 5, PH true, as in the scout's validation log; the last two
  digits of minEigRatio and min|W|/Wabs differ from that log, but equal the output of the scout's
  own binary today. `cen m3c5 0 20000 1 v` equals the scout's binary on the `CFG` file.
  `cen tri_0.003 0 20000 1`: M = 3, PH true.
- `pc tri_0.003 30000 2 0 q 0` and `pc k3m1_M3 30000 2 0 q 0`: equal to the verifier's logs.
  `pc k1_a`, `pc k1_c` (6000 1 0 q 3000): M = 0.
- `walk 3 1 21 30 200 400 1`: the first line (step 25, M = 2) equals the scout's log.
- `pit gadD_m2`: equals the scout's log `pit_gadD_m2.txt`.
- `gad k3m1_M3 1`: the first lines equal the log, and the file written equals `k3gad_m2`.
- `flow gadD_m2`: both maxima go to site 2.
- `srch rand 2 2 2 101 160 320`: the first configuration equals the scout's log.
- `addscan base1` at the first centre with 12 radii, 1 angle, 1 charge: the first line equals the
  scout's log.
- `loc 3000`: equal to the scout's log. `loccub 100 3`: the line for sample #69 equals the log.
- `gw gadD_m2 3 20 1 1000 300`: the start and step-20 lines equal the log.
- `surv 2 2 83 7 300 300`: the line for #82 equals the log.
- `far 2 30 1`, `qn 2 1 30 1`: equal to the scout's binaries on the same commands (the logs hold
  only the full runs).
- `stat 2 1 20 5`: the first minima equal the log.
- `comp gadD_m3 1600 800`: 5 components, per-component multiplicity 1, total 3.
- `fl gadD_m2 6000`: equal to the verifier's binary, and to its log up to line breaks.
- `kc gadD_m3 800 1.0`: equal to the verifier's log.
- `vloc 60 80 30`: equal to the verifier's log (histogram [124959, 19040, 1]).
- `locb one -0.015811 0.121819 1.926851`: maxima at |w| = 6.62 and 1.76, as reported.
- `vsrch 1 3 13 2000`: the first configuration equals the verifier's log.

## Left behind

Programs, in `max.WlR6PDap`:

- `Census3D.lean`: identical to `max.PWmZR56p/Census.lean`, now `../../Census/Census.lean`.
- `Rast.lean` (the first raster, before the log-edge cap), `Chk.lean` (raster plus a 5 × 5 jitter
  census, a manual check), `Info.lean` (bounding boxes of component images), `Dlt.lean` (delta_T
  of one file; the same code is in `OverlapDescent` and `ComponentSurvey`), `Lam.lean` (a scaling
  path), `Scan.lean` (two-parameter scans): no claim cites their output.
- `Set.lean` (`setc FILE ALPHA BETA NS`: census with the pair's charges replaced, printing the
  `CFG` line): it wrote `qneg_M1_m2` from `qn_m2_1449.txt`; the record is kept and `PlanarCensus`
  checks it.
- `Mb.lean`, `Tm.lean`, `Tm2.lean`, `Tm3.lean`, `TmC.lean`, `TimeC.lean`, `TimeMain.lean`: timing
  tests of the `Float` literal trap described in the report.
- The parts the programs were concatenated from (`Lib.lean`, `RastLib.lean`, `RastLibC.lean`,
  `DeltaLib.lean`, `R2.lean`, `R3.lean`, `EvalR.lean`, `RandCfg2.lean`, `VerMain.lean`, every
  `*Main.lean`, `MB.lean`), `build.sh`, `addscans.sh` (its commands are above), `.c` files and
  binaries.

Programs, in `max.lXX9Hzzk`: the parts `PLib.lean`, `*Main.lean`, `LocB.lean`, `KCore.lean` (the
charge map, already in `Sr.lean`), the empty `LocHead.lean`, `mk.sh`, `runall.sh`, `runasc.sh`
(their commands are above), `.c` files and binaries.

Logs, not copied: every claim above is rerun by a deterministic command (fixed seeds), and runs
the scout stopped by hand reproduce as prefixes of the same command, with the stopping points
stated in its report. In `max.WlR6PDap`: `valid.txt`, `base1_census.txt`, `c3d_*.txt`,
`pit_*.txt`, `gad_k3.txt`, `walk_*.txt`, `rand_k2m2.txt`, `add_*.txt`, `loc.txt`, `loc.time`,
`loccub.txt`, `gw_*.txt`, `surv_*.txt`, `far_m2.txt`, `far_m3.txt` (empty), `qn_m*.txt`,
`stat_m*.txt`, `scan_*.txt`; in `max.lXX9Hzzk`: `out/`, `asc/`, `flow_k2.txt`, `flow_lat.txt`,
`kcomp.txt`, `ksamp.txt`, `loc_out.txt`, `locb_scan.txt`, `srch_m*.txt`, `files.txt`,
`runall.log`, `runasc.log`.

Configurations not copied: `k2m2_M2_walk.txt` (the four M = 2 finals of the k = 2, m = 2 walk;
the claims use only `w1`, its second line), `k3m2_finals.txt` (finals of the k = 3, m = 2 walk,
cited by no claim), `qn_m2_1449.txt` (the Q < 0 survey's hit at its sampled charges, superseded
by `qneg_M1_m2`).
