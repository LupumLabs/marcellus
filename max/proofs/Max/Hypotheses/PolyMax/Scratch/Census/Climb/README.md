# Climb: configurations with 2m − 1 crests (fifteenth session)

Research agents of the fifteenth session (19 December 2026) searched for configurations of two
negative charges and m positive ones with as many crests as possible: light equilibria
(W = Σ q_i / r_i³ ≤ 0) with exactly two negative Hessian eigenvalues, counted as u-points
u = (1/ρ_a, 1/ρ_b). They found 2m − 1 crests for m = 1, …, 5 by a cascade of ever smaller
charges, in coplanar form (m3c5, m4c7, m5c9, m5c9b) and in general position (m3g5, m4g7,
m4g7b, m5g9, m5g9b). All evidence is Lean `Float` output: no claim here is proved.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.qJM8pI2z`: the climb agent (adversarial search for
  many crests). Report: `reports/Climb.txt`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.260RWj9J`: its verifier, an independent census
  program run on the agent's 13 records. Report: `reports/ClimbCheck.txt`.

The reports keep the paths of those directories and the agent's file names (`./check`,
`rec2.txt`, `out/...`); the tables below give the new places. The agent built each binary by
concatenating a shared library `Lib.lean` (and `Ghost.lean`, `CheckC6.lean`) with a driver;
each program here is one such concatenation, with the library inlined as it was compiled for
that binary. Three library versions were in use: the final one (in `Check.lean`,
`Heights.lean`, `Grid.lean`), the early one (in `Scan.lean`, `Add.lean`, `Search.lean`,
`Climb.lean`) and the early one with 60 Newton steps (in `SymClimb.lean`); the module docstrings
say which.

## Programs

| file | agent's binary | backs |
| --- | --- | --- |
| `Check.lean` | `check` | C1, C2, C3, C4, C5 (`Float` part), C10 |
| `Heights.lean` | `heights` | C1, C2, C3 (general position), C6 |
| `Grid.lean` | `grid2` (driver also in `grid`) | C6, C8 (d), (e) |
| `Scan.lean` | `scan` | C4 |
| `Add.lean` | `add` | C7 |
| `Search.lean` | `search` | C8 (a) |
| `Climb.lean` | `climb` | C8 (b) |
| `SymClimb.lean` | `symclimb` | C8 (c) |
| `Verify.lean` | verifier's `v` | K1, K2, K3 |

Build all nine from `proofs/` (binaries in `$TMPDIR`, never in the tree):

```
C=Max/Hypotheses/PolyMax/Scratch/Census/Climb
LEANC=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc
for p in Check:check Heights:heights Grid:grid Scan:scan Add:add Search:search \
    Climb:climb SymClimb:symclimb Verify:v; do
  lake env lean -c $TMPDIR/${p#*:}.c $C/${p%%:*}.lean &&
    $LEANC -O2 $TMPDIR/${p#*:}.c -o $TMPDIR/${p#*:}
done
R=$C/records
```

The commands below assume `C`, `R` and these binaries.

## Records

`records/records.txt` holds the 13 records of the inquiry as `CFG` lines (sites `x y z q`, the
two negative charges first, a label after `#`); the verifier's input `recs.txt` was the same
file. Lines 0–12: m2 record k=11663, its flat form, m3 cop 5 (m3c5), m3g5 at heights 1e-5 and
1e-4, m4 cop 7 (m4c7), m4g7 at heights 1e-6 and 1e-7, m4g7b (1e-5), m5 cop 9 (m5c9), m5 cop 9 on
the sibling ridge (m5c9b), m5g9 (1e-8), m5g9b (1e-7). The agent's commands read the same lines
from smaller files, copied as they were: `cop_and_rec.txt` (lines 0, 1, 2, 5), `rec.txt`
(line 0), `m3c5.txt`, `m3g5.txt`, `m4c7.txt`, `m4g7.txt`, `m4g7b.txt`, `m5c9.txt`, `m5c9b.txt`,
`m5g9.txt`, `m5g9b.txt`, and three inputs not in `records.txt`: `rec2.txt` (the flat m = 2
record and the base m = 1), `lb.txt` (the lifted base, m = 1) and `m3_4.txt` (two m = 3
configurations with 4 crests, from `add`).

The files `records/log_*.txt` are output logs of the agent (`out/*.txt` in the report), each
under 20 kB, kept because they are the only record of claims C7 and C8 and of the grid scans of
C6: `log_srch_*` (C8 (a)), `log_cl_*` (C8 (b)), `log_sc_*` (C8 (c)), `log_grid_*` (C6, C8 (d),
(e)) and `log_add_m3a_s11`, `log_add_m3b_s12` (C7). Trailing spaces, and the final blank line
of the grid logs, were stripped; nothing else was changed. The `CFG` lines of the records and
the logs are longer than 100 characters: the programs read one configuration per line.

## Claims

Labels are the agent's. The verifier's checks K1–K3 and its remarks are in
`reports/ClimbCheck.txt`. Every census line can be compared with the record blocks of
`reports/Climb.txt` (section RECORDS).

**C1** [Float] m = 3: 5 crests. m3c5 is coplanar with 3 strict in-plane maxima and 2 W = 0
mirror pairs; m3g5 (heights 1e-5 and 1e-4 · L) has 5 strict crests and passes the Morse check.
Verifier: confirmed (K1, record lines 2–4).
Program `Check.lean`, `Heights.lean`; records `cop_and_rec.txt` (line 2), `m3c5.txt`,
`m3g5.txt`.

```
$TMPDIR/check $R/cop_and_rec.txt 6000 2000
$TMPDIR/check $R/m3g5.txt 3000 2000
$TMPDIR/heights $R/m3c5.txt 0 800 4 1e-6 1e-5 1e-4 1e-3
```

**C2** [Float] m = 4: 7 crests. m4c7 is coplanar (4 maxima, 3 W = 0 pairs, 19 equilibria);
m4g7 and m4g7b (heights 1e-7, 1e-6, 1e-5 · L) have 7 strict crests, Morse true.
Verifier: confirmed (K1, lines 5–8).
Program `Check.lean`, `Heights.lean`; records `cop_and_rec.txt` (line 3), `m4c7.txt`,
`m4g7.txt`, `m4g7b.txt`.

```
$TMPDIR/check $R/m4g7.txt 6000 2000
$TMPDIR/check $R/m4g7b.txt 6000 2000
$TMPDIR/heights $R/m4c7.txt 0 1500 3 1e-9 1e-8 1e-7 1e-6
$TMPDIR/heights $R/m4c7.txt 0 1500 3 3e-6 1e-5 3e-5
```

**C3** [Float] m = 5: 9 crests, by two cascade branches (m5c9, new charge 1.0e-15; m5c9b, new
charge 1.4e-11), 24 equilibria each, coplanar identity true; m5g9 and m5g9b (heights 1e-8,
1e-7) have 9 strict crests, Morse true; smallest |W|/Σ|w| of a strict crest about 2e-7.
Verifier: confirmed (K1, lines 9–12, also with a dense census of seed 47).
Program `Check.lean`, `Heights.lean`; records `m5c9.txt`, `m5c9b.txt`, `m5g9.txt`, `m5g9b.txt`.

```
$TMPDIR/check $R/m5c9.txt 6000 2000      # likewise m5c9b.txt, m5g9.txt, m5g9b.txt
$TMPDIR/heights $R/m5c9.txt 0 2000 3 1e-9 1e-8 1e-7 1e-6
$TMPDIR/heights $R/m5c9b.txt 0 2000 3 1e-8 1e-7 3e-7 1e-6
```

**C4** [Float] The m = 2 record of the sixth session (k=11663) rechecked: 3 strict crests,
9 equilibria, degree and Morse true. It sits in a window of about 4% in its fourth charge: the
scan q4 · [0.8, 1.1] gives 1, 2, 3, 2 crests, with folds near ×0.975, ×0.99 and ×1.015.
Verifier: the record is confirmed (K1, lines 0 and 1); the window is not rechecked.
Program `Check.lean`, `Scan.lean`; records `rec.txt`, `rec2.txt`, `cop_and_rec.txt` (lines
0, 1). The agent kept no log of the scan.

```
$TMPDIR/check $R/rec.txt 6000 2000
$TMPDIR/scan $R/rec2.txt 0 3 q 0.8 1.1 30 1500
```

**C5** [Paper, short proof; Float for C6] For coplanar sites, Poincaré–Hopf on the plane with
poles gives S_all = M + mins + m + 1; with the coplanar identity n21 − n12 = 2 − [Q<0] + M − S
(C6 of the earlier inquiry `max.h4LwjGZz`, rechecked here on the six coplanar records) it gives
crests = M + (m − 1) + [Q<0] + (n21 + mins − S_heavy), so more than 2m − 1 crests in the
coplanar case needs M > m, Q < 0 or n21 + mins > S_heavy.
Verifier: the Poincaré–Hopf part is a correct short argument and its censuses agree with it;
the crest formula rests on the `Float` identity, so it is `Float` overall.
Program `Check.lean` (the `coplanar identity` lines; no program for the paper part); records
`cop_and_rec.txt`, `m5c9.txt`, `m5c9b.txt`; commands as in C1–C4.

**C6** [Float, mechanism] The cascade: each new charge, many orders smaller, sits beside the
saddle end of a very flat ridge of the previous cluster and adds one in-plane maximum (a fold)
and one W = 0 mirror pair of crests; 5m − 1 equilibria with M = m and n12 = m − 1. Heights keep
one strict crest of each pair; the other becomes heavy of index 2.
Verifier: the records' counts (M = m, n12 = m − 1, 5m − 1 equilibria) are confirmed by K1; the
mechanism is not checked separately.
Program `Grid.lean` (steps found as grid points), `Check.lean`, `Heights.lean`; records
`rec2.txt`, `m3c5.txt`, `m4c7.txt`, `log_grid_rec_cluster.txt` (→ m3c5),
`log_grid_m3c5_fine.txt` (→ m4c7), `log_grid_m4c7_s4.txt` (→ m5c9),
`log_grid_m4c7_s1.txt` (→ m5c9b).

```
$TMPDIR/grid $R/rec2.txt 0 -1.8 -0.9 19 -1.0 0.3 19 -13 -5 9 300 0
$TMPDIR/grid $R/m3c5.txt 0 -1.45 -1.40 21 -0.52 -0.47 21 -25 -19 7 300 0
$TMPDIR/grid $R/m4c7.txt 0 -1.4215 -1.4207 17 -0.5024 -0.5016 17 -35 -33 5 300 0
$TMPDIR/grid $R/m4c7.txt 0 -1.4445 -1.4335 23 -0.4920 -0.4835 18 -26 -23 4 300 0
```

The first two ran with the agent's earlier `grid` binary (no polishing step in Newton), the last
two with `grid2`, which is `Grid.lean`. `log_grid_m3c5_fine.txt` holds 6 of the 7 layers.

**C7** [Float] Lifting alone (a small charge at a good light saddle) gives m + 1: 4 crests at
m = 3 from the record (3000 random additions), 5 at m = 4 from a 4-crest m = 3 configuration.
Verifier: not rechecked.
Program `Add.lean`; records `rec.txt`, `m3_4.txt` (the 4-crest m = 3 configurations found),
`log_add_m3a_s11.txt`, `log_add_m3b_s12.txt` (the m = 4 runs). The logs of the m = 3 runs
(`add_rec_z1_s1`, `add_rec_z2_s2`, 41 and 28 kB) were not copied.

```
$TMPDIR/add $R/rec.txt 0 1500 400 1 1      # and seed 2, zmode 2
$TMPDIR/add $R/m3_4.txt 0 1500 400 11 1    # log_add_m3a_s11; line 1, seed 12, zmode 2: m3b
```

**C8** [Float, negative] No search found more than 2m − 1: (a) annealing (6 chains) lost the
record structure; (b) surrogate climbs (6 chains) stayed at their start; (c) the mirror-symmetric
family gave at most 2; (d) one-charge additions to the lifted base gave 2 at m = 2;
(e) one-charge grids gave at most 5 at m = 3 (2 grids), 7 at m = 4 (5 grids), 9 at m = 5
(3 grids).
Verifier: not rechecked.
Programs and logs:
(a) `Search.lean`, `rec.txt`, `log_srch_m3_s{1,2,3}.txt`, `log_srch_m4_s{4,5,6}.txt`;
(b) `Climb.lean`, `rec.txt` (flat, mode 1), `rec2.txt` (cop, mode 0),
`log_cl_m{2,3,4}_{cop,flat}_s*.txt` (seeds 21–26);
(c) `SymClimb.lean`, `log_sc_{cp,pp,cpp,pc}_z*_s*.txt` (seeds 1–6, zmode in the name);
(d) `Grid.lean`, `lb.txt`, `log_grid_lb.txt` (7 layers of 20 rows);
(e) `Grid.lean`, `rec2.txt`, `m3c5.txt`, `m4c7.txt`, `log_grid_rec_{cluster,fine}.txt`,
`log_grid_m3c5_{fine,fine2,mid,mini,wide}.txt`, `log_grid_m4c7_{G1,s1,s4}.txt`. The report
does not give the commands of the grids mini, fine2, mid and wide; their logs give the y and le
values. All grids but `m4c7_s1` and `m4c7_s4` ran with the earlier `grid` binary.

```
$TMPDIR/search $R/rec.txt 0 3 1 4000 400 0.3 1          # seeds 1-3 m=3, seeds 4-6 m=4
$TMPDIR/climb $R/rec2.txt 0 2 21 3000 400 0.05 0        # cop: m=2,3,4 with seeds 21,23,25
$TMPDIR/climb $R/rec.txt 0 2 22 3000 400 0.05 1         # flat: seeds 22,24,26
$TMPDIR/symclimb cp 1 3000 300 0.05 0 150               # see the log names for the others
$TMPDIR/grid $R/lb.txt 0 -0.05 1.0 22 0.5 1.8 20 -14 -6 9 300 0
$TMPDIR/grid $R/rec2.txt 0 -1.62 -1.26 37 -0.90 -0.34 29 -14.5 -11.5 4 250 0
$TMPDIR/grid $R/m4c7.txt 0 -1.4218 -1.4202 17 -0.5040 -0.5015 17 -36 -28 5 300 0   # G1
```

**C9** [Conjecture] c(m) ≥ 2m − 1 for every m, by continuing the cascade (double precision
limits it to about m = 5 or 6); 2m − 1 may be the true maximum.
Verifier: correctly labelled a conjecture; 2m − 1 is a lower bound found by search.
No program.

**C10** [Float] The records have 9, 14, 19, 24 equilibria for n = 4, 5, 6, 7 sites: (n − 1)² for
m = 2, 5m − 1 < (n − 1)² for m ≥ 3.
Verifier: confirmed (K1).
Program `Check.lean`; records as in C1–C4; commands as there.

### The verifier's checks

**K1** [Float] All 13 records reproduce with the verifier's own census, with seeds 11 and 23,
after a rigid motion, scaling and charges × 3 (seed 31), and densely for m = 5 (seed 47, lines
9–12): same equilibria, index split, light/W0/heavy split and crest u-count, degree check true,
coplanar identity true, Morse true with no 4-D points off R³, minRatio equal to the agent's to
9 digits.
Program `Verify.lean`; record `records.txt`.

```
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12; do
  $TMPDIR/v $R/records.txt 2000 2000 11 plain $i
  $TMPDIR/v $R/records.txt 5000 4000 23 plain $i
  $TMPDIR/v $R/records.txt 2000 2000 31 rot $i
done
for i in 9 10 11 12; do $TMPDIR/v $R/records.txt 10000 8000 47 no4 $i; done
```

**K2** [Float] The 4-D solver is validated: on the flat m = 2 record it finds the circle
z² + t² = 0.0669928² of 4-D equilibria through the off-plane W = 0 crest pair, so the
"0 off-R³ points" of K1 is a real negative. Program `Verify.lean`; record `records.txt`
(line 1); the verifier kept no output.

```
$TMPDIR/v $R/records.txt 300 300 5 force4 1
```

**K3** [Float] No mistake in the records: every equilibrium is at least 4e-5 from a site and
certified by a Kantorovich number at most 1e-5, no duplicates (smallest separation 7e-6), no
degenerate crest (smallest ratio 0.00998, m5c9b and m5g9b), the weakest strict crest has
W/Σ|w| = −1.7e-7, far above the `Float` error. Program `Verify.lean`; record `records.txt`;
commands of K1.

## Smoke runs after the move

Run from `proofs/` with the binaries built as above, on the records here:

- `check $R/m3c5.txt 6000 2000`: crest block, equilibria and identity as in the report (14
  equilibria, crestU 5, strictU 3, identity true); converged counts and hits differ slightly
  (2742 vs 2739) because the report's `check_cop_rec` log was made by a `check` binary built
  before the final library fix. `check $R/m3c5.txt 1000 0` agrees byte for byte with the agent's
  final `check` binary.
- `heights $R/m3c5.txt 0 800 2 1e-6`: the first four lines of `heights_m3c5` (two seeds at
  H = 1e-6, 5 strict crests each, the same `CFG` lines); identical to the agent's binary.
- `grid $R/m4c7.txt 0 -1.4215 -1.4207 17 -0.5024 -0.5016 17 -35 -34.5 2 300 0` (the first two
  layers of the m5c9 grid, same seeds): identical to the first 45 lines of
  `log_grid_m4c7_s4.txt`, with the new best 9 at x = -1.421, y = -0.502, le = -34.5.
- `scan $R/rec2.txt 0 3 q 0.8 1.1 30 1500` (the report's command): crest counts 1 up to
  ×0.968, 2 at ×0.979, 3 from ×0.989 to ×1.010, 2 from ×1.021, as in C4; identical to the
  agent's binary.
- `add $R/m3_4.txt 0 100 400 11 1` (100 of the 1500 trials): the lines up to trial 36 of
  `log_add_m3a_s11.txt` (5 crests at m = 4).
- `search $R/rec.txt 0 3 1 201 400 0.3 1`, `climb $R/rec2.txt 0 2 21 101 400 0.05 0`,
  `symclimb cp 1 101 300 0.05 0 150` (fewer steps): the same lines as the first lines of
  `log_srch_m3_s1.txt`, `log_cl_m2_cop_s21.txt`, `log_sc_cp_z0_s1.txt` up to the cut.
- `v $R/records.txt 2000 2000 11 plain 2`: identical to the verifier's `out/s1_2.txt` (record
  line 2 of K1).

## Left behind

- Agent sources folded into the programs here: `Lib.lean`, `Ghost.lean`, `CheckC6.lean` and
  the drivers `Check`, `Heights`, `Grid`, `Scan`, `Add`, `Search`, `Climb`, `SymClimb.lean`;
  their concatenations `*.lean` in lower case, the `.c` files, the binaries and `build.sh`.
- `grid` (old library) and its source: superseded by `grid2` (`Grid.lean`); same driver.
- `ClimbMoves.lean`: an alternative move set, not in any binary.
- `Sym.lean` / `sym`: the random sampler of the symmetric family, behind no claim (C8 (c) used
  `symclimb`).
- `GD.lean`, `GD2.lean`, `GT.lean`, `GT2.lean` and their binaries: tests of the ghost search,
  behind no claim.
- `report_head.txt`: an early partial copy of the report.
- Records not read by any command of the report: `rec3.txt`, `rec4.txt` (flat record with q4
  scaled), `quad.txt`, `m4try.txt`.
- Logs not copied: the `check_*` logs (their blocks are in the report), the `heights_*` logs
  (the records they produced are in `records.txt`), `add_rec_z1_s1`, `add_rec_z2_s2`,
  `add_flat_z0_s3` (over 20 kB), `add_base_z0_s4` (a run on the base m = 1, behind no claim),
  and the verifier's `out/` (its summaries are in its report).
