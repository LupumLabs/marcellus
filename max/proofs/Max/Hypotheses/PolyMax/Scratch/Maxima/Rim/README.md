# Rim: round two of the attack on M ≤ m, through the Lean machine `Rim.injOn`

Fifteenth session (19 December 2026), round two. The question: does T1 (injectivity of the charge
map F = (alpha, beta) on the lobe K of a one-sided configuration with m positive charges) follow
from `Rim.injOn` of `Max.Hypotheses.PolyMax.Offplane.Three.Rim`, as it does for m = 1? The answer
found here: no, the hypothesis `turns` of `Rim.injOn` is false for m = 3 (configurations B2, B3
and the exact limit B1). Two repairs are proposed, each with a Lean half: `Rim.injOn_of_lines`
(one normal per point, `RimLines.lean`) and injectivity from concavity along the chords of the
chart u = (1/r_a, 1/r_b) (`ChordInj.lean`); the hypotheses they need (`line`, chord concavity CC)
are open. Everything else here is a Lean `Float` program whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.NIYItRdl`: the prover. `REPORT.txt` (now
  `reports/Rim.txt`); `ChordInj.lean` (now `ChordInj.lean`); Float programs built by `build.sh`,
  which concatenates parts into `X.lean` (or `XB.lean`) and compiles it: the shared parts
  `Base.lean` (configurations, Kelvin frame, jets), `Homo.lean` (zero of Xi by homotopy),
  `Parse.lean`, `Gen.lean` (generators of modes 4 to 7), `WrapHalf.lean`, `ConeLib.lean` (the disc
  model) and one main part per program; the batch scripts `runbatch.sh`, `rundent.sh`,
  `rundent2.sh`, `runchord.sh`, `runadv.sh`; output logs.
- `/Volumes/helio-clytie/scratch/max/tmp/max.oLBHV4sy`: the adversarial checker. `REPORT.txt`
  (now `reports/RimCheck.txt`); `V.lean` (own code; the binary `v11` is the final file, `v` and
  `v6` were builds of earlier states of it); `RimLines.lean` (now `RimLines.lean`); a copy of
  `ChordInj.lean`; the scripts `run1.sh` ... `run5.sh`; output logs.
- Records read by the commands but kept elsewhere: the test beds `gadA_m3`, `gadB_m3`, `gadC_m3`,
  `gadD_m4` of `max.Img9lYq6` and `m3c5`, `m4c7`, `m5c9b` of `max.qJM8pI2z` (read by `run5.sh`).
  They are copied into `records/beds/` unchanged (other inquiries hold the same beds).

## Files

Lean proofs (checked with `lake env lean -DwarningAsError=true`; axioms of the main theorem
propext, Classical.choice, Quot.sound):

| file | source | content |
| --- | --- | --- |
| `ChordInj.lean` | prover's `ChordInj.lean` | L-chord: `ne_of_chord`, `injOn_of_chords` |
| `RimLines.lean` | checker's `RimLines.lean` | S-lines: `Rim.injOn_of_lines` |

`ChordInj.lean` imports the library module `Max.Hypotheses.PolyMax.Offplane.Three.Line` and is
the source file with a namespace. `RimLines.lean` is a copy of lines 1 to 599 of the library file
`Offplane/Three/Rim.lean` plus the new theorem. It could not be rewritten to import the library
module: the proof uses the private lemmas `side_choice`, `Rim.hasLine`, `Rim.crit`,
`Rim.cusp_crit` and `Rim.finish` of that file. So the copy is kept in the scratch namespace, with
its own structure `Rim` (a copy of the library's, not the same declaration). It imports the
library modules `Line`, `Fold` and `Phase` of `Offplane/Three`, as the library file does.

Programs (each self-contained: the parts it was built from are inlined in the order `build.sh`
concatenated them; nothing is changed but the namespace, the name `run` for the old `main`, a
top-level `main` that calls it, and wrapped lines: a long string literal is split into literals
joined by `++`, a long comment into several):

| file | binary | built from | role |
| --- | --- | --- | --- |
| `Fold.lean` | `fold` | Base, Homo, FoldMain | fold loops of random families |
| `FoldOne.lean` | `foldone` | Base, Homo, FoldOne | fold loop of one configuration |
| `ConeVal.lean` | `coneval` | Base, ConeLib, ConeVal2 | disc model against physics |
| `ConeSearch.lean` | `conesearch` | Base, ConeLib, ConeSearch3 | hill-climbing in the disc model |
| `Dent.lean` | `dent` | Base, Homo, Parse, Gen, Dent3 | loop and image, formula-free tests |
| `DentVal.lean` | `dentval` | Base, Homo, Parse, WrapHalf, DentVal | gauge formula check |
| `Convex.lean` | `convex` | Base, Homo, Parse, Convex | convexity of K in u and in x |
| `Chord.lean` | `chord` | Base, Homo, Parse, Gen, Chord | chord concavity (CC) |
| `ChordVal.lean` | `chordval` | Base, ChordVal | the chord formula check |
| `ChordAdv.lean` | `chordadv` | Base, Homo, Parse, Gen, ChordAdv | adversarial search on CC |
| `Verify.lean` | `v` | the checker's `V.lean` | all the checker's computations |

Final versions only. `ConeVal.lean` is the source's `coneval2` (the checks of `coneval` plus the
gauge term and the boundary masses). `ConeSearch.lean` is `conesearch3`; it runs the commands of
`conesearch` and `conesearch2` with the same numbers (one more output line, the boundary masses,
than `conesearch`; the first version read RMAX * 1000 as sixth argument, but the commands of the
report use only its default, RMAX = 0.999, which is the default here too). `Dent.lean` is `dent3`;
it runs the commands of `dent` and `dent2` with the same numbers, plus the least
(gc - T_c) / (gc + T_c) at the cusps on two lines. `Verify.lean` is the final `V.lean`; its `adv`
prints more digits and the centre where `v6` printed five digits (same values).

Records (`records/`): configurations are rows `x y q` of the positive charges, the negative sites
being a = (-1, 0), b = (1, 0); comments after `#`. Commands read them through
`cfg() { sed -e 's/#.*//' -e 's/^CFG//' "$1"; }`, which also turns a bed (rows `x y z q` or one
`CFG` line, negative sites first) into the arguments of `v bedlocal`.

- `b2.txt`, `b3.txt`: the counterexamples B2 and B3 to `turns` (R-turns).
- `b1_s052.txt`, `b1_s058.txt`, `b1_s062.txt`: B1 at depth 0.001 for s = 0.52, 0.58, 0.62
  (B1-exact).
- `c9_nonconvex_u.txt`: the charge of C9, a lobe not convex in the chart u (R-convex-u), with the
  checker's witness in the comments.
- `c8_nonconvex_x.txt`: the checker's counterexample to C8 (convexity of K in the x-plane), with
  its three points in the comments.
- `beds/`: the seven beds of `run5.sh`, unchanged.
- `adv0m3_log.txt`: a log (0.8 kB, trailing spaces stripped), the only record of the checker's
  climbs of the least T_c with m = 3 from generic starts (F-m2, "they did not rediscover T_c < 0
  for m = 3"): `v adv 0 3 3 NITER SEED 0 NP`, the number of steps, the seed and NP not recorded.

Reports: `reports/Rim.txt` (prover), `reports/RimCheck.txt` (checker), verbatim apart from
trailing spaces; long lines are kept as written. Paths in the reports name the source directories;
`./x` there is `$B/x` here, and the checker's `./v`, `./v6`, `./v11` are all `$B/v`.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
F=Max/Hypotheses/PolyMax/Scratch/Maxima/Rim; R=$F/records; B=$TMPDIR/rim; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
cfg() { sed -e 's/#.*//' -e 's/^CFG//' "$1"; }
lake env lean -DwarningAsError=true $F/ChordInj.lean
lake env lean -DwarningAsError=true $F/RimLines.lean
lake env lean -c $B/dent.c $F/Dent.lean && $L/leanc -O2 $B/dent.c -o $B/dent
```

and the same for every program with the binary name of the table. In the commands below a binary
`x` is `$B/x`.

## Claims

The ids are those of the checker (`reports/RimCheck.txt`); the prover's labels are Paper, Sketch,
Float, Lean, Refuted, and "verdict" is the checker's. A Paper claim has no program of its own;
the programs listed are its float checks. Section numbers refer to `reports/Rim.txt`.

- **R-turns** (Refuted; valid). `turns` of `Rim.injOn` is false for one-sided sums with m = 3: on
  the frontier loop of B2 the kernel direction of Hess_u P turns back by 8.09e-4 rad (sections 0,
  3). B2: `foldone 720 24 $(cfg $R/b2.txt)` (one zero of Xi, 3 cusps, T_c/scale = -1.454e-2 at
  psi = 0, x = (0, 1.72627)); `dent one 1440 1 $(cfg $R/b2.txt)` (backward -8.08819e-4; 97
  backward secant steps, sum -8.08808e-4; cusp images; no self-crossing). B3:
  `dent one 2880 1 $(cfg $R/b3.txt)` (min T_c/scale -0.1326, backward 2.611e-2, 349 steps), found
  by `conesearch 5 3 30 4000 23`. B4 (frequency): `dent batch 3 150 1 5 720`,
  `dent batch 3 400 45 5 720`, the six lines of `rundent.sh` (`dent batch 3 400 41 4 720`,
  `4 400 42 4`, `5 300 43 4`, `2 400 44 4`, `3 400 45 5`, `6 200 46 4`) and of `rundent2.sh`
  (`dent batch 2 300 91 7 720`, `3 300 92 7`, `4 300 93 7`, `5 200 94 7`, `3 300 95 6`,
  `5 200 96 6`); random families, none: the 14 lines of `runbatch.sh`, `fold M N S MODE 360 100 0`
  with (M N S MODE) = (2 300 21 0), (2 300 22 1), (2 300 23 2), (2 300 24 3), (3 300 31 0),
  (3 300 32 1), (3 300 33 2), (5 200 51 0), (5 200 52 1), (5 200 53 2), (8 150 81 0),
  (8 150 82 2), (12 100 121 0), (12 100 122 3); adversarial: `conesearch 3 2 40 4000 7`,
  `conesearch 3 2 60 8000 33 10` (2 atoms, no failure; the runs with 3 and 4 atoms are not
  recorded). B5 (gauges and the support function relative to a cusp): the same `dent one` runs.
  Check: `v one 1440 1 $(cfg $R/b2.txt)`, `v one 2880 1 $(cfg $R/b3.txt)`; the gauges (`run1.sh`):
  `v one 2880 0 $(cfg $R/b3.txt)`, the same with P = -1, and `v one 1440 P $(cfg $R/b2.txt)` for
  P = 0, -1, 3; frequency (`run4.sh`): `v batch M NCFG SEED MODE 360 40 12 0` for (M NCFG SEED
  MODE) = (1 300 21 0), (1 300 22 3), (1 200 23 5), (1 200 24 4), (2 300 31 0), (2 300 32 1),
  (2 300 33 3), (2 200 34 5), (2 200 35 4), (3 300 41 0), (3 300 42 1), (3 300 43 6),
  (3 200 44 3), (3 200 45 5), (4 200 51 1), (4 200 52 0), (4 200 53 6), (5 200 61 0),
  (5 150 62 1), (5 150 63 5), (8 100 71 0), (8 100 72 1), (12 60 81 0), (2 200 91 2),
  (3 200 92 2), (5 150 93 2).
- **B1-exact** (Paper, Float; valid). The limit with the two shallow charges on the segment:
  T_c = -(15/4 + (5/4)(2s - 1)) (1/4 - (5/4)(2s - 1)) < 0 for 1/2 < s < 3/5 (section 3, B1; the
  checker's own Paper derivation in its section 2). Float: `foldone 720 720 $(cfg $R/b1_s052.txt)`,
  the same on `b1_s058.txt` and `b1_s062.txt` (T_c/scale at the frontier point on the axis
  -5.62e-2, -1.48e-2, +1.73e-2). Check: `v b1 0`, `v b1 0.001`.
- **T1c** (Paper; valid). The local turning law of the kernel along the frontier: tangent
  t = P_kkn k - P_kkk n, theta' = T / |lambda|, image speed |lambda| P_kkk n, T = T_c times a
  positive factor (section 2). Check (`run2.sh`, `run5.sh`): `v local M 100 11 MODE` for (M MODE)
  = (1 0), (2 0), (3 0), (3 1), (3 6), (5 0), (3 2), (5 2), (2 2), (4 3), (4 4), (3 5), (8 2);
  `v bedlocal FLIP $(cfg $R/beds/X.txt)` for FLIP = 0, 1 and X = gadA_m3, gadB_m3, gadC_m3,
  gadD_m4, m3c5, m4c7, m5c9b.
- **A-frame** (Paper; valid). The frame calculus A1 to A4 and the jets of A2 (section 1). Float:
  `coneval 200 1` (the report's worst relative error 8.9e-13 is that of the first `coneval`; the
  final program also compares the gauge term and the boundary masses). Check: the `v local` runs
  of T1c (third derivatives in the chart u by differences).
- **Gauge** (Paper, Float; valid). The turning polynomial of (alpha^p, beta^p) o F is
  T_c + (1 - p) X (section 2). Float: `dentval 2880 x y q ...` (2877 points, agreement 1e-6 away
  from cusps; the configuration of that run is not recorded: on B2 and B3 `dentval 2880` compares
  2875 and 2879 points, worst deviations 5.7e-4 and 1.3e-3); `coneval 200 3` (gauge term and
  boundary masses, 5.3e-13). Check: the `v one` runs with P = 0, -1, 3 of R-turns.
- **G_N** (Sketch, Float; not judged separately, its numbers are rechecked under F-survive and
  C-cusp). gc = 3 f122² - f11 f2222 > 0 at the cusps makes them sharp; three cusps; the bound
  f2222 |f11| / (3 f122²) ≥ -0.5679 (conjecturally -46/81). Float: the `fold` and `dent` runs
  above; logs of the source not cited by the report (`cone_G.txt`): `conesearch 1 3 12 600 14`,
  `conesearch 1 4 12 600 15` (least G/scale 0.566, 0.562).
- **Delta_N** (Float-validated formula; not recomputed by the checker). The derivative of the
  chart Xi; det DXi < 0 on the closed lobe. Float: the `fold` runs (C2), `coneval`; logs of the
  source not cited by the report (`cone_D.txt`): `conesearch 2 2 30 3000 11`,
  `conesearch 2 3 30 3000 12`, `conesearch 2 4 30 3000 13` (least value 0.104, 0.193, 0.152).
- **Slot versions** (Sketch; not judged). T_a, T_b and the envelope point of the kernel lines.
  Printed by `fold`, `foldone`, `dent` (T_a, T_b > 0 > T_c on B2).
- **P-cara** (Paper; valid). Conic Caratheodory: G_N > 0 for every m iff for m ≤ 6, T_c > 0 for
  every m iff for m ≤ 5 (section 2, disc model). The symbol table of the disc model: `coneval`.
- **F-m2** (Float; valid as evidence). m = 2: T_c > 0 on every loop and in the adversarial search
  (C7). Float: the m = 2 lines of the `fold` and `dent` runs above; `conesearch 3 2 40 4000 7`,
  `conesearch 3 2 60 8000 33 10`. Check: the m = 1, 2 lines of `run4.sh` (`v batch`); the
  report's searches rerun (+6.14e-3, +5.23e-3) and 200 restarts with seed 77 (+3.6e-3, the other
  arguments not recorded); `run3.sh` (`v adv 0 2 4 500 101 1 120`, `v adv 0 2 4 500 102 0 120`,
  `v adv 0 2 3 500 103 5 120`); `v cone 2 20000 1 2000` (the checker's sampler, too weak to
  count); `records/adv0m3_log.txt`.
- **F-survive** (Float; false in one item). What holds in every test (section 4): C1 one lobe,
  C2 det DXi < 0, C3 three cusps, C4 sharp, C5 alpha, beta, level > 0, C6 no self-crossing of the
  image (T1 numerically, also where T_c < 0), C8 K convex in the x-plane. Float: the `fold`,
  `dent` runs above; `convex batch M NCFG SEED MODE NPSI` (598 loops, m = 1, 2, 3; the arguments
  are not recorded). Check: `run4.sh` (`v batch`, 4738 loops: three cusps, no self-crossing,
  alpha, beta > 0, gc > 0, min gc/(3 f122²) = 0.43212, min (gc - T_c)/(gc + T_c) = 0.5036); the
  climbs on gc/(3 f122²) of `run3.sh`, `v adv 4 3 3 400 131 1 180`, `v adv 4 4 3 400 132 0 180`
  (the checker's warning: values below 35/81 found there are noise). C8 is
  FALSE: `v convs 360 15 $(cfg $R/c8_nonconvex_x.txt)` (249 samples of x-chords outside the
  closure of K, witness of the comments of the record), `v g X Y $(cfg $R/c8_nonconvex_x.txt)` at
  the three points. The checker writes that the report's `convex` prints "loop failed" on this
  configuration: so it does with NPSI = 720 (the default of `convex batch`), but
  `convex one 1440 $(cfg $R/c8_nonconvex_x.txt)` traces the loop and finds 25 steps against the
  turning in the x-plane (7 with NPSI = 360).
- **F-anti** (Paper, Float; valid, the figures 0.21 and 0.07 not recomputed). `Moment.Anti` is a
  three-atom theory; its polynomials are not the N-atom quantities (relative difference 0.57 for T,
  0.21 for Delta): the last lines of the `fold` runs. Check: the ratio line of `v one` and
  `v batch` (9/4 for m = 1, in [-0.49, 10.7] for m ≥ 2).
- **R-convex-u** (Float; valid). C9: the lobe is not always convex in the chart u, already for
  m = 1. Float: `chord one 180 $(cfg $R/c9_nonconvex_u.txt)` (1387 of 386640 chord samples
  outside the closure of K), `convex one 1440` on the same record (46 steps against the turning in
  the chart u); the counts of loops with samples outside the closure of K in the `chord batch` runs
  of C-CC (the report's "17 of 198 loops for m = 1" comes from a run whose arguments are not
  recorded; `chord batch 1 200 61 0 60` gives 10 of 198). Check:
  `v chord 180 12 $(cfg $R/c9_nonconvex_u.txt)`
  (3038 of 193320 samples outside, witness of the comments), `v convs 180 12` on the same record
  (convex in the chart s = (r_a², r_b²)), the `v batch` runs.
- **C-cusp** (Sketch, Float; valid). C10: gc > T_c at a cusp is local strict convexity of u(K)
  there; min (gc - T_c)/(gc + T_c) = 0.64. Float: the `dent` runs (last field of the cusp line);
  `conesearch 7 3 NREST NITER SEED` (adversarial 0.50; the arguments are not recorded). Check: the
  `v batch` runs (14214 one-sided and 750 two-sided cusps: the middle of the short u-chord across
  the cusp against sign(gc - T_c), agree 14964, disagree 0), `run3.sh` (`v adv 2 3 4 400 111 1
  180`, `v adv 2 2 3 400 112 0 180`, `v adv 2 4 3 400 113 6 180`, `v adv 2 1 3 300 114 5 180`).
- **S-lines** (Sketch, Lean; valid). Repair (a): `Rim.injOn` with `turns` asked for one normal per
  point, the normal of the line through the point's image and a cusp image (section 5). Lean:
  `RimLines.lean`, theorem `Rim.injOn_of_lines`. Check of the hypothesis `line` on the
  counterexamples: `v one 1440 1 $(cfg $R/b2.txt)` and `v one 2880 1 $(cfg $R/b3.txt)` (the
  "line check" lines: 0 cutting lines for one cusp in each). Open: `line` is not proved.
- **L-chord** (Lean; valid). D1: d · H d < 0 along chords gives injectivity. `ChordInj.lean`,
  theorems `ne_of_chord`, `injOn_of_chords`.
- **P-CC-T1** (Paper; gap in scope). D2: (CC) implies T1; "it suffices to check CC for frontier
  pairs" needs the closure of K compact in H+ off the sites (round one V1 for one-sided sums). No
  program beyond C-CC.
- **C-CC** (Conjecture, Float; open, no counterexample). D3: P is concave along the chords of
  the chart u between points of K. Float: `runchord.sh`, `chord batch M N S MODE 60` for
  (M N S MODE) = (1 200 61 0), (1 200 62 1), (2 200 63 0), (2 200 64 1), (3 200 65 2),
  (3 200 66 5), (3 200 67 7), (4 200 68 7), (5 150 69 4), (3 200 70 6), (4 200 71 6),
  (5 150 72 6), (8 100 73 0), (2 200 74 7) (2396 loops); `chord one 180 $(cfg $R/b2.txt)`, the same
  on `b3.txt` (16110 chords each); `chordval` (the formula against second differences);
  `runadv.sh`, `chordadv M R I S MODE 24` for (M R I S MODE) = (3 8 800 11 7), (3 8 800 12 0),
  (2 8 800 13 7), (4 6 800 14 7), (1 8 600 15 0), (3 6 800 16 5), (5 5 800 17 4). Check: the
  chords of the `v batch` runs (44 million samples, largest normalised value -3.2e-4);
  `v chord 180 12 $(cfg $R/b2.txt)`, the same on `b3.txt`; `run3.sh` (`v adv 1 3 3 300 121 1 48`,
  `v adv 1 3 3 300 122 0 48`, `v adv 1 2 3 300 123 3 48`, `v adv 1 4 3 300 124 5 48`).
- **P-wall** (Paper; valid). D4: the wall form of the u-Hessian, sources inside the "triangle"
  concave on the quadrant. No program.
- **S-oneloop** (Sketch; gap). Section 7: one frontier loop through the chart Xi, gaps det DXi < 0
  for N atoms, compactness along the homotopy, the cusp count. Float: three cusps on all loops
  (the runs above).
- **S-tp** (Sketch; gap, discarded). D5: total positivity along geodesics bounds the critical
  points by 5. No program.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`; `#print axioms` on a copy outside
the tree gives propext, Classical.choice, Quot.sound for `injOn_of_chords` and
`Rim.injOn_of_lines`. Every program was compiled and run from `proofs/` with binaries in
`$TMPDIR`, and compared with the source binaries on the same arguments:

- Identical output: `foldone 720 24 $(cfg $R/b2.txt)`, `chordval`, `coneval 20 3` (source
  `coneval2`), `fold 2 4 21 0 360 100 0`, `conesearch 3 2 4 300 7` (`conesearch3`),
  `conesearch 5 3 3 300 23` (`conesearch2`), `dentval 720 $(cfg $R/b2.txt)`,
  `convex one 360 $(cfg $R/c9_nonconvex_u.txt)`, `chord one 40 $(cfg $R/b2.txt)`,
  `chordadv 3 1 20 11 7 24`, `dent one 1440 1 $(cfg $R/b2.txt)` and `dent batch 3 10 1 5 360`
  (`dent3`), `v one 1440 1 $(cfg $R/b2.txt)`, `v b1 0` (`v11`), `v bedlocal 1
  $(cfg $R/beds/gadA_m3.txt)`, `v batch 3 6 42 1 120 20 6 0` (`v6`), `v local 3 6 11 1` (`v`).
- Same numbers, one more output field or line: `conesearch 3 2 4 300 7` against `conesearch` (the
  boundary-mass line), `dent one 1440 1 $(cfg $R/b2.txt)` against `dent`, `dent batch 2 8 44 4
  360` against `dent`, `dent batch 3 10 92 7 360` against `dent2` (the field (gc - T_c)/(gc +
  T_c)); `v adv 2 2 1 20 112 0 60` against `v6` (more digits and the centre).
- Against the reports: `v one 1440 1 $(cfg $R/b2.txt)` reproduces the checker's `one_B2.txt` and
  adds the ratio and line-check lines; `dent one 2880 1 $(cfg $R/b3.txt)` (B3, as in section 3);
  `foldone 720 720 $(cfg $R/b1_s058.txt)` (T_c/scale -1.48e-2); `v convs 360 15
  $(cfg $R/c8_nonconvex_x.txt)` (249 samples, the witness); `v chord 180 12
  $(cfg $R/c9_nonconvex_u.txt)` (3038 of 193320, the witness); `v g` at the three points of each
  of the two records; `chord one 180 $(cfg $R/b3.txt)` (16110 chords, no sample outside K); the
  `v bedlocal` line is that of `bed_runs.txt`.

## Left behind

- The parts `Base.lean`, `Homo.lean`, `Parse.lean`, `Gen.lean`, `WrapHalf.lean`, `ConeLib.lean`
  and the main parts (`FoldMain.lean`, `FoldOne.lean`, `ConeVal2.lean`, ...) of the prover:
  inlined into the programs; `build.sh` and the batch scripts (their command lists are above).
- Earlier versions: `Dent.lean`, `DentB.lean`, `Dent2.lean`, `Dent2B.lean` (superseded by
  `Dent3`), `ConeSearch.lean`, `ConeSearchB.lean`, `ConeSearch2.lean`, `ConeSearch2B.lean`
  (superseded by `ConeSearch3`; `ConeSearchB` was built with an earlier `ConeLib` without `bary`
  and `gaugeX`), `ConeVal.lean`, `ConeValB.lean` (superseded by `ConeVal2`), `patch_val.txt`
  (the fragment that `ConeVal2` adds to `ConeVal`).
- The checker's copy of `ChordInj.lean` (identical to the prover's), `chordinj.out` and
  `rimlines.out` (the axioms, recomputed here), the scripts `run1.sh` ... `run5.sh` (their
  commands are above).
- The binaries and `.c` files of both directories (`v`, `v6`, `v11`, `V.c`, `V6.c`, `V11.c`
  included).
- Logs not copied (each is reproduced by the command of its claim, and its counts are in the
  reports): the prover's `fold_runs.txt`, `dent_runs.txt`, `dent2_runs.txt`, `chord_runs.txt`,
  `adv_runs.txt`, `cone_D.txt`, `cone_G.txt`; the checker's `one_B2.txt`, `one_B3.txt`,
  `local_runs.txt`, `bed_runs.txt`, `batch_runs.txt`, `adv_runs.txt`, `adv4.txt` (the
  `v adv 4 3 3 400 131 1 180` line of `adv_runs.txt` with more digits). The checker's
  `adv0m3.txt` is kept as `records/adv0m3_log.txt`.
