# Sides: the side count (S2), round two of the attack on M ≤ m

Fifteenth session, 19 December 2026, round two of the attack on M ≤ m: the number M of local
maxima, in their plane, of the potential of two negative and m positive coplanar charges. Target:
the side count (S2) M+ ≤ m+ + 1, where m+ counts the positive sites in H+ = {y > 0} ("near") and
M+ the maxima in H+. The prover reduced the step m+ → m+ + 1 to the pole family
f_q = f_0 + q / r_p: the maxima of f_q for all q at once are the max-arcs of the ridges of f_0 on
the circles about p, Q = r² ∂f_0/∂r decreases along each, and N(q) is the number of max-arcs whose
Q-interval contains q. S2 is neither proved nor refuted here. The algebraic kernels are in Lean
(`PoleKernel.lean`); every program is a Lean `Float` program whose output is evidence only.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.uQiZQVNJ`: the prover. `REPORT.txt` (now
  `reports/Sides.txt`); `PoleKernel.lean` (now `PoleKernel.lean`); Float programs built by `mk.sh`
  as concatenations of parts: `PLib.lean` and `KCore.lean` (unchanged copies of the round-one
  library), `Tools.lean`, `GamLib.lean` (the Gamma scan) and one `XMain.lean` per program; the
  records `equi.txt`, `gadB_far.txt`, `sym3.txt`, `chk3.txt`, `ex_1_0.txt`, `dep2.txt`; output
  logs.
- `/Volumes/helio-clytie/scratch/max/tmp/max.D2371qPZ`: the adversarial verifier. `REPORT.txt`
  (now `reports/SidesCheck.txt`); its own library `VLib.lean` with the mains `VMain.lean`,
  `VIdent.lean`, `VGrid.lean`, `VOpt.lean`, `VPiece.lean` (concatenated by `mk.sh` into `V.lean`,
  `V2.lean`, `V3.lean`, `I.lean`, `G.lean`, `O.lean`, `O2.lean`, `P.lean`); a copy of
  `PoleKernel.lean` with `#print axioms` and its log; the records `x4.txt`, `x4m.txt`; output
  logs.
- Records read by the commands but kept elsewhere: the beds `gadA_m2` ... `gadD_m5` of
  `max.Img9lYq6` and `m3c5`, `m4c7`, `m5c9b` of `max.qJM8pI2z` (13 beds; `gadB_m2` is the bed of
  F2). Copied into `records/beds/` unchanged.

## Files

`PoleKernel.lean` (namespace `Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.PoleKernel`): the
theorems `ridge_kernel` (P3), `well_det`, `well_kernel`, `well_fold` (P6), `model_radial` (P10).
Axioms: `propext`, `Classical.choice`, `Quot.sound` (checked again in this move). The source
imported `Mathlib.Tactic`; the file here imports six Mathlib modules. Statements and proofs
unchanged; one docstring rewrapped.

Programs (each self-contained: the parts it was built from are inlined, in the order `mk.sh`
concatenated them; nothing is changed but the namespace, the name `run` for the old `main`, a
top-level `main` that calls it, and lines over 100 characters wrapped, long `s!` strings split
into `++` pieces with the same text):

| file | binary | parts | role |
| --- | --- | --- | --- |
| `Gam.lean` | `gam` | G, GamMain | Gamma scan: one bed, random backgrounds |
| `Grid.lean` | `grid` | G, GridMain | pole positions on a grid |
| `Sym.lean` | `sym` | G, SymMain | symmetric backgrounds, axis poles |
| `Dump.lean` | `dump` | G, DumpMain | every ridge point, circle by circle |
| `Sep.lean` | `sep` | G, SepMain | census at q*, sign pieces |
| `Cen.lean` | `cen` | PLib, KCore, Tools, CenMain | census of one configuration |
| `Check.lean` | `v`, `v2`, `v3` | VLib, VMain | verifier: `chk`, `scan`, `rnd`, `mir`, `lvl` |
| `CheckIdent.lean` | `vi` | VLib, VIdent | verifier: `ident`, `orb`, `trace` |
| `CheckGrid.lean` | `vg` | VLib, VGrid | verifier: pole grid |
| `CheckOpt.lean` | `vo2` (`vo`) | VLib, VOpt | verifier: hill climb towards depth 3 |
| `CheckPiece.lean` | `vp` | VLib, VPiece | verifier: sign pieces of X4 |

G stands for the parts PLib, KCore, Tools, GamLib, in this order. `Check.lean` is the last build
`v3`; `v` and `v2` lacked the progress lines of `rnd`, and `v` also the optional NNEAR argument of
`lvl` (absent, the output is the same). `CheckOpt.lean` is `vo2`; `vo` shrank the step after 12
failures by 0.7 instead of after 40 by 0.8, so its run `./vo 5 150 ...` is not reproduced here.
All programs import nothing.

Records (`records/`, copied unchanged; `CFG` lines `x y z q ...`, one configuration per line,
except the beds `gad*`, which are rows `x y z q` with a `#` comment; negative sites first):

- `equi.txt`: the equilateral background (α = β = 1/(3√3), charge 1 at (0, -√3)) of F4, X1-X4.
- `gadB_far.txt`: the far background of the bed `gadB_m2` (F2, X2 (b)).
- `sym3.txt`: the configuration of F1 (M+ = 3, m+ = 2).
- `chk3.txt`: the four census lines of F4 (equilateral background with the poles (-1.042, 0.61)
  and (-1.038, 0.61) and their charges).
- `ex_1_0.txt`: the eight far backgrounds of the depth-2 poles of `gam rand 1 0 600 11 ...` (F3).
- `dep2.txt`: the 31 depth-2 cases of F9 (the 23 of F3 and 8 equilateral poles), background plus
  pole as the last site.
- `x4.txt`: the verifier's X4 and X2 (b) census lines (dep2 line 14 with its charge, the
  equilateral pole (0.5, 0.9), the bare equilateral background, the bed `gadB_m2` rounded);
  `x4m.txt`: the same with the near charge mirrored (P9).
- `beds/`: the 13 beds `gadA_m2`, `gadA_m3`, `gadA_m4`, `gadB_m2`, `gadB_m3`, `gadB_m4`,
  `gadC_m3`, `gadC_m5`, `gadD_m3`, `gadD_m5`, `m3c5`, `m4c7`, `m5c9b`.

Reports: `reports/Sides.txt` (prover), `reports/SidesCheck.txt` (verifier), verbatim apart from
trailing spaces and the final newline; their lines longer than 100 characters are kept. Paths in
the reports name the source directories; `../max.Img9lYq6/gadB_m2.txt` is now
`records/beds/gadB_m2.txt`.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
S=Max/Hypotheses/PolyMax/Scratch/Maxima/Sides; R=$S/records; B=$TMPDIR/sides; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $S/PoleKernel.lean
lake env lean -c $B/gam.c $S/Gam.lean && $L/leanc -O2 $B/gam.c -o $B/gam
```

and the same for every program, with the binary named by the file in lower case (`check`,
`checkident`, `checkgrid`, `checkopt`, `checkpiece` for the verifier's). In the commands below a
binary `x` is `$B/x`. The prover's `./gam`, `./grid`, ... are the same names; the verifier's `./v`,
`./v2`, `./v3` are `check`, `./vi` is `checkident`, `./vg` is `checkgrid`, `./vo`, `./vo2` are
`checkopt`, `./vp` is `checkpiece`. A record `X.txt` of a source directory is `$R/X.txt`.

## Claims

Labels of the prover: Paper, Lean, Float, Sketch, Conjecture, Refuted. "Verdict" is that of
`reports/SidesCheck.txt`. A Paper claim has no program of its own; the programs listed are the
verifier's float checks. The verifier numbers the Float claims differently: its F2 covers the
prover's F2 to F5 and F9, its F3 is the prover's F6, its F4 the prover's F7; the prover's F8 and
C3 have no verdict.

- **P1** (Paper; valid). Critical set of f_q: Θ = e'·∇f_0 = 0 and Q = r² e·∇f_0 = q. No program.
- **P2** (Paper; valid). Hessian of f_q in the frame (e, e'); necessary conditions at a maximum;
  no maximum next to the pole. Check: `checkident ident 40 5 2 0`, `ident 40 6 2 1`,
  `ident 40 7 2 2`, `ident 30 9 4 1`, `ident 30 10 1 1` (0 failures at 141 max-type points).
- **P3** (Paper, Lean kernel; valid). Ridge criterion: x is a maximum of f_q iff ridge point,
  r² G' = q and (r² G')' < 0. Lean: `PoleKernel.ridge_kernel`. Check: the `ident` runs above.
- **P4** (Paper; valid). Max-arcs, the count N(q) = number of max-arcs whose Q-interval contains
  q, depth = max_q N(q). Check: monotonicity of Q along every linked step in `check rnd`,
  `checkgrid` (0 violations).
- **P5** (Paper; valid). h' = 1/r, h'' > 0 along branches of maxima. Check: the `ident` runs.
- **P6** (Paper, Lean kernel; valid). Well family g_t = f_0 - (t/2) r². Lean:
  `PoleKernel.well_det`, `well_kernel`, `well_fold`. Check: the `ident` runs.
- **P7** (Paper; valid, the "equivalence" vacuous). B arcs from the old maxima, N_B ≤ M+(f_0).
  No program.
- **P8** (Paper; valid, one loose sentence outside the claim). Orbit space s = (r_a², r_b²),
  convexity of P, P_*. Check: `checkident orb 40 3 2 1`, `orb 40 4 3 0`, `orb 40 5 2 2`,
  `orb 30 6 5 1`.
- **P9** (Paper, identity; valid as an identity). Green decomposition. Check of the literal
  reading: `check mir 150 31 1`; `check chk $R/x4m.txt` (mirrored M+ = 1).
- **P10** (Paper, Lean kernel; valid). Anisotropic quadratic model, A arc between 2d/3 and ρ d.
  Lean: `PoleKernel.model_radial`. The verifier compared the window with the bed `gadB_m2` (its
  section 3, X3) and gives no command.
- **L1** (Lean; valid). `PoleKernel.lean`: `lake env lean -DwarningAsError=true
  $S/PoleKernel.lean` (exit 0; axioms `propext`, `Classical.choice`, `Quot.sound`).
- **F1** (Float; valid). S2 attained for m+ = 2: `cen $R/sym3.txt 0 4000` (m+ = 2, M+ = 3, 7 light
  saddles). Check: `check chk $R/sym3.txt 1`.
- **F2** (Float; valid). Bed `gadB_m2`, depth 2: `gam file $R/beds/gadB_m2.txt 0 3 0 1e-5 40 1.01
  1440`. Check: `checkident trace` (X2 (b)) and `check chk $R/x4.txt` (line 3).
- **F3** (Float; valid, verifier's F2 (a), (b)). Random far backgrounds, depth ≤ 2 in 19 044
  poles: `gam rand 1 0 600 11 12 600 1.03 1`, `gam rand 2 0 600 12 12 600 1.03 1`,
  `gam rand 3 0 400 13 12 600 1.03 1`; examples `cen $R/ex_1_0.txt i 3000`, i = 0, 1, 2, 4.
  Check: `check rnd 1 0 60 101 12 600 1.03`, `check rnd 2 0 60 102 12 600 1.03`,
  `check rnd 3 0 40 103 12 600 1.03`.
- **F4** (Float; valid, verifier's F2 (a), (e)). Pole grids on the equilateral background, depth
  never 3: `grid $R/equi.txt 0 -3 3 0.1 4 61 40 720 1.03 1e-3`, `grid $R/equi.txt 0 -1.4 -0.6 0.3
  1.9 81 33 720 1.03 1e-3`, `grid $R/equi.txt 0 -1.08 -0.94 0.5 0.75 71 26 900 1.02 1e-3`,
  `grid $R/equi.txt 0 -1.046 -1.030 0.59 0.63 5 5 3000 1.006 0.3 2`; census `cen $R/chk3.txt i
  3000`, i = 0..3. Check: `checkgrid $R/equi.txt 0 -1.046 -1.030 0.59 0.63 9 9 3000 1.004 0.3 3`,
  `check chk $R/chk3.txt`.
- **F5** (Float; valid, verifier's F2 (a), (d)). Symmetric backgrounds, axis poles, no off-axis
  arc: `sym 1 30 1 100 720 1.03`, `sym 2 40 21 60 720 1.03`, `sym 3 30 31 60 720 1.03`. Check:
  `checkgrid $R/equi.txt 0 0 0 0.03 8 1 60 1200 1.012 0.01 12`.
- **F6** (Float; valid, verifier's F3). Resolution of the scan: `gam rand 1 0 60 11 12 600 1.03 1`
  against `gam rand 1 0 60 11 12 2400 1.01 1`. Check: the verifier's `rnd` runs of F3.
- **F7** (Float; valid as a weak test, verifier's F4). m+ = 2: `gam rand 1 1 200 41 8 600 1.03 1`.
  Check: `check rnd 1 1 50 141 8 600 1.03`.
- **F8** (Float; no verdict). Saddles in H+ = M+ + 2 + m+ in the censuses of F1 and F4 (`cen`
  output above).
- **F9** (Float; valid, verifier's F2 (c)). Every depth-2 case has exactly two maxima:
  `sep $R/dep2.txt 31 2400 1.01 4000`. Check: `check scan $R/dep2.txt i 1 0 0 1e-4 40 1.012 2000
  2` for i = 0..30.
- **X1** (Refuted; valid). "At most two max-arcs": pole (-1.038, 0.61) on `$R/equi.txt` has three,
  with disjoint Q-intervals (the last `grid` run of F4); the interruption of the B arc:
  `dump $R/equi.txt 0 -1.038 0.61 0.55 1.6 1.02 1440` and `dump $R/equi.txt 0 -1.038 0.61 0.93
  0.985 1.0025 1440`. Check: `check scan $R/equi.txt 0 0 -1.038 0.61 0.3 3.0 1.003 4000 2` and
  the same with the pole (-1.042, 0.61).
- **X2** (Refuted; valid). "One max-arc per ridge branch", "one maximum per branch for one q":
  (a) the branch of X1 (`dump` above); (b) `dump $R/gadB_far.txt 0 -0.0599 0.6599 0.03 0.35 1.06
  1440`. Check: `checkident trace $R/equi.txt 0 -1.038 0.61 0.3 -1.038 0.91 2.0 1.002 4000`,
  `checkident trace $R/equi.txt 0 -1.038 0.61 1.52 0 1.73 0.3 0.998 4000`, `checkident trace
  $R/gadB_far.txt 0 -0.0599 0.6599 0.01 -0.0499 0.6599 1.0 1.002 4000`; `check chk $R/x4.txt`
  (line 3).
- **X3** (Refuted; valid). The A arc of X1 is not where the quadratic model puts it: the arc of
  the `grid` / `scan` runs of X1 and the saddles of `check chk $R/equi.txt 1`.
- **X4** (Refuted; valid). One maximum per sign piece fails in 9 of 30 cases: `sep $R/dep2.txt 31
  2400 1.01 4000`. Check: `checkpiece $R/dep2.txt 2000 1.012`, `check chk $R/x4.txt` (lines 0, 1).
- **C1** (Conjecture; gap: "contains T1 (q → 0)" not justified, gives only M+(f_0) ≤ 2). Pole
  lemma for m+ = 1, depth ≤ 2. Evidence F2 to F6. Adversarial search (verifier's section 5,
  Float, nothing found): `checkgrid $R/equi.txt 0 -1.046 -1.030 0.59 0.63 9 9 3000 1.004 0.3 3`,
  `checkgrid $R/equi.txt 0 -1.075 -1.040 0.57 0.62 8 6 2000 1.006 0.45 1.8`; hill climb
  `checkopt 7 600 1200 1.008 0.45 1.7 0`, `checkopt 8 600 1200 1.008 0.45 1.7 1` (and
  `./vo 5 150 ...`, an earlier build, arguments not recorded). The verifier's sketch of why the
  B and A2 intervals stay apart has no program.
- **C2** (Conjecture; gap: the "equivalently" omits the base case T1). N(q) ≤ m+ + 2 in general.
  No program.
- **C3** (Conjecture; no verdict). N_A ≤ 1 for a far background. No program.
- **Section 7 (b)** (Sketch; the verifier's S1, gap: a statement for one level h, h > 0 at
  maxima not proved). Inversion at the near site. The level sign: `check lvl 400 7 1`,
  `check lvl 400 8 2`, `check lvl 300 9 3`, `check lvl 400 17 1 1`, `check lvl 400 18 2 2` (903
  maxima, level always positive).
- **Section 7 (d)** (Sketch; no verdict). Rims.card_le with a tangency count. No program.
- **Beds** (the verifier's own check; S2 tight on all 13): `check chk $R/beds/B.txt` for every
  bed B of `records/beds/`.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`; every program was compiled and
run from `proofs/` with binaries in `$TMPDIR`. Identical output to the log of the source:
`grid $R/equi.txt 0 -1.046 -1.030 0.59 0.63 5 5 3000 1.006 0.3 2` (`grid_equi_d.txt`),
`sep $R/dep2.txt 31 2400 1.01 4000` (`sep_out.txt`), the three `dump` commands of X1 and X2
(`dump_equi_3arc.txt`, `dump_equi_3arc_fine.txt`, `dump_gadB.txt`), the three `checkident trace`
commands of X2 (`trace_x2.txt`), `checkgrid $R/equi.txt 0 0 0 0.03 8 1 60 1200 1.012 0.01 12`
(`grid_equi_axis.txt`), `check scan $R/equi.txt 0 0 -1.038 0.61 0.3 3.0 1.003 4000 2` (first part
of `scan_x1.txt`), `check chk` on `sym3.txt` (1), `chk3.txt`, `x4.txt`, `x4m.txt`, `equi.txt` (1),
`gadB_far.txt` (1). Identical output to the source binary: `cen $R/sym3.txt 0 4000` (F1 as
quoted), `gam file $R/beds/gadB_m2.txt 0 3 0 1e-5 40 1.01 1440` (F2 as quoted),
`gam rand 1 0 6 11 12 600 1.03 1`, `sym 1 3 1 10 720 1.03`, `check rnd 1 0 4 101 12 600 1.03`,
`checkident ident 4 5 2 0`, `checkident orb 3 3 2 1`, `checkopt 7 4 1200 1.008 0.45 1.7 0`;
`checkpiece` on the first two lines of `$R/dep2.txt` gives the first two lines of `piece_out.txt`.
`check chk $R/beds/gadB_m2.txt` and `$R/beds/m3c5.txt` give the counts of `beds_out.txt`.

The `dump` and `trace` commands are not in the reports, which name only the logs; the commands
above were found again in this move and reproduce the logs exactly (the `dump` output is the same
for NTH from 720 to 4000 except 3000 on `equi.txt`; 1440 is the default of the source).

## Left behind

- `Cerf.lean`, `CerfMain.lean` (binary `cerf`): the random-start census that missed the thin-lobe
  maximum of `gadB_m2` (section 7 (g) of the report, a remark on method, no claim), replaced by
  the Gamma scan.
- The parts `PLib.lean`, `KCore.lean`, `Tools.lean`, `GamLib.lean`, `LabelComps.lean` (used by no
  program), the `XMain.lean` files, `VLib.lean`, `VMain.lean`, `VIdent.lean`, `VGrid.lean`,
  `VOpt.lean`, `VPiece.lean` and both `mk.sh`: inlined into the programs.
- The verifier's `V.lean`, `V2.lean`, `O.lean` (earlier builds of `Check.lean`, `CheckOpt.lean`)
  and its copy of `PoleKernel.lean` with `#print axioms`, `PoleKernel.log`; the prover's empty
  `PoleKernel.log`.
- The binaries and `.c` files of both directories.
- Logs not copied (each is reproduced by the command of its claim, and its counts are in the
  reports): the prover's `gam_*.txt`, `res_*.txt`, `grid_equi*.txt`, `sym_*.txt`, `dump_*.txt`,
  `sep_out.txt`; the verifier's `chk_*.txt`, `scan_*.txt`, `trace_x2.txt`, `ident_out.txt`,
  `orb_out.txt`, `lvl_out.txt`, `mir_out.txt`, `beds_out.txt`, `rnd_*.txt`, `dep2_out.txt`,
  `piece_out.txt`, `grid_equi_*.txt`, `opt_*.txt`.
