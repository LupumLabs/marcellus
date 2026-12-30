# Maxima/Probe: a structural hunt for counterexamples to M ≤ m, (S1) and (S2)

Fifteenth session, round three (19 December 2026). One agent, working in
`/Volumes/helio-clytie/scratch/max/tmp/max.QVR01JJm` (binaries and logs stay there). Its report
is `reports/Probe.txt`, lines kept as written (at most 100 characters). Random and
prescribed-maxima searches of round two had no power for three maxima on one side, so this
round builds configurations by construction: bump gadgets on tight beds, poles serving two
saddles, symmetric backgrounds with a pole on the axis, the degenerate corner of (S1), and the
cross gadget. No counterexample was found. Two Lean files hold what was proved.

Labels as in the report: [Lean], [Paper], [Float], [Sketch], [Conjecture], [Refuted].

## Files

| File | What |
| --- | --- |
| `AxisHessian.lean` | claim A: `f_xx + 2 f_yy = 3 S ≥ 0` on the line ab and its corollaries |
| `Umbilic.lean` | claim U: the kernels of the umbilic blow-up (radial part, combinatorics) |
| `Probe.lean` | the program `probe`: census, pole scan and every search (module docstring) |
| `records/` | test beds and the configurations found, rows `x y z q` or `CFG` lines |
| `reports/Probe.txt` | the report |

Records (`records/`, negative sites first; normalised so that a = (-1, 0), b = (1, 0)):

| Record | What |
| --- | --- |
| `equi.txt` | equilateral far background of `max.uQiZQVNJ`: M₊ = 1, m₊ = 0 |
| `equi2.txt` | `equi.txt` plus a far charge 0.05 at (1.5, -2) |
| `sym3.txt` | `max.uQiZQVNJ` F1: equilateral background and two mirror gadgets, M₊ = 3, m₊ = 2 |
| `gadB_m2.txt`, `gadB_m3.txt`, `gadC_m3.txt` | beds of `../Search/records` (M₊ = m₊ + 1) |
| `gadD_m2_mir.txt`, `gadD_m3_mir.txt` | `gadD_m2`, `gadD_m3` (`../Search/records`) reflected |
| `cascB2_r0.txt` | round 0 of the cascade on `gadB_m2`: M₊ = 3, m₊ = 2 |
| `climbA_stall.txt` | the staircase near miss of claim S2d: background and pole |
| `pit873.txt` | the unconstrained pit model with two maxima (claim P), coefficients |

## Lean

Both files compile clean with no `sorry`:

```
cd proofs
lake env lean -DwarningAsError=true Max/Hypotheses/PolyMax/Scratch/Maxima/Probe/AxisHessian.lean
lake env lean -DwarningAsError=true Max/Hypotheses/PolyMax/Scratch/Maxima/Probe/Umbilic.lean
```

## Program

```
export TMPDIR=/Volumes/helio-clytie/scratch/max/tmp
P=Max/Hypotheses/PolyMax/Scratch/Maxima/Probe
cd proofs && lake env lean -c $TMPDIR/probe.c $P/Probe.lean && \
  $HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/probe.c -o $TMPDIR/probe
R=$P/records
```

The runs were made with three successive builds of `Probe.lean`: `probe` (before the
split-arc fix of report 1.2), `probe2` (with it) and `probe3` (the final source, which adds
only a progress line to `s1rand`). Runs marked (1) used `probe`; the fix can only remove false
counts, and none of these runs found a positive objective.

## Claims

**A** [Lean + Paper] On the line ab, `f_xx + 2 f_yy = 3 S`, `S = Σ q η² / r⁵ ≥ 0`; no point of
the line has a negative definite planar Hessian, so no maximum lies on the line and
M = M₊ + M₋; a planar umbilic at a point of the line forces every positive site onto the line.
`AxisHessian.lean`: `axis_identity`, `axis_nonneg`, `no_max_on_line`, `umbilic_collinear`. The
Hessian formula for `1/|X - p|` is on paper (report section 2).

**A'** [Paper] Collinear configurations have M = 0 (A and the mirror gap of round one). Report 2.

**U** [Paper; kernels Lean] `C(ξ) - β/|ξ|` with `C` a nonzero cubic form has at most one
nondegenerate local maximum. `Umbilic.lean`: `radial_kernel`, `at_most_one_negative_max`,
`no_four_alternating`; the rest of the proof in report 3.2.

**U'** [Paper] The collinear quartic blow-up `r⁴ d(θ) - β/r` has no maximum. Report 3.3.

**K** [Paper for the jets listed, Sketch in general] The corner β → 0 of round two needs a
degenerate planar Hessian of `f_b` at b and is near-collinear. Report 3.1.

**C** [Float] The corner model (report 3.3) has no maximum in 13 500 random models.

```
$TMPDIR/probe corner 1500 7 1.0 0 0 ; $TMPDIR/probe corner 1500 8 0.3 0 0
$TMPDIR/probe corner 1500 9 3.0 0 0                                         # (1)
$TMPDIR/probe corner 1500 17 1.0 1.0 0 ; $TMPDIR/probe corner 1500 18 0.3 3.0 0
$TMPDIR/probe corner 1500 19 3.0 0.3 0                                      # (1)
$TMPDIR/probe corner 1500 27 1.0 1.0 1 ; $TMPDIR/probe corner 1500 28 0.3 1.0 1   # (1)
```

The first six were run with older argument lists (`corner N SEED SCALE` and
`corner N SEED SCALE S0`, quartic off): the same model families, but the random draws per model
changed between versions, so the final binary draws other models with the same seeds.
**C1** [Conjecture]: the corner model never has a maximum.

**P** [Float] Pit model (report 3.4): two maxima in 1 of 3 171 admissible models, not
realizable at a point of the line ab by A; a weak positive charge never made two (3 039 models).

```
$TMPDIR/probe pit 300 1 1.0 1 ; $TMPDIR/probe pit 2000 2 0.3 1 ; $TMPDIR/probe pit 2000 3 3.0 1
$TMPDIR/probe pit 2000 4 1.0 -1 ; $TMPDIR/probe pit 2000 5 0.3 -1           # (1)
```

**S1x** [Float] No pole made a maximum in H₋: the axis scans of S2a (`max N- 0`) and the cross
gadget on random two-sided configurations (stopped after four finished configurations, 480
poles; weak evidence):

```
$TMPDIR/probe s1rand 20 52 720 1.03                                         # probe3
```

**S2a** [Float] Gadget axes of six tight beds, 2 720 poles: no violation of (S2) (report 4.1).

```
for f in equi gadB_m2 gadC_m3 gadD_m2_mir gadD_m3_mir sym3; do
  $TMPDIR/probe axis $R/$f.txt 0 1440 1.02 1500; done                       # (1)
```

**S2b** [Float] Crossings of descending lines: no pole there creates a maximum (23 crossings on
three beds; on 11 planted far backgrounds, 26 crossings, never beyond the bound; report 4.3).

```
for f in sym3 gadD_m3_mir gadB_m3; do $TMPDIR/probe cross $R/$f.txt 0 1440 1.02; done   # (1)
$TMPDIR/probe crossrand 150 31 3 1440 1.02     # (1), stopped after 11 configurations
```

**S2c** [Float] Symmetric far backgrounds, poles on the axis: no off-axis max-arc (report 4.4).

```
$TMPDIR/probe symrand 150 41 3 1440 1.02       # (1), stopped after 95 configurations
```

**S2d** [Float] The staircase near miss (report 4.5): gaps 1.7 % and 1.7 % in q; the climb of
the pole alone closes one and leaves 3.0 % on the other.

```
$TMPDIR/probe arcs $R/equi.txt 0 -1.038 0.61 1440 1.02           # the three arcs of X1
$TMPDIR/probe climb $R/equi.txt 0 -1.038 0.61 s2 3 800 3 1440 1.02 0                  # (1)
$TMPDIR/probe arcs $R/climbA_stall.txt 0 -1.0385688522064330 0.61027167003133104 1440 1.02
$TMPDIR/probe climb $R/climbA_stall.txt 0 -1.0385688522064330 0.61027167003133104 \
  s2 3 400 5 1440 1.02 1                                                    # probe2
```

**Cascade** [Float] (report 4.2): round 0 keeps (S2) tight (`cascB2_r0.txt`).

```
$TMPDIR/probe casc $R/gadB_m2.txt 0 3 1500 1440 1.02 $TMPDIR/cascB2         # (1)
$TMPDIR/probe cen $R/cascB2_r0.txt 0 3000 1 ; $TMPDIR/probe cen $R/cascB2_r0.txt 0 6000 2
```

**R** [Refuted as candidates] The symmetric near misses (split arcs, report 1.2 and 4.4).

**Tool checks** (report 1.1, 1.2): census of the beds and of `equi`, `sym3`; the X1 arcs.

```
$TMPDIR/probe cen $R/equi.txt 0 2000 1 ; $TMPDIR/probe cen $R/sym3.txt 0 3000 1
for f in gadA_m2 gadA_m3 gadA_m4 gadB_m2 gadB_m3 gadB_m4 gadC_m2 gadC_m3 gadC_m4 gadD_m2 \
    gadD_m3 gadD_m4 gadD_m5 m3c5 m4c7 m5c9b w1 k2m2_M2_rand; do
  $TMPDIR/probe cen $P/../Search/records/$f.txt 0 1500 1; done
```
