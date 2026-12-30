# Lobes: separatrix map, peak graph and the lobes of K (round one, M ≤ m)

Fifteenth session, 19 December 2026. This is round one of the attack on M ≤ m: the local maxima
of the potential of coplanar charges in their plane, with sites 0 and 1 negative and m positive
sites. Lean `Float` programs only. The results are evidence, not proofs.

Sources, both under `/Volumes/helio-clytie/scratch/max/tmp/`:

- `max.Nkf0KpTI`: the scout. It tested candidate invariants for M ≤ m: the separatrix map, the
  pointwise rules, the planar peak graph with Hall matchings, the charge map F, the components
  ("lobes") of K = {Hess_u P < 0}, their turning, cusps and sheets, the union multiplicity, and
  rays. Its report is `reports/Scout.txt`.
- `max.dnofoxjV`: its verifier. It recomputed the claims with programs of its own and read only
  the scout's input files. Its report is `reports/ScoutCheck.txt`.

The reports are verbatim, so their lines run to 141 characters. Their paths name the external
directories. The sections below say where each program and record now lives.

## Programs

- `PeakGraph.lean`: the scout's `X1.lean` = `Lib` + `Ana` + `Main1b` (binaries `x1`, `x1n`).
  Backs C1–C4, C10 and the test set.
- `ChargeMap.lean`: the scout's `Lib` + `Kmap` + drivers `Main2`, `Main4`, `Main6` (binaries
  `x2`, `x4`, `x6c`). Backs C6–C9.
- `CensusCheck.lean`: the verifier's `Cen.lean` (binary `cen2`, after its separatrix fix).
  Checks C1–C4, C10 and the census.
- `LobeCheck.lean`: the verifier's `K.lean` = `CenLib` + `KPart2` (binary `kmap2`). Checks
  C5–C9 and backs its new observation.

`ChargeMap` merges three of the scout's drivers into one `main`. Their library `Kmap.lean` only
grew by appending, and `X6.lean` already held the final library. The modes `file`, `win` and
`scan` come from `x2`, `union` from `x4`, and `union2` from `x6c`. Each mode prints what its
binary printed. `union2` adds a `RAYS` line to the output of `x6`/`x6b`.

Build from `proofs/`, with the binaries in `$TMPDIR`:

```sh
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
P=Max/Hypotheses/PolyMax/Scratch/Maxima/Lobes
R=$P/records
for x in PeakGraph ChargeMap CensusCheck LobeCheck; do
  lake env lean -c $TMPDIR/$x.c $P/$x.lean && $L/leanc -O2 $TMPDIR/$x.c -o $TMPDIR/$x
done
BEDS="$R/beds/m3c5.txt $R/beds/m4c7.txt $R/beds/m5c9b.txt
  $(for f in A_m2 A_m3 A_m4 A_m5 A_m6 B_m2 B_m3 B_m4 B_m5 C_m2 C_m3 C_m4 C_m5 C_m6 C_m7 \
    D_m2 D_m3 D_m4 D_m5 D_m6 D_m7; do printf '%s ' $R/beds/gad$f.txt; done)"
PERT8="$R/beds/m3c5.txt $R/beds/m4c7.txt $R/beds/m5c9b.txt $R/beds/gadA_m4.txt
  $R/beds/gadB_m4.txt $R/beds/gadC_m5.txt $R/beds/gadD_m5.txt $R/beds/gadD_m7.txt"
RND=$(for i in $(seq 1 47); do printf '%s ' $R/rnd/r$i.txt; done)
```

(In zsh, write `${=BEDS}` for `$BEDS`, and so on.) `PERT8` must stay in this order: `pert` runs
one random stream through the files in turn.

## Records

- `records/beds/`: the 24 test beds. `m3c5`, `m4c7` and `m5c9b` come from `max.qJM8pI2z`, and
  `gadA_m2..m6`, `gadB_m2..m5`, `gadC_m2..m7` and `gadD_m2..m7` come from `max.Img9lYq6`. All
  have M = m. `gadD_m2` is the counterexample to C1, C2, C7 and C9; `m5c9b` is the counterexample
  to C3. The `CFG` lines of the first three were split into rows `x y z q` with the same
  numerals, and the line's comment was kept as a header comment.
- `records/rnd/r1..r47.txt`: the 47 random configurations with M = 2 (m = 3, 4, 5), made by
  `PeakGraph two` and converted to rows in the same way. `r28`, `r34` and `r45` are the
  random counterexamples to light-only matching (C3). `r13` is `two 5` try 27460.
- The 90 perturbed configurations are not stored. `PeakGraph pert 3 5 DELTA 2 $PERT8`
  regenerates them exactly from the beds. Rerun on 19 December 2026, all 90 `CFG` lines and the
  whole output matched the scout's `pert_1e-3.txt`, `pert_1e-4.txt` and `pert_1e-5.txt`
  byte for byte (except paths). `CensusCheck` reads those logs as they are, as the verifier
  did:

```sh
for d in 1e-1 1e-2 1e-3 1e-4 1e-5; do
  $TMPDIR/PeakGraph pert 3 5 $d 2 $PERT8 > $TMPDIR/pert_$d.txt
done
```

## Claims

Labels are the scout's. Verdicts are the verifier's. Commands run from `proofs/`.

**Census and test set** [Float]. The beds have M = m, S = 2m + 1, S_h = μ = 0, Poincaré–Hopf
holds, and there is no degenerate point. At DELTA = 10⁻² and 10⁻¹ no perturbed configuration
keeps M ≥ 2. Two prescribed maxima are accepted about once in 10⁴ tries. Plain random
configurations gave M = 0 in 300 of 300. Verifier: every count agrees (24 beds, 47 random,
90 perturbed; each census run twice).
`$TMPDIR/PeakGraph file 1 $BEDS`; `$TMPDIR/PeakGraph file 1 $RND`; the `pert` loop above;
`$TMPDIR/PeakGraph two 5 400000 3 2 0.3` (and `m = 4, 5`, `SEP = 0`);
`$TMPDIR/PeakGraph rand 1 300 2 2`. Check: `$TMPDIR/CensusCheck 1 3g $BEDS`,
`$TMPDIR/CensusCheck 1 3g $RND`,
`$TMPDIR/CensusCheck 1 3g $TMPDIR/pert_1e-3.txt $TMPDIR/pert_1e-4.txt $TMPDIR/pert_1e-5.txt`.

**C1** [Refuted]. Claim: the end k(x*) of the vertical unstable manifold is injective. In
gadD_m2 both maxima end at p2, and over 447 maxima the end is the largest charge in 427.
Verdict: VALID (427 of 447 reproduced; 400 of 400 runs on the bed maxima end at p2).
Program: `PeakGraph file` and `pert` (lines `3d ->`, `SUMMARY inj3d`). Check: `CensusCheck`
with flag `3` (`inj3d`, `endsAtLargest`). Commands as for the census.

**C2** [Refuted]. Claim: the nearest positive site, argmax q/r² and argmax q/r³ are injective.
Failures (beds/perturbed/random): nearest 24/53/46, q/r² 24/90/44, q/r³ 19/76/44.
Verdict: VALID (identical counts). Same programs and commands as C1.

**C3** [Refuted]. Claim: a direct saddle matching exists. At m5c9b, X2 has only max-max saddles
and the matching is 4/5. Light-only matching also fails in r28, r34, r45 and 6 perturbed
configurations. Verdict: VALID (same cases: 1e-4 #16, #18, #30, #34; 1e-5 #8, #27). Program:
`PeakGraph file` (`SUMMARY matchAll`, `matchLight`). Check: `CensusCheck` with flag `g`
(`GRAPH`). Example: `$TMPDIR/PeakGraph file 1 $R/beds/m5c9b.txt`,
`$TMPDIR/CensusCheck 1 g $R/rnd/r28.txt`.

**C4** [Float]. Claim: the cluster Hall matching holds in 161/161 configurations. Verdict:
VALID as a Float claim. Caveat: M = m occurs only in the 24 beds and 11 perturbed
configurations; the random ones have M = 2 < m. Programs and commands as for C3
(`matchCluster`).

**C5** [Paper]. Claim: kernel turning along the frontier of a disc component equals π times the
umbilic degree of Hess_u P inside. Verdict: VALID if the umbilics are isolated (otherwise use
deg(z | boundary)) and the closed disc avoids the sites and the line ab. There is no program for
the paper argument. Its numerical side is C6 (`LobeCheck`: turning ±kπ in every lobe; umbilic
cells under-count in 3 of 13 k = 2 lobes, a matter of resolution).

**C6** [Float]. Claim: every lobe carrying a maximum is a disc with one fold loop and turning kπ,
k ∈ {1, 2}; k umbilics; at most k points over the target; 3 cusps for k = 1; Λ_min = 4k.
Verdict: VALID, with the cusp list corrected. r9 and r47 also have 8 cusps, and r6, r15, r30,
r36 and r45 have 6-cusp k = 2 lobes. Λ_min = 4k was not checked. Program:
`$TMPDIR/ChargeMap file 401 $BEDS` (the scout's `kbeds.txt`);
`$TMPDIR/ChargeMap file 801 $R/beds/m4c7.txt $R/beds/m5c9b.txt` (`k2max.txt`);
`$TMPDIR/ChargeMap union 401 60 $RND` (`union_rnd.txt`). Check:
`$TMPDIR/LobeCheck max FILE 400` for each bed and each `r*.txt`.

**C7** [Refuted]. Claim: the number of lobes meeting F⁻¹(open quadrant) is at most m. The same
holds for total turning ≤ mπ and #umbilics ≤ m. gadD_m2 has a third lobe near (-2.136, 0.883)
with image disjoint from the other two. Verdict: VALID, and stronger: the verifier's lobe
counts are m4c7 6, m5c9b 8, gadA_m6 11, gadB_m5 9; a direct census at a value in the third
lobe's image finds a maximum in it. Program:
`$TMPDIR/ChargeMap win $R/beds/gadD_m2.txt -2.138 0.886 0.2 401`;
`$TMPDIR/ChargeMap union2 301 80 $BEDS` (lobe counts and overlaps: the scout's
`union2_beds.txt` and `overlap_beds.txt`). Check:
`$TMPDIR/LobeCheck win $R/beds/gadD_m2.txt -2.138 0.886 0.2 400`;
`$TMPDIR/LobeCheck mult FILE 300 4` for gadD_m2, m3c5, m4c7, m5c9b, gadD_m3, gadA_m6, gadB_m5
and gadB_m3; `$TMPDIR/LobeCheck mult $R/beds/gadD_m2.txt 300 1` (line `lobe-check L1 ...
census M=1`).

**C8** [Float]. Claim: union multiplicity is at most m. The largest total number of points over
one (α, β), summed over all lobes found, is exactly m in every bed and 2 = M in every random
configuration. Verdict: VALID in the 8 beds recomputed (direct census M = m at the maximising
values, m5c9b included). The random configurations were not rerun; this is a lower-bound check.
Program: `$TMPDIR/ChargeMap union 401 60 $BEDS` (`union_beds.txt`),
`$TMPDIR/ChargeMap union2 301 80 $BEDS`, and `union2` on `$RND` (`union2_rnd.txt`; the
scout's arguments for that run are not recorded). Check:
`$TMPDIR/LobeCheck mult FILE 300 4` as in C7.

**C9** [Refuted]. Claim: every ray has at most m arcs of F⁻¹(ray) in K. The maximum over rays
is 3 for gadD_m2 and 5 for m3c5. The [Sketch] M ≤ #arcs on the actual ray stands. Verdict:
VALID. Program:
`$TMPDIR/ChargeMap union2 301 30 FILE...` with FILE = gadD_m2, m3c5, gadD_m3, m4c7, gadB_m3
(`RAYS` lines; the scout's `rays.txt`). Check:
`$TMPDIR/LobeCheck mult $R/beds/gadD_m2.txt 300 1` and `... m3c5.txt 300 1` (`RAYS:` line).

**C10** [Float]. Claim: the peak graph is connected with E = V + F - 2 and F = μ + 3. The beds
have only light saddles and the maxima form trees. The random configurations have heavy and
site-site saddles. Verdict: VALID in substance. The scout's "46 of 47" max-max saddles is a slip
for 47 of 47. Programs and commands as for C3.

**New observation of the verifier** [Float, lower bounds]. In the 8 beds scanned, the total
kernel turning over the lobes found is exactly (2m - 1)π, the crest count. Line
`total |turning|/pi` of `$TMPDIR/LobeCheck mult FILE 300 4` as in C7.

## Smoke runs (19 December 2026)

Each kept program was checked with `lake env lean -DwarningAsError=true`, compiled, and rerun on
the records here:

- `PeakGraph file 1 $R/beds/gadD_m2.txt $R/beds/m5c9b.txt`: identical to the blocks of the
  scout's `beds1.txt`. The `pert` loop for 1e-3, 1e-4 and 1e-5 was identical to the scout's
  `pert_*.txt`, with tallies `configs=10/40/40`. `two 5 30000 3 2 0.3`: its first accepted
  configuration (try 27460 = `r13`) and its analysis were identical to `two_m3_sep.txt`.
  `rand 1 300 2 2` was identical to `rand_m2_s1.txt` (M = 0 in 300 of 300).
- `ChargeMap win $R/beds/gadD_m2.txt -2.138 0.886 0.2 401`: 3200 nodes, F > 0 everywhere, one
  loop, turning π, 3 cusps, as reported. `union 401 60` and `union2 301 30` on gadD_m2 were
  identical to `union_beds.txt` and `rays.txt`. `union2 301 80` was identical to
  `overlap_beds.txt` plus the `RAYS` line. `file 401` agreed in turn, cusps, Λ_min, sheets
  and overTarget, but gave X0 19385 nodes where `kbeds.txt` has 19366. `kbeds.txt` and
  `k2max.txt` were written by an earlier build of the flood fill (before the scout's
  `fix.pl`/`fix2.pl`), which is not kept.
- `CensusCheck 1 3g` on m5c9b and gadD_m2, and `CensusCheck 1 g` on `r28`: identical to the
  verifier's `beds_mine.txt` and `rnd_fix.txt`.
- `LobeCheck win $R/beds/gadD_m2.txt -2.138 0.886 0.2 400`: 3181 nodes, centroid
  (-2.132274, 0.9191698), turning π, 3 cusps, one umbilic cell, image as reported.
  `LobeCheck mult $R/beds/gadD_m2.txt 300 1`: the same lobes and overlaps as
  `mult_gadD_m2.txt`, plus `lobe-check` lines (L1 at (0.167949, 0.541735): census M=1) and the
  `RAYS:` line (2 on the actual ray, 3 at most). Those lines come from `kmap2`; the log came
  from the earlier `kmap`.

## Left behind

- Scout library and driver files `Lib.lean`, `Ana.lean`, `Kmap.lean`, `Main1b.lean`,
  `Main2.lean`, `Main4.lean` and `Main6.lean`: inlined in `PeakGraph.lean` and `ChargeMap.lean`.
  `X1.lean`–`X6.lean`: their concatenations. X2–X5 hold earlier prefixes of `Kmap.lean`, which
  only grew by appending.
- `Main1.lean` and `Two.lean`: superseded by `Main1b.lean`. `Main3.lean` (`x3 union`):
  superseded by `Main4.lean`.
- `Main5.lean` (`x5`, umbilic census over a half-plane) and its output `w1.txt`: they back no
  claim. The report names the census unreliable (FAILED / LIMITS).
- `patch.pl`, `fix.pl` and `fix2.pl`: source patches already applied in `Ana.lean` and
  `Kmap.lean`.
- Verifier `CenLib.lean`, `KPart.lean` and `KPart2.lean`: the parts of `K.lean`. `KPart.lean`
  is the earlier `kmap`, superseded by `kmap2` (which adds `RAYS` and the lobe-check census).
  `summ.pl` only reformats output lines. The `t_*` files compare the two agents' outputs.
- All binaries (`x1`, `x1n`, `x2`–`x6c`, `cen`, `cen2`, `kmap`, `kmap2`) and `.c` files.
- Output logs, all reproducible with the commands above and none the only record of a claim.
  Scout: `beds1.txt`, `pert_1e-*.txt`, `two_*.txt`, `two_done`, `rand_m2_s1.txt`,
  `rnd_part13.txt`, `kbeds.txt`, `k2max.txt`, `union_*.txt`, `union2_*.txt`,
  `overlap_beds.txt`, `rays.txt` and `w1.txt`. Verifier: `beds_mine.txt`, `beds_summ.txt`,
  `rnd_mine.txt`, `rnd_summ.txt`, `rnd_fix.txt`, `pert_mine.txt`, `pert5_mine.txt`,
  `pert_summ.txt`, `kmax_all.txt`, `kmax_rnd.txt`, `mult_beds.txt` and `mult_gadD_m2.txt`.
- The scout's `rnd/` directory: converted to `records/rnd/`.
