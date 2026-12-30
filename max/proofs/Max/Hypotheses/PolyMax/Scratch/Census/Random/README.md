# Random census of nearly flat configurations (fifteenth session)

How many crests can two negative charges and m positive ones carry when the sites are nearly
coplanar? A random census of 11,500 nearly flat configurations never found more than m crests.
Lifts at W < 0 saddles gave records with m + 1 crests for m = 2 .. 6. All numerics are Lean
`Float` programs: they give evidence, not proofs.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.aXFdQyOI`: the census agent. Its report is
  `reports/Random.txt`, with the claims F1 .. F6 in its section F and the evidence in sections
  A .. E. Its tool `cen10` was built from `X.lean`, the concatenation of `Lib.lean`,
  `MainLib.lean`, `Degen.lean`, `Gad.lean` and `MainCmd.lean`. It is kept as `FlatCensus.lean`.
  `Q4.lean` (built with the same library as `q4`) is kept as `Quartic.lean`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.1at52sOr`: the independent verifier. It wrote its
  own program `V.lean` (binary `v`) and used none of the agent's code. Its report is
  `reports/RandomCheck.txt`, with the claims V1 .. V4. `V.lean` is kept as `Verify.lean`.

The reports name the old directories and file names. This README says where each program and
record now lives.

## Programs

| file | was | namespace `Max.Hypotheses.PolyMax.Scratch.Census.Random.` |
| --- | --- | --- |
| `FlatCensus.lean` | agent's `X.lean` (`cen10`; `cen` .. `cen9`: earlier builds) | `FlatCensus` |
| `Quartic.lean` | agent's `Q4.lean` with the library parts it uses inlined (`q4`) | `Quartic` |
| `Verify.lean` | verifier's `V.lean` (`v`) | `Verify` |

Build from `proofs/`, with the binaries under `$TMPDIR` (`LEANC` is
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc`):

```
P=Max/Hypotheses/PolyMax/Scratch/Census/Random
R=$P/records
lake env lean -c $TMPDIR/fc.c $P/FlatCensus.lean && $LEANC -O2 $TMPDIR/fc.c -o $TMPDIR/fc
lake env lean -c $TMPDIR/q4.c $P/Quartic.lean && $LEANC -O2 $TMPDIR/q4.c -o $TMPDIR/q4
lake env lean -c $TMPDIR/v.c $P/Verify.lean && $LEANC -O2 $TMPDIR/v.c -o $TMPDIR/v
```

The commands below are run from `proofs/` with `P` and `R` set as above. The arguments are
documented in each program's module docstring.

## Records

The agent's records use the format `CFG N h_1 ... h_4N`: N sites, each x y z q in IEEE-754 hex,
with the two negative charges first. The verifier's `cfg_all.txt` prefixes each line with a name,
and gives every record twice, in decimal (`R2 N x y z q ...`) and in hex (`R2hex CFG N ...`).
The trailing spaces of the originals are stripped.

| file | what it holds |
| --- | --- |
| `seeds.txt` | records R2 .. R6 (lines 0 .. 4): the sixth-session record R2 and its lifts |
| `rec2.txt` | R2 alone, the base of the lift chain and of the coplanar version |
| `census_hits.txt` | the best census configurations: five with m = 2 and 2 crests, then T3 |
| `census_top_m3.txt` | T3, the best census configuration (m = 3, 3 crests) |
| `cfg_all.txt` | verifier's input: R2 .. R6 and T3, in decimal and hex |
| `d4m2.txt` | the 12 collinear quartic degenerate points of m = 2 from the agent's earlier run |
| `d4m3.txt` | the 43 non-collinear quartic degenerate points of m = 3 |
| `d4m3a.txt`, `d4m3b.txt` | lines 0 .. 7 and 8 .. 15 of `d4m3.txt`, input of two unfolding runs |
| `gad_m3g2.txt` | log of `gad 3 2`: the two solutions with two cubic points and their unfoldings |
| `unfS_d4m3b.txt` | log of `unfolds` on `d4m3b.txt`, including the one unfolding with 3 crests |

The two logs are the only record of the cubic-point solutions and of the unfolding with 3 crests
in section E of the agent's report. Each is under 20 kB.

## Claims of the agent (`reports/Random.txt`)

**F1** [Float]: c(2) ≥ 3, c(3) ≥ 4, c(4) ≥ 5, c(5) ≥ 6, c(6) ≥ 7. The records R2 .. R6 have
strict crests, non-coplanar sites, two censuses of 12000 starts each, and passing degree and Morse
checks. Verifier: **CONFIRMED** (V1), but the lifted crests of R3 .. R6 are fragile (V3).
Program `FlatCensus` (`report`), records `seeds.txt` (Appendix 1 of the report):

```
$TMPDIR/fc report $R/seeds.txt 12000
```

The lift chain that built R3 .. R6 from R2 (section B3 and Appendix 3) is reproduced by:

```
$TMPDIR/fc chain $R/rec2.txt 0 4 3000 0.05
```

**F2** [Float]: no configuration with more than m + 1 crests was found by any method.
Verifier: **not checked**. The verifier left out the census statistics, climbs and additions.
Program `FlatCensus` unless marked:
- Section A, the random census (11,500 configurations; the best is m). One run for each m = 2,
  3, 4 and each mode, with the seed and K of the table in section A; pf = m, and pf = 3 for
  m = 4:

  ```
  $TMPDIR/fc rand m 0 21 1500 1000 pf
  $TMPDIR/fc rand m 1 22 1500 1000 pf
  $TMPDIR/fc rand m 2 23 1000 1000 pf
  ```

  Appendix 2 of the report gives the full report of the best configuration, T3:
  `$TMPDIR/fc report $R/census_top_m3.txt 8000`.
- Section B1, plateau climbs:

  ```
  $TMPDIR/fc climb $R/seeds.txt 0 101 400 600
  $TMPDIR/fc climb $R/seeds.txt 0 102 400 600
  $TMPDIR/fc climb $R/seeds.txt 1 103 300 600
  $TMPDIR/fc climb $R/seeds.txt 2 104 250 600
  $TMPDIR/fc climb $R/seeds.txt 0 201 2500 500
  $TMPDIR/fc climb $R/seeds.txt 1 203 2000 500
  $TMPDIR/fc climb $R/seeds.txt 2 204 1500 500
  ```

  Two further climbs ran from `census_hits.txt` lines 1 and 5, with 600 steps each. The report
  does not give their seed or their S: `$TMPDIR/fc climb $R/census_hits.txt 1 SEED 600 S`.
- Section B2, one random charge added to R2 and R3:

  ```
  $TMPDIR/fc add $R/seeds.txt 0 301 700 500
  $TMPDIR/fc add $R/seeds.txt 0 302 700 500
  $TMPDIR/fc add $R/seeds.txt 1 303 600 500
  ```

- Section B3, lift chains: the chain of F1, and one from T3,
  `$TMPDIR/fc chain $R/census_hits.txt 5 2 2000 0.05`.
- Section E, degenerate points and their unfoldings. The degenerate-point searches were:

  ```
  $TMPDIR/fc degen 1 3 41 150 0 10
  $TMPDIR/fc degen 2 3 32 200 0 10
  $TMPDIR/fc degen 2 4 33 1500 0 10
  $TMPDIR/fc degen 3 4 34 1500 0 10
  ```

  With K = 0, `degen` prints the solutions it finds and tries no unfolding. The commands for
  the unfoldings do not give all their arguments:
  `$TMPDIR/fc gad 3 2 SEED TRIES K S ELO EHI` (log in `records/gad_m3g2.txt`) and
  `$TMPDIR/fc unfolds $R/d4m3b.txt 4 SEED K S ELO EHI` (log in
  `records/unfS_d4m3b.txt`; also `d4m3a.txt`, `d4m2.txt`). Program `Quartic` shows that the
  in-plane quartic part of each of the 43 points of `d4m3.txt` takes both signs
  (gmin / gmax = -2.33 for each). So the unfolding with four maxima is not available:

  ```
  $TMPDIR/q4 $R/d4m3.txt 1 0 10
  ```

**F3** [Paper, conditional on the Morse relation]: c - m = (E - 3m - 1)/2 - H1 + (S4 - M4), and
lifting keeps c - m. Verifier: **correct algebra** (V2). V4 supports the claim that lifting keeps
c - m. The lifts are seen in the lift chain of F1.

**F4** [Paper, conditional on Maxwell's conjecture for 4 charges and on the Morse relation with no
ghosts for m = 2]: c(2) = 3. Verifier: **correct as a conditional statement**. The verifier
stresses that "no ghosts" is a real extra hypothesis: ghost pairs do appear in nearby
configurations (V3). Related evidence is the coplanar version of R2 in section C:

```
$TMPDIR/fc scaleh $R/rec2.txt 0 0 4000
```

**F5** [Conjecture]: c(m) = m + 1 for m ≥ 2. Verifier: no verdict. V3 notes that the evidence for
m = 3 .. 6 rests on configurations that must be given to about 10⁻⁸ .. 10⁻⁶.

**F6** [Paper, local model]: a cubic degenerate light/heavy-boundary point carries at most 2 crest
u-points. This is a paper argument with no program. Verifier: **not checked**.

The sixth-session record check of section C is `$TMPDIR/fc check`.

## Claims of the verifier (`reports/RandomCheck.txt`)

All use program `Verify` and record `cfg_all.txt`. NAME is one of R2, R3, R4, R5, R6 and T3, or
the same names with `hex` added.

**V1** [Float]: the six records reproduce from decimal and from hex input, with the same counts,
positions, W, eigenvalues and u. Each has two censuses of 60000 starts, a ghost search (none
found), and degree and Morse checks:

```
$TMPDIR/v census $R/cfg_all.txt NAME 60000 11 6000
```

**V2** [Paper]: the identity (*) is correct algebra, given the degree theorem and the Morse
relation. There is no program.

**V3** [Float]: the lifted crests are destroyed by moving the lifted site's height by about
5·10⁻⁸ (R3) to 10⁻⁵ (R4). The crests of R2 and T3 survive perturbations up to 10⁻⁴. A
[Conjecture] adds that tilting the lifted gadgets would make them robust. The commands are:

```
$TMPDIR/v perturb $R/cfg_all.txt NAME SIGMA 8 6000 5
$TMPDIR/v scan $R/cfg_all.txt R3hex 4 2 -1e-7 8e-8 18 STARTS GHOSTS
$TMPDIR/v gc $R/cfg_all.txt R3hex 4 -5.0e-8
```

The perturb runs used NAME in R3, R6 and T3 and SIGMA in 1e-10, 1e-8, 1e-6 and 1e-4. The
report does not give the starts and ghost starts of `scan`. The other scans are site 4 of R3
along axes 0, 1 and 2 and its window, site 5 of R4 and site 7 of R6. Their outputs are quoted in
the report. The source of `perturb` was fixed after the runs and now also prints the largest
crest W / Σ|w|. The report leaves that field out.

**V4** [Float]: in every lifted pair the mean W of the two members is positive, so a lifted pair
carries at most one crest. The report adds a [Conjecture] that this mean is always ≥ 0. The
evidence is the census outputs of V1 and the scans of V3.

## Reproduced in this session

These commands were rerun from the kept sources on the records here:
- `$TMPDIR/fc report $R/census_top_m3.txt 8000`: identical to the agent's
  `out/report_census_m3.txt` (Appendix 2), except the file name in the header line.
- `$TMPDIR/fc rand 2 1 22 200 1000 2`: this is the m = 2 seeded run cut to its first 200
  configurations. Its `HIT`, `CFG` (= `census_hits.txt` line 0) and `PROGRESS k=200` lines are
  identical to the agent's log.
- `$TMPDIR/q4 $R/d4m3.txt 1 0 10`: 43 `Q4` lines, all with gmin < 0 < gmax and
  gmin / gmax = -2.33.
- `$TMPDIR/v gc $R/cfg_all.txt R3hex 4 -5.0e-8`: identical to the verifier's
  `out/gc_R3_-5.0e-8.txt` (one ghost pair).
- `$TMPDIR/v census $R/cfg_all.txt R2 6000 11 600`: this is the census cut to 6000 starts. Its
  `SUMMARY` line is identical to the verifier's for R2 (E = 9, 3 strict crests, degree and Morse
  OK).

## Left behind

- `Lib.lean`, `MainLib.lean`, `Degen.lean`, `Gad.lean`, `MainCmd.lean`: the parts of `X.lean`
  (`FlatCensus.lean`). `Quartic.lean` inlines the parts it needs.
- `Z.lean`: an earlier concatenation without the `add` mode, superseded by `X.lean`.
- `Dbg.lean`, `Dbg2.lean`, `Dbg3.lean`: debugging scratch, behind no claim.
- `runcensus.sh`, `runclimb.sh`, `runclimb2.sh`, `rundegen.sh`: launch scripts. Their commands
  are listed above.
- Verifier's `fast.lean.part`: a fragment already merged into `V.lean`.
- Binaries and generated C (`cen`, `cen10`, `q4`, `X.c`, `v`, `V.c`) and the empty
  `out_R2_test.txt`.
- `chain_cfgs.txt`: identical to lines 1 .. 4 of `seeds.txt`. `their_seeds.txt` and
  `their_top_m3.txt`: byte copies of `seeds.txt` and `census_top_m3.txt`. `cfg_dec.txt` and
  `cfg_hex.txt`: the two halves of `cfg_all.txt`.
- The other output logs, in `out/` of both directories, for five reasons:
  - Their results are quoted in the reports: the census histograms, climbs, additions, the lift
    chain of Appendix 3, the full reports of Appendices 1 and 2, the verifier's censuses, scans,
    perturbations and ghost-circle searches.
  - They are over 20 kB: `rec2_flat0.txt`, `report_chain.txt`, `dg_m2d3.txt`, `degen_m3d4.txt`.
  - Their configurations are in the records or are not used by a claim. `dg_m3d4.txt` holds the
    43 solutions of `d4m3.txt`. `degen_m2d4.txt` (18 kB) holds 47 collinear solutions of the
    earlier m = 2 run, and `d4m2.txt` keeps the 12 of them that were unfolded. The report says
    only that they are collinear.
  - Section E quotes only their best crest counts: `gadget_m1d3.txt`, `gad_m2g1.txt`,
    `unfS_d4m2.txt`, `unfS_d4m3a.txt`.
  - They are empty: `dg_m1d3.txt`, `dg_m2d4.txt`.
