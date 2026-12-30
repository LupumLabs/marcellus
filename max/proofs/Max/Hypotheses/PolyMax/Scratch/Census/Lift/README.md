# Lifting chains from the record k = 11663

Crests of two negative charges among m positive ones, grown from the m = 2 record k = 11663 by
adding one small positive charge at a time (a lift). The chains reached m + 1 crests for
m = 2 .. 6 and never more (fifteenth session, 19 December 2026). Everything numerical is Lean
`Float` evidence.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.CY2zHJmO`: the agent (seeded growth from k = 11663,
  "Census and sheet Lean" workflow). Report: `reports/Lift.txt`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.z9TSe7i9`: its verifier. It wrote its own census,
  read only the agent's record files and reran the records, the flattened and rescaled copies
  and the q4 scan. Report: `reports/LiftCheck.txt`.

The reports keep the paths of those directories. Changes to the reports: trailing spaces
stripped, lines longer than 100 characters folded at spaces (continuations indented four more
spaces), rule lines of `=` cut to 100 characters. The words are unchanged.

## Files

Programs:

- `Search.lean`: the census and all searches, one binary with subcommands. From the agent's
  `Search11.lean` (= `Base.lean` + `Lib.lean` + every `Main*.lean`).
- `Lemma.lean`: the agent's Float check of P1 (`Lemma.lean` = `Base` + `Lib` + `MainLemma`).
- `Verify.lean`: the verifier's census with height and charge scaling (`Ver2.lean`).
- `VerifyP1.lean`: the verifier's check of P1, behind E1 (`P1.lean`).

Records (`records/`, from the agent's directory unless said otherwise):

- `m2.cfg` .. `m6.cfg`: the records, m = 2 .. 6 (`rec/m*.cfg`, the same as the verifier's
  `m*.cfg`); `m2.cfg` is `k11663.cfg`.
- `k11663_flat.cfg`: k = 11663 with all heights 0; `k11663_x3.cfg`: heights × 3;
  `base_m1_flat.cfg`: flat without q4 (m = 1).
- `cop_s11_m3.cfg`, `cop_s11_m4.cfg`, `cop_s11_m5.cfg`: the coplanar chain of seed 11
  (`cop/s11_m*_0.cfg`; `m5` is the verifier's `cop_m5.cfg`).
- `g_test_0.cfg`: the coplanar m = 3 test bed of `tilt`.
- `hq/f*.cfg`, `hq/q*.cfg`: flat k = 11663 with q4 → t q4 (q4 to 6 digits), fine (`f`) and
  coarse (`q`) in t; `f1.0.cfg` and `q1.0.cfg` are the same.

Changes to the programs: module docstring, definitions in the namespace
`Max.Hypotheses.PolyMax.Scratch.Census.Lift.<Program>`, top-level `main`, long lines wrapped
(printed text unchanged), `String.trim` replaced by `String.trimAscii` (deprecated, an error
under warnings as errors; the same on the tokens read), and `VerifyP1` takes the record file as
an optional argument (default `m2.cfg`, as before). Both parsers read lines `site x y z q`
(exactly five tokens), not the `CFG` lines of the scratch convention; the records keep that
form so that the programs read them unchanged.

## Build

From `proofs/`, binaries under `$TMPDIR`:

```
export TMPDIR=/Volumes/helio-clytie/scratch/max/tmp
L=Max/Hypotheses/PolyMax/Scratch/Census/Lift; R=$L/records
BIN=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
for p in Search:search Lemma:lemma Verify:verify VerifyP1:verifyP1; do
  lake env lean -c $TMPDIR/${p#*:}.c $L/${p%%:*}.lean &&
    $BIN/leanc -O2 $TMPDIR/${p#*:}.c -o $TMPDIR/${p#*:}
done
```

The agent's binaries `search`, `search2` .. `search11` and `check` all ran subsets of
`Search.lean` (`./check F S S4 SEED` is `search check F S S4 SEED`; `./searchN sub ...` is
`search sub ...`). The verifier's `./ver F S S4 SEED` is `verify F S S4 SEED 1000000 0 1` plus
one header line `# height factor ...`. Note that `verify` without `HF` scales heights by 10⁻⁶.
Seeded runs are deterministic: the same arguments and seed give the same output.

## Claims

Labels as in the reports: [Float] numerical, [Paper] proof on paper, [Conjecture].

**F1 [Float] Records with m + 1 crests, m = 2 .. 6.** k = 11663 has 3 crests (N = 9); its lifts
have 4, 5, 6, 7 (N = 3m + 3, h = m + 3, H1 = 0, no ghosts), nondegenerate (crest eigenvalue
ratio ≥ 0.143), degree and Morse checks pass. Flattened, the u-count is the same (2 in-plane
crests and m - 1 mirror pairs with W = 0). Verifier: **confirmed**, every equilibrium to 12-14
digits with seeds 11 and 22, residuals ≤ 4.9e-16, no ghost, no missing point; flattened records
u = m + 1, also the coplanar chain record. Caveat: a census cannot detect a missing pair of the
same R³ and R⁴ parity (crest + light saddle); completeness rests on the hit statistics.

```
$TMPDIR/search check $R/m2.cfg 30000 30000 101     # also seed 202; m = 3, 4, 5 alike
$TMPDIR/search check $R/m6.cfg 20000 10000 101
$TMPDIR/search check $R/k11663_flat.cfg 5000 0 3   # coplanar: also $R/cop_s11_m{3,4,5}.cfg
$TMPDIR/verify $R/m2.cfg 80000 30000 11 1000000 0 1   # seeds 11, 22; m = 2 .. 6
$TMPDIR/verify $R/m3.cfg 30000 0 9 0 0 1              # heights 0; m = 3 .. 6
$TMPDIR/verify $R/cop_s11_m5.cfg 30000 0 9 1000000 0 1
```

The agent's arguments for the coplanar censuses (`rec/cop_m*.txt`) are not in its report;
`5000 0 3` is its first flat check.

**F2 [Float] Nothing above m + 1.** About 9,400 one-charge additions (grow chains, coplanar
seeds 11-14 and nearly flat seeds 21, 22, 61), 52 fine charge scans of a fifth charge (qscan),
grid scans (scan2), symmetric charge scans (symq: at most m on 34 bases) and hill climbs
(climb, climbW, climbS): the maximum is m + 1 at every step. Verifier: **not verified**
(searches not rerun).

```
# coplanar chain, seed S = 11 .. 14 (chain_cop.sh); the next step reads $TMPDIR/cop_sS_m3_0.cfg
$TMPDIR/search grow $R/k11663_flat.cfg S 500 1500 3 $TMPDIR/cop_sS_m3 0 0
# nearly flat chain, seed S = 21, 22 (chain_nf.sh); $R/m3.cfg, m4.cfg, m5.cfg are its outputs
$TMPDIR/search grow $R/m2.cfg S 500 1500 3 $TMPDIR/nf_sS_m3 1 3e-4
$TMPDIR/search grow $R/m5.cfg 61 200 1200 3 $TMPDIR/nf_s61_m6 1 3e-4
$TMPDIR/search qscan $R/m2.cfg S 40 160 -5 -0.5 800 $TMPDIR/qs_sS 3e-4      # S = 1, 2, 3
$TMPDIR/search scan2 $R/k11663_flat.cfg Q -2.4 0.6 -1.6 1.8 36 36 1200 $TMPDIR/sc_Q 0
$TMPDIR/search symq S 400 100 600 $TMPDIR/sq_sS                               # S = 1, 2
$TMPDIR/search climbW $R/m3.cfg S 3000 1200 $TMPDIR/cw_m3_sS                  # S = 1, 2
$TMPDIR/search climbW $R/m4.cfg 3 3000 1200 $TMPDIR/cw_m4_s3
$TMPDIR/search climbS $R/m3.cfg S 2000 1000 $TMPDIR/cs_m3_sS                  # S = 1, 2
```

Here Q = 1e-3, 3e-3, 1e-2, 3e-2 (grids cut short). The report gives the `climbW` and `climbS`
commands without the output prefix (the last argument) and no arguments for `climb`
(`climb CFG SEED STEPS S OUT FLAT`; its logs are empty, the runs were killed).

**F3 [Float] Anatomy of k = 11663.** Two in-plane-type crests and one crest from a broken
mirror pair (its partner heavy, W/Σ|w| = +3.3e-3); flattened, the pair is a W = 0 crest pair
over an in-plane light saddle (u-count 3); heights × 3 give 2 crests. Verifier:
**confirmed** (heights × 3: N = 7, 2 crests; heights 0: N = 9, u = 3).

```
$TMPDIR/search check $R/k11663_flat.cfg 5000 0 3
$TMPDIR/search check $R/k11663_x3.cfg 5000 0 3
$TMPDIR/verify $R/m2.cfg 30000 10000 7 3000000 0 1   # heights x 3
$TMPDIR/verify $R/m2.cfg 30000 0 7 0 0 1             # heights 0
```

**F4 [Float] The bifurcations that create the excess (flat record, q4 → t q4).** N = 5 up to
t ≈ 0.96, a fold birth of crest + light saddle at t ≈ 0.965, the heavy companion of q4 crosses
W = 0 at t ≈ 0.981 (pitchfork into a W = 0 pair), fold deaths at t ≈ 1.011 and 1.12; 3 crests
for t in about [0.981, 1.011]. Base m = 1 (q4 = 0): 1 crest, 3 light saddles. Verifier:
**confirmed for the flat record** (transitions between 0.96 and 0.97, 0.98 and 0.9825, 1.01 and
1.0125). **E2**: the 3 % window holds only flat; in general position 3 crests only for t in
about (0.996, 1.011), about 1.5 %, the record 0.4 % above a fold.

```
$TMPDIR/search check $R/hq/f1.0.cfg 5000 0 3     # every $R/hq/f*.cfg and q*.cfg; see below
$TMPDIR/search check $R/base_m1_flat.cfg 5000 0 3
$TMPDIR/verify $R/m2.cfg 15000 0 5 0 4 T            # flat, T = 0.5 .. 1.1
$TMPDIR/verify $R/m2.cfg 15000 4000 5 1000000 4 T   # general position, T = 0.5 .. 1.05
```

The report does not give the agent's census arguments for the q4 scan (`./check` or
`./search10 check`); `5000 0 3` is its first flat check.

**F5 [Float] Pair doubling fails.** With heights killing the first-order splitting A_j of
mirror crest pairs, both halves of every pair were heavy at second order (B_j > 0) in all
trials, m = 3, 4, 5. Verifier: **not verified**.

```
$TMPDIR/search split2 $R/cop_s11_m3.cfg 3 150 $TMPDIR/split_m3   # also m4, m5
$TMPDIR/search split $R/cop_s11_m3.cfg SEED TRIALS             # m3, m4; arguments elided
$TMPDIR/search tilt $R/g_test_0.cfg 2 200 1500 $TMPDIR/tilt_gtest
```

**P1 [Paper] Lemma.** With exactly two negative charges, λ_max(Hess V) + W ≥ 0 at every
non-site point, equality iff the point and all sites are coplanar; [Float] minimum 1.1e-11 over
100,000 random points. Corollaries: where W < 0 only A_k degenerations; a point with vanishing
Hessian has W ≥ 0 ([Float] `degen`); lifts give exactly + 1 crest (sketch). Verifier: the
inequality and "equality ⇒ coplanar" are **correct**; **E1**: "iff" is false (in-plane points
with λ_max + W > 0), and the agent's coplanar Float line only tests that some eigenvalue is -W.

```
$TMPDIR/lemma 100000
$TMPDIR/verifyP1 $R/m2.cfg
$TMPDIR/search degen 3 1 40 40 800 $TMPDIR/dg_t3
```

**P2 [Paper] Identity c = (N - m - 1)/2 - H1 + S4 - M4** (nondegenerate, both signs of Q), from
the R³ degree and the R⁴ Poincaré-Hopf count; checked on every record of F1. Verifier:
**algebra correct**, N = 3m + 3 and H1 = 0 on all records. Evidence: the F1 commands.

**P3 [Paper, conditional]** Without ghosts and under Maxwell's bound N ≤ (m + 1)², c ≤ m(m + 1)/2;
for m = 2, c ≤ 3, attained by k = 11663. Verifier: **follows from P2**.

**C1 [Conjecture]** c(m) = m + 1 for m ≥ 2 (weaker: linear in m). Verifier: **still a
conjecture**; only c(m) ≥ m + 1, m = 2 .. 6, is confirmed.

**C2 [Conjecture]** A small height perturbation of a coplanar configuration has at most its
coplanar u-count of strict crests (B_j ≥ 0 on the kernel of the first-order splitting).
Verifier: not checked.

**Verifier side checks [Float].** Heights × 0.5 keep 4, 5, 6, 7 crests (m = 3 .. 6); heights × 2
give 3, 4, 6, 7.

```
$TMPDIR/verify $R/m3.cfg 20000 6000 9 500000 0 1    # and 2000000; m = 3 .. 6
```

## Smoke runs (this session)

- `lemma 100000`: identical to the agent's `lemma.txt`.
- `verifyP1 $R/m2.cfg`: identical to the verifier's `p1.txt`.
- `verify $R/m2.cfg 15000 0 5 0 4 1.0`: identical to the verifier's `scan/flat_t1.0.txt`
  (except the file name).
- `search grow $R/m2.cfg 21 500 1500 3 $TMPDIR/nf_s21_m3 1 3e-4`, stopped after trial 22: the
  first 10 lines are identical to the agent's `nf/s21_m3.txt` (except the file name).
- `search check $R/m2.cfg 3000 1000 101` (cut from 30000 30000): the same 9 equilibria to every
  printed digit as the agent's `rec/m2_check101.txt`; only hits and convergence counts differ.

## Left behind

- `Base.lean`, `Lib.lean`, `Main*.lean`: the pieces, inlined in `Search.lean` and `Lemma.lean`.
- `Search.lean`, `Search2.lean` .. `Search10.lean`: intermediate cumulative versions; each is a
  subset of `Search11.lean`, kept as `Search.lean`, with the same code.
- `Check.lean`: the first checker, the same code as `search check`.
- `Ver.lean`: superseded by `Ver2.lean` (kept as `Verify.lean`), which adds only `HF QI QT`.
- `chain_cop.sh`, `chain_nf.sh`, `runrec.sh`: their commands are above.
- Binaries and `.c` files of both directories.
- Test beds no claim cites: `tet.cfg`, `sy_test_final.cfg`, `sy_test_rand.cfg`,
  `tilt_test_best.cfg`, `g_test_1.cfg` .. `g_test_4.cfg`.
- Search outputs (`cop/`, `nf/` other than the records, `qs/`, `sc/`, `sq/`, `dg/` and
  `cop/tilt_gtest_best.cfg`): regenerable by the seeded commands above. The chain records that
  matter are here: `m3`, `m4`, `m5`, `m6` are `nf/s21_m3_0`, `nf/s21_m4_0`, `nf/s22_m5_0`,
  `nf/s61_m6_0`.
- The verifier's copies `m2.cfg` .. `m6.cfg` and `cop_m5.cfg`: identical to the agent's files
  kept here.
- Logs: `rec/*.txt` (the full censuses, printed in `reports/Lift.txt`), the grow, climb, scan
  and split logs, `lemma.txt` and `p1.txt` (printed in the reports), and the verifier's `out/`,
  `flat/` and `scan/` (their `SUMMARY` lines are in `reports/LiftCheck.txt`). All come from
  seeded deterministic runs of the programs here.
