# Bump gadgets: 2m − 1 crests (fifteenth session)

Work of two agents, moved here from the external scratch directories where it ran
(`/Volumes/helio-clytie/scratch/max/tmp/max.*`):

- `max.Img9lYq6`: the crest census from the construction angle (mechanism and construction).
  It found the bump gadget, a small positive charge on the descending axis of a light in-plane
  saddle, born in a fold at e = (27/4)^(1/3), which adds two crests; it built the record families
  gadA to gadD up to m = 7 with c = 2m − 1 crests, their tilts to general position, the local
  models and the searches for more. Report: `reports/Mechanism.txt`.
- `max.2K3fI9am`: the independent verifier of those records, with its own census written from
  scratch. It reproduced every gadD record and the sixth-session record exactly and found an
  error in the claim that a tilt of 10⁻⁵ keeps all 2m − 1 crests. Report:
  `reports/MechanismCheck.txt`.

The reports name the files by their old paths; the tables below say where each program and
record now lives. Labels: [Float] numerical evidence only, [Paper] argument on paper, [Sketch],
[Conjecture], as in the reports.

## Programs and records

Each program is one self-contained `.lean` file (the census library is inlined), documented in
its module docstring. All commands below run from `proofs/`, with binaries in `$TMPDIR`:

```
export TMPDIR=/Volumes/helio-clytie/scratch/max/tmp
G=Max/Hypotheses/PolyMax/Scratch/Census/Gadget
LEANC=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc
for p in Cen:cen Gadget:gadget Lift:lift R4:r4 Loc:loc Plan:plan Scan:scan Axis:ax \
    An:an R2:r2 Verify:ver3; do
  b=$TMPDIR/${p#*:}
  lake env lean -c $b.c $G/${p%:*}.lean && $LEANC -O2 $b.c -o $b
done
```

| File | Binary | Built there as | What it does |
| --- | --- | --- | --- |
| `Cen.lean` | `cen` | `XC.lean` | census of a record, plain (two seeds) or tilted |
| `Gadget.lean` | `gadget` | `XG.lean` (`gadget`, `gadget2`) | applies the bump gadget repeatedly |
| `Lift.lean` | `lift` | `XLi.lean` | lifts the best light saddle round after round |
| `R4.lean` | `r4` | `XR4.lean` | equilibria in R⁴ off R³, Morse relation |
| `Loc.lean` | `loc` | `XL.lean` to `XL5.lean` | local models: one charge near a critical point |
| `Plan.lean` | `plan` | `XP.lean` | plateau climbs on the planar excess Ep = M + N − S_h |
| `Scan.lean` | `scan` | `XSc.lean` | a third charge on a grid around the record |
| `Axis.lean` | `ax` | `XA.lean` | climbs in the axis family |
| `An.lean` | `an` | `XAn.lean` | where the small charge of the m = 2 record sits |
| `R2.lean` | `r2` | `X2.lean` | the m = 2 record at zero heights: base and charge sweep |
| `Verify.lean` | `ver3` | `V.lean` (verifier) | the verifier's census in R³ and R⁴, and its tilts |

`Loc.lean` joins the agent's five drivers `LocMain.lean` to `LocMain5.lean` as the modes `quad`,
`fold`, `max`, `ridge` and `fine` of one program, bodies unchanged (`./loc5 250 RHO` there is
`loc 250 fine RHO` here). `An.lean` read `base1.txt` from the working directory; here the file is
an optional argument. Otherwise only the layout changed: namespaces, wrapped lines, four
unused bindings prefixed with `_`, `String.mk` spelled `String.ofList`.

Records in `records/` (rows `x y z q`, the negative sites first):

| Records | What |
| --- | --- |
| `base1.txt` | m = 1 base: sites 0, 1, 2 of the sixth-session m = 2 record (k = 11663), heights 0 |
| `base90.txt` | m = 1 right-angle base of `max.h4LwjGZz` |
| `gadA_m2` .. `gadA_m6` | nested gadgets on `base1` |
| `gadB_m2` .. `gadB_m5` | nested gadgets on `base90` |
| `gadC_m2` .. `gadC_m7` | spread gadgets on `base90` (m = 6, 7 written after the report) |
| `gadD_m2` .. `gadD_m7` | spread gadgets on `base1`: the main record family |
| `gadD_m<m>.txt.tilt1e-5.s1.txt` | the gadD records tilted by 10⁻⁵ diam (`cen` seed 1), m = 2..7 |
| `gadD_m<m>.txt.tilt1e-{2,3,4}.s1.txt` | larger tilts, m = 3, 5, 7 |
| `rec2.txt`, `rec2flat.txt` | the sixth-session m = 2 record as found, and with heights 0 |
| `liftA_m3` .. `liftA_m8` | lifts of `rec2flat` |
| `liftA_m<m>.txt.tilt1e-4.s1.txt` | those tilted by 10⁻⁴ diam, m = 3..6 |
| `rec3a.txt` | m = 3 climb result with 5 crests (restart 0 of the climb from `liftA_m3`) |
| `liftB_m4` .. `liftB_m6` | lifts of `rec3a` |
| `my_m<m>_t<delta>_s<seed>.txt` | the verifier's own tilts of the gadD records (V3) |
| `ex2_*.txt`, `ex_m<m>_rand.txt`, `ex_m2_rec.txt` | logs of the climbs of C8 (see below) |
| `ax_m3.txt`, `ax_m4.txt` | logs of the axis climbs of C8, cut off when the runs were stopped |

The logs in `records/` are the only record of their runs, whose arguments the report does not
give. Their lines longer than 100 characters are folded: a line ending in `\` continues on the
next, and `perl -0pe 's/\\\n//g'` restores the log as written (trailing spaces stripped, and a
final newline added to the two cut-off `ax` logs).

## Claims of the agent (`reports/Mechanism.txt`)

**C1** [Float] Largest crest counts found: c(m) = 2m − 1 for m = 1..7, every census nondegenerate
with degree and Morse checks true; coplanar gadD records have m in-plane crests and m − 1 off-plane
pairs, and after a tilt of 10⁻⁵ all 2m − 1 crests are strict; M4 = S4 = 0 and c − h = −2 in R⁴
(m = 3, 4, 5 in the report; the log `r4_gadD.txt` finished m = 6, 7 after it). Independent
families gadA (m ≤ 6), gadB, gadC (m ≤ 5), and `rec3a` (m = 3, 5 crests).
Verifier: confirmed exactly for `base1`, gadD m = 2..7, coplanar and tilted, and `rec2` (V1, V2);
gadA, gadB, gadC and `rec3a` not rechecked.

```
$TMPDIR/cen $G/records/gadD_m<m>.txt 20000 plain                  # recD_m<m>_census.txt
$TMPDIR/gadget $G/records/base1.txt 6000 6 0.15 $TMPDIR/gadD 8 spread    # gadD.txt
$TMPDIR/gadget $G/records/base1.txt 4000 5 0.05 $TMPDIR/gadA 6           # gadA.txt
$TMPDIR/gadget $G/records/base90.txt 4000 5 0.05 $TMPDIR/gadB 6          # gadB.txt
$TMPDIR/gadget $G/records/base90.txt 6000 6 0.15 $TMPDIR/gadC 8 spread   # gadC.txt
cp $G/records/gadD_m<m>.txt $TMPDIR/ && $TMPDIR/cen $TMPDIR/gadD_m<m>.txt 16000 tilt 1e-5 1
$TMPDIR/r4 16000 $G/records/gadD_m{3,4,5,6,7}.txt.tilt1e-5.s1.txt         # r4_gadD.txt
$TMPDIR/cen $G/records/rec3a.txt 20000 plain
```

**C2** [Paper, elementary; Float-confirmed] For coplanar sites with all equilibria nondegenerate,
planar Poincaré–Hopf gives S + S_h = M + N + m + 1, and with the coplanar Morse relation
c − m = (M − 1 + [Q < 0]) + n21 + (N − S_h); in every record N = S_h = n21 = 0 and M = m.
Verifier: not checked beyond the planar count, which it calls elementary; the Morse identity is
true in each of its censuses. Program `Cen.lean` (the `morseCop` check and the counts in each
census); commands as in C1.

**C3** The bump gadget. (a) [Paper] On the descending axis the critical points satisfy
y (e − y)² = 1 and exist iff e ≥ (27/4)^(1/3) = 1.889882, born in a fold where the new point is a
planar maximum with W < 0 when rho = l₁ / l₂ < 1/2. Verifier: rechecked by hand, correct (V4).
(b) [Float] In the local model two crests (one in-plane, one pair) appear exactly on a window
1.89 ≤ e ≤ 1.98 (rho = 0.03), 1.95 (rho = 0.1), narrower for rho = 0.2, 0.3; never more than two.
Verifier: not checked. (c) [Float] So one charge adds two crests, and the new saddle has small
rho, so the gadget repeats. Verifier: not checked apart from the records (C1).

```
$TMPDIR/loc 250 fine 0.03     # loc_fine_0.03.txt; also 0.1, 0.2, 0.3       (b)
$TMPDIR/gadget ...            # as in C1                                     (c)
```

**C4** [Float] The sixth-session m = 2 record is a finite-size gadget: its small charge lies on
the descending axis of a base saddle (|cos| = 0.999998, rho = 0.290, e = d / L = 1.58); the charge
sweep at zero heights gives crests 1, 2, 3, 2, 1; the record rechecks with 3 strict crests and
M4 = S4 = 0. Verifier: the geometry not checked; `rec2` reproduced, 3 strict crests, M4 = S4 = 0
(V1, V2).

```
$TMPDIR/an $G/records/base1.txt
$TMPDIR/r2 6000                                    # r2.txt (the record is built in)
$TMPDIR/cen $G/records/rec2.txt 20000 plain        # rec2_census.txt
$TMPDIR/r4 20000 $G/records/rec2.txt $G/records/liftA_m{3,4,5,6}.txt.tilt1e-4.s1.txt  # r4_check
```

**C5** [Float] Local models with one charge never add more than two crests: saddle (coarse ≤ 1,
fine ≤ 2), maximum ≤ 2 counting the old maximum, linear ridge ≤ 1, cubic fold ≤ +1 (coarse,
stopped). Verifier: not checked.

```
$TMPDIR/loc 200 quad ; $TMPDIR/loc 200 max ; $TMPDIR/loc 300 ridge ; $TMPDIR/loc 200 fold
```

**C6** [Float] Lifting the record gives c = m + 1 (liftA, m = 2..8), lifting `rec3a` gives
c = m + 2 (liftB, m = 3..6), the gadget gives 2m − 1. Verifier: not checked.

```
$TMPDIR/lift $G/records/rec2flat.txt 12000 6 0.05 $TMPDIR/liftA   # liftA.txt
$TMPDIR/lift $G/records/rec3a.txt 8000 3 0.05 $TMPDIR/liftB       # liftB.txt
```

**C7** [Float] A small generic tilt keeps the count, a larger one loses gadgets: on gadD a tilt
of 10⁻⁵ keeps 2m − 1 strict crests for m = 2..7; 10⁻⁴ keeps m = 3, loses some for m = 5, 7;
10⁻³ and 10⁻² lose more; liftA keeps m + 1 at 10⁻⁶ and 10⁻⁴; an off-plane pair leaves exactly
one strict crest. Verifier: **error** (V3). With its own random tilts of 10⁻⁵ the count drops
for m = 5, 6, 7 for some seeds, and at 10⁻⁴ for m = 3..7; the W < 0 member of a pair can
annihilate with the in-plane saddle of the same pitchfork. The agent's tilted files remain valid
general-position records with 2m − 1 strict crests, so the lower bounds stand.

```
cp $G/records/gadD_m<m>.txt $TMPDIR/
$TMPDIR/cen $TMPDIR/gadD_m<m>.txt 16000 tilt 1e-5 1      # tiltD_m<m>_1e-5.txt; also 1e-4..1e-2
cp $G/records/liftA_m<m>.txt $TMPDIR/
$TMPDIR/cen $TMPDIR/liftA_m<m>.txt 10000 tilt 1e-4 1     # tiltA_m<m>_1e-4.txt
$TMPDIR/cen $TMPDIR/liftA_m<m>.txt 8000 tilt 1e-6 2      # tiltA_m<m>_1e-6.txt
```

**C8** [Float] Searches for more than 2m − 1 found none: plateau climbs on Ep from the 2m − 1
records, from random starts and from the record never raised Ep above m (the climb from
`liftA_m3` found `rec3a`); a third charge on a 24 × 24 grid at eps = 10⁻⁴, 10⁻¹ gives at most 4;
the axis family has at most one axis crest for m = 1..4. Verifier: not checked.

```
$TMPDIR/plan climb 3 13 3 1000 600 0.02 $G/records/liftA_m3.txt   # ex_m3_lift.txt, rec3a
$TMPDIR/plan climb 2 SEED R 800 S 0.02 $G/records/gadA_m2.txt     # ex2_gadA_m2.txt (*)
$TMPDIR/plan climb 2 SEED R STEPS S 0.02 $G/records/rec2flat.txt  # ex_m2_rec.txt (*)
$TMPDIR/scan $G/records/rec2flat.txt 3000 1e-4                    # scan_1e-4.txt; also 1e-1
$TMPDIR/ax 2 1 40 1500                                            # ax_m2.txt; m = 3, 4 (*)
```

(*) The report does not record these arguments. The `ax` arguments for m = 2 were recovered:
restart 0 of `ax 2 1 R 1500` reproduces `ax_m2.txt` exactly, and its histogram has 40 restarts.
The `ex2_*` climbs used 800 steps; `gadB_m2`, `gadB_m3` were their other starts; the random
climbs `ex_m<m>_rand.txt` had no START file. So the logs of these runs are kept in `records/`:
`ex2_gadA_m2.txt`, `ex2_gadB_m2.txt`, `ex2_gadB_m3.txt` (Ep = m in every restart),
`ex_m2_rand.txt`, `ex_m3_rand.txt`, `ex_m4_rand.txt` (Ep ≤ −1), `ex_m2_rec.txt` (Ep = 2),
`ax_m3.txt`, `ax_m4.txt` (at most one axis crest).

**C9** [Conjecture] c(m) = 2m − 1 for every m ≥ 1, counting u-points; the lower bound by iterating
the gadget is a [Sketch]. Verifier: its work confirms only the lower bounds c(m) ≥ 2m − 1 for
m = 2..7.

## Checks of the verifier (`reports/MechanismCheck.txt`)

**V1** [Float] Every record reproduces with the verifier's census: `base1` 1, gadD m = 2..7
coplanar 2m − 1 (m in-plane, m − 1 pairs with W = 0) and tilted 2m − 1 strict, `rec2` 3 strict;
identical under two seeds; degree and u-point Morse checks true, crest coordinates agree with the
agent's to 12–15 digits.

```
$TMPDIR/ver3 c3 $G/records/<rec> 30000 11 300     # out/c3_<rec>.s11, all 13 records
$TMPDIR/ver3 c3 $G/records/<rec> 60000 23 500     # out/c3_<rec>.s23
$TMPDIR/ver3 c3 $G/records/base1.txt 10000 3 200
```

**V2** [Float] R⁴ census: M4 = S4 = 0 for the tilted gadD records m = 2..7 and `rec2`, so
c − h + M4 − S4 = −2 = −1 − [Q > 0]. Sanity: for the coplanar `gadD_m2` it finds 194 points on the
degenerate circle of the off-plane pair.

```
$TMPDIR/ver3 r4 $G/records/gadD_m<m>.txt.tilt1e-5.s1.txt 20000 41 200
$TMPDIR/ver3 r4 $G/records/rec2.txt 20000 41 200
$TMPDIR/ver3 r4 $G/records/gadD_m2.txt 3000 5 0                    # r4test_coplanar_m2.txt
```

**V3** [Float] Error in C7: the verifier's own tilts lose crests. Strict crests of the tilted gadD
records (records `my_m<m>_t<delta>_s<seed>.txt`):

| m | 10⁻⁵, seeds 5, 6, 8, 9, 10, 11 | 10⁻⁴, seed 7 | 10⁻⁶, seed 5 |
| --- | --- | --- | --- |
| 2 | 3, 3 | 3 | |
| 3 | 5, 5 | 4 | |
| 4 | 7, 7 | 5 | |
| 5 | 8, 9, 9, 8, 8, 8 | 6 | 9 |
| 6 | 10, 11 | 7 | |
| 7 | 11, 13, 13, 10, 11, 10 | 8 | 13 |

Mechanism (m = 5, seed 5): the in-plane light saddle of the smallest gadget and its off-plane
crest pair form a pitchfork; the tilt annihilates the W < 0 member with the saddle.

```
$TMPDIR/ver3 tilt $G/records/gadD_m<m>.txt 1e-5 SEED $TMPDIR/my_m<m>_t1e-5_sSEED.txt
$TMPDIR/ver3 c3 $G/records/my_m<m>_t1e-5_sSEED.txt 20000 31 300   # out/c3_my_*
```

**V4** [Paper] C3 (a) rechecked by hand: the maximum of y (e − y)² is 4e³ / 27, so
e* = (27/4)^(1/3) with t = e − y = 2^(1/3) at the fold, and the Hessian of the charge there is
(l₂ / 2) diag(−1, 2, −1), giving V_xx = l₂ (rho − 1/2) and V_zz = l₂ (1/2 − rho). No program.

Not checked by the verifier: C3 (b), C4 (geometry), C5, C6, C8, and C2 beyond the planar count.

## Rerun on 19 December 2026

Each program was checked with `lake env lean -DwarningAsError=true`, compiled, and one command
from the reports rerun (shortened where long) on the records here, binaries in `$TMPDIR`. All
agreed with the old outputs, exactly up to the file path printed in the first lines:

- `cen $G/records/gadD_m2.txt 20000 plain`: `recD_m2_census.txt` exactly.
- `gadget $G/records/base1.txt 6000 1 0.15 $TMPDIR/gadD 8 spread` (one round of six): the first
  four lines of `gadD.txt`, and `gadD_m2.txt` byte for byte. `gadget $G/records/base1.txt 4000 1
  0.05 $TMPDIR/gadA 6` (nested, one round): `gadA_m2.txt` byte for byte, so the final source also
  reproduces the older `gadget` binary.
- `lift $G/records/rec2flat.txt 12000 1 0.05 $TMPDIR/liftA` (one round of six): the first lines
  of `liftA.txt`, and `liftA_m3.txt` byte for byte.
- `r4 20000 $G/records/rec2.txt`: the first line of `r4_check.txt`.
- `loc 250 fine 0.3` and `loc 200 quad`: `loc_fine_0.3.txt` and `loc_quad.txt` exactly (the
  `quad` driver was built with an older crest filter in `bcount`; the counts are the same).
- `plan climb 3 13 1 1000 600 0.02 $G/records/liftA_m3.txt` (one restart of three): restart 0
  of `ex_m3_lift.txt` exactly, the climb that found `rec3a` (M = 3, Slight = 7).
- `scan $G/records/rec2flat.txt 3000 1e-1 4 -1.6666666666666667 -1.0 -1.5 -0.95 5` (cells 6 to 9
  of rows 1 to 4 of the 24 × 24 grid): `0000`, `1100`, `1110`, `1111`, as in `scan_1e-1.txt`.
- `ax 2 1 1 1500`: restart 0 of `ax_m2.txt` exactly.
- `an $G/records/base1.txt`: rho = 0.290380, distance 0.927533, |cos| = 0.999998,
  e = d / L = 1.583799, as in C4.
- `r2 6000`: `r2.txt` exactly.
- `ver3 c3 $G/records/my_m5_t1e-5_s5.txt 20000 31 300`: `out/c3_my_m5_t1e-5_s5.txt` exactly
  (8 strict crests, V3); `ver3 tilt $G/records/gadD_m5.txt 1e-5 5 OUT` writes
  `my_m5_t1e-5_s5.txt` byte for byte.

## Left behind

- Programs that back no claim: `R1.lean` (`r1`, an early coarse version of the `r2` sweep),
  `Homo.lean`, `HomoMain.lean` (`homo`, the homotopy to a symmetric record, a failure in the
  report), `Sym.lean` (`sym`, stopped unfinished), `Sph.lean` (`sph`), `T.lean` (`t`, a test).
- Intermediate copies: the library parts `Lib.lean`, `CenLib.lean`, `LiftLib.lean`, `GadLib.lean`,
  `Loc.lean`, `LocMain*.lean`, `Plan.lean`, `PlanMain.lean`, `R4.lean`, `R4Main.lean`,
  `Axis.lean`, `AxMain.lean`, `Cen.lean`, `CenMain.lean`, `Lift.lean`, `Gadget.lean`, `An.lean`,
  `Scan.lean`, `R2.lean`, inlined in the programs here; the concatenations `X*.lean` of the
  dropped programs; the binary `gadget`, built a minute before `gadget2` from an earlier
  `XG.lean` (the final source, `Gadget.lean` here, reproduces its gadA run), and `loc` to `loc4`
  (older library, same computation). The verifier's `VLib.lean`, `VMain.lean` (concatenated in
  `V.lean`), `parse.lean` and `tilt.lean` (fragments merged into `V.lean`).
- Duplicates: the verifier's `in_*.txt`, byte-identical copies of the agent's records.
- Unused record: `rec2norm.txt` (input of the dropped homotopy).
- The other output logs (`*_census.txt`, `tilt*.txt`, `loc_*.txt`, `ex_m3_lift.txt`,
  `scan_*.txt`, `ax_m2.txt`, `r1.txt`, `r2.txt`, `r4_*.txt`, `homo.txt`, `sym_*.txt`,
  `planclimb_*.txt`, `gad*.txt` and `lift*.txt` logs, the verifier's `out/`): those behind a
  claim come back from a command above, those of dropped programs back no claim, and the full
  equilibrium lists of the main records are in the reports. Note that `r4_gadD.txt` finished
  m = 6, 7 after the report was written (M4 = S4 = 0, relation true). Also the empty logs of
  stopped runs (`ex_m3_rec3a`, `ex_m4_liftA`, `ex_m4_liftB`, four `planclimb_*`), the `.c` files
  and the binaries.
- The reports keep their lines as the agents wrote them, many longer than 100 characters.
