# Cells: the support certificate beyond one side (round three on M ≤ m)

The 19 December 2026 inquiry studied the three-atom certificate with positive sources
on both sides of the marks. For a circle function Q = A|x|² + Bx + C − y and sources
p = (ξ, η), each |x − p|² − 2ηQ is a signed combination of r_a², r_b² and 1. On the circle
the resulting potential agrees with the original. The round-three report and numerical
records are preserved unchanged.

The 20 December 2026 continuation proves C3 in Lean for the actual space potential
on the open upper section z > 0, A(x²+y²+z²)+Bx+C−y = 0. Sites lie in z = 0, the two
marks are (±1,0,0), and the charges away from the marks are nonnegative. A constrained
nondegenerate local maximum excludes every other local maximum and every other stationary
point with negative semidefinite constrained Hessian. Nondegeneracy uses a regular C²
parametrization and the ordered-pair Hessian of the pullback at the critical point.
See `reports/Section.txt`. The rim is excluded and the linear counting bound remains open.

The continuation also proves the planar contact, osculating maximum and comparison
statements C2, C4, C5 and the local part of C7. See `reports/Contact.txt`. The upper
section of the osculating sphere is empty. Its analytically continued profile lives
on a planar hyperbolic cell.

For fixed A,B the intercept sweep has strictly increasing vertical moment and strictly
convex maximal value on each interval supporting a nondegenerate section maximum at every
intercept, provided at least one positive site lies off the axis. Selection regularity is
proved. `reports/Sweep.txt` also covers the C6 boundary comparison.

About every physical nondegenerate maximum in the upper half-plane, the concentric
spheres have a first positive radius lacking a nondegenerate local maximum on the open
upper hemisphere. Before that radius the potential at the moving maximum has a strict
quadratic lower bound and the radii lie in explicit shells around distances to positive
far sources. See `reports/Spheres.txt`.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.1joqNKpX`: the work directory of this agent
  (binaries, C files, private object files, run logs `defect_bed.log`, `defect_rand.log`,
  `oscul_runs.log`, `axioms.log`). Nothing here reads it.
- The library `Offplane.Side.Source` supplies the kernel certificate and both pairings.
  `Wall.lean` adapts the calculation of `../Support/Wall.lean` to the present inquiry.
  `Local` supplies the derivative test and `Challenge.Statement` the space potential.
- Test beds `gadA_m2`, `gadB_m2`, `gadC_m2`, `gadD_m2`, `gadD_m3`, `m3c5`: copied unchanged from
  `../Search/records/`. `dep14`: case 14 of claim X4 of `../Sides/reports/Sides.txt` (row 15 of
  `../Sides/records/dep2.txt`, the pole `(−1.515844, 2.653815)` with charge `0.032242`).

## Files

Lean proofs (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

| file | content |
| --- | --- |
| `Circle.lean` | `rad_atoms`, `section_atoms`, the osculating radicand, its hyperbolic form |
| `Wall.lean` | derivatives and edge weights of one signed atom |
| `TwoSided.lean` | the certificate for three atoms with signed coefficients, strict form |
| `Chart.lean` | regular C² parametrization, `localMax_iff`, empty osculating section |
| `Cone.lean` | actual derivatives, `unique_weak` and `unique` on the open chart |
| `Section.lean` | potential and local maxima on the upper section, `unique_stationary` |
| `Plane.lean` | `hess_comp`, `planar_max_iff` and the planar chart |
| `Contact.lean` | `osc_hess`, `vertical`, `critical_hess`, `osc_iff`, `osculating_maximum` |
| `Gap.lean` | `quantitative`, `at_max` and `strict` |
| `Cell.lean` | `cell_iff`, `strict` and `unique` for the continuation on the cell |
| `Compare.lean` | `one_way`, `domination`, `tangent`, `pair`, `pair_critical` |
| `Envelope.lean` | stationary derivative formulas and local continuation in `persist` |
| `Variation.lean` | physical `rate_eq`, `hess_time`, `curvature_pos` and `flux_spatial` |
| `Sweep.lean` | `strict_slope`, `strict_value`, `missing_between` and `spatial` |
| `Rim.lean` | `in_lens`, `differential`, `identity` and `bound` for C6 |
| `Birth.lean` | `sphere`, `height_deriv`, `enters`, `start` and `small` |
| `Growth.lean` | `small_run`, `far_source`, `selection`, `tangent` and `growth` |
| `Shell.lean` | `close`, `shell`, `missing` and `bounded` |
| `Exit.lean` | `near`, `open_radii`, `run_iff` and `exists_first` |

`Circle.lean` imports Mathlib only. Its theorems: `rad_atoms`, `rad_on_circle`, `section_atoms`,
`lift_paraboloid`, `lift_circ`, `lift_plane`, `circ_osc`, `rad_osc`, `rad_osc_base`,
`rad_osc_le_near`, `rad_osc_ge_far`, `circ_osc_hyp`, `rad_osc_near`, `rad_osc_far`,
`rad_osc_pos_iff`, `rad_osc_far_pos`, `tangent_bound`, `source_ge_tangent`.

The main theorems in `TwoSided.lean` include
`three_atom_certificate` (D ≥ 0 where the Hessian is negative semidefinite at both points),
`source_quantitative` and `three_atom_quantitative` (D ≥ cert, no condition),
`strict_certificate` (D > 0 if the Hessian is definite at the first point and the points differ),
`no_second_maximum` (at most one nondegenerate maximum), `circle_certificate`, `phi_circle`,
`L_circle`, `L_section`, `phi_section`, and the lemmas `hasDerivAt_phi_bb`, `source_form`,
`form_first`, `form_second`, `edge_form`, `cert_split`, `fin3_pairing`, `pairing_nonneg_A1`,
`pairing_nonneg_A2`, `pairing_pos_A1`, `A1_pos`. `StrictCertificate` is a `def` of type `Prop`,
proved by `strict_certificate`. No open statement is left in the Lean files.

Lean `Float` programs (Lean core only, evidence only):

| file | binary | content |
| --- | --- | --- |
| `Defect.lean` | `defect` | the defect of every source at pairs of maxima and on samples |
| `Oscul.lean` | `oscul` | osculating and circle functions, cells, domination, four atoms |
| `Pencil.lean` | `pencil` | the pencil identity and the best circle through two points |
| `CheckCells.lean` | `checkcells` | independent jet computations |

The verifier program references a planned `CellsCheck.txt`. The inherited checkout contained
only `reports/Cells.txt`. Its original report is preserved. The geometric proof is described
separately in `reports/Section.txt`.

## Records

`records/`: `gadA_m2.txt`, `gadB_m2.txt`, `gadC_m2.txt`, `gadD_m2.txt`, `gadD_m3.txt` (rows
`x y z q`, the negative sites first), `m3c5.txt`, `dep14.txt` and `dep14_q00318.txt`,
`dep14_q0032066.txt`, `dep14_q0032418.txt`, `dep14_q00326.txt` (one `CFG` line each; `dep14` with
the charge of its near source set to 0.0318, 0.032066, 0.032418, 0.0326). The programs map the
two negative sites to `(∓1, 0)` and keep the charges.

## Building and running

From `proofs/`, with the external environment exported as in `AGENTS.md`, run these commands
for a private build and audit of all 276 public theorem closures.

```sh
W=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
B=Max/Hypotheses/PolyMax
D=$B/Scratch/Maxima
E=Max/Hypotheses/Electrostatics
S=$B/Offplane/Side
export LEAN_PATH="$W/olean:$(lake env printenv LEAN_PATH)"
mkdir -p "$W/olean/$D/Cells" "$W/olean/$S" "$W/olean/$B/Challenge" "$W/olean/$E"
for f in $E/Coulomb $E/Kelvin $B/Basic $B/Challenge/Statement $B/Local \
    $S/Kernel $S/Loewner $S/Source; do
  "$L/lean" -DwarningAsError=true -o "$W/olean/$f.olean" "$f.lean" || exit 1
done
N=Max.Hypotheses.PolyMax.Scratch.Maxima.Cells
: > "$W/Audit.lean"
: > "$W/Names"
for f in Circle Wall TwoSided Chart Cone Section Plane Contact Gap Cell Compare \
    Envelope Variation Sweep Rim Birth Growth Shell Exit; do
  src=$D/Cells/$f.lean
  "$L/lean" -DwarningAsError=true -o "$W/olean/$D/Cells/$f.olean" "$src" || exit 1
  echo "import $N.$f" >> "$W/Audit.lean"
  awk -v n="$N.$f." '/^theorem / { print "#print axioms " n $2 }' "$src" >> "$W/Names"
done
cat "$W/Names" >> "$W/Audit.lean"
"$L/lean" -DwarningAsError=true "$W/Audit.lean"
```

For a Float program replace `X` with `Defect`, `Oscul`, `Pencil` or `CheckCells` and `x` with
the corresponding binary name.

```
"$L/lean" -DwarningAsError=true -c $W/x.c $D/Cells/X.lean
$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $W/x.c -o $W/x
```

With `R=$D/Cells/records`:

- `$W/defect bed FILE [NS] [SEED] [GRID]`, `$W/defect rand M MPLUS NCFG SEED NS`
- `$W/oscul chk M MPLUS NCFG SEED NS`, `$W/oscul bed FILE [GRID] [SEED]`,
  `$W/oscul mono FILE|rand:M:MPLUS:SEED NS SEED`, `$W/oscul four M MPLUS NCFG SEED NS`
- `$W/pencil bed FILE [GRID] [SEED] [NTH]`, `$W/pencil mono FILE|rand:M:MPLUS:SEED NS SEED [NTH]
  [CAP]`

The inherited checker lists its full argument grammar in the module docstring. Two short
reproduction commands are `$W/checkcells self 1000 1` and `$W/checkcells hcens $R/dep14.txt 60`.

## Claims

Labels as in the report. "Lean" names the theorems; "Paper" has its proof in the report.

| claim | label | where | command |
| --- | --- | --- | --- |
| P1 defect functional of a pair | Paper | report 2 | `oscul four` (moments) |
| P2 four atoms | Paper, Float | report 2 | `oscul four 3 1 10 1 2000` and three more |
| P3 no region repairs a near source | Paper | report 2 | none |
| C1 three atoms, signed coefficients | Lean | `TwoSided.lean` | check as above |
| C1′ circle functions | Lean | `Circle.rad_atoms`, `TwoSided.circle_certificate` | check |
| C2 osculating function, cell | Lean | `Contact.contact`, `Cell.cell_iff` | check |
| C3 upper sections of space | Lean | `Section.unique_stationary`, `Section.unique` | check |
| C4 domination | Lean | `Compare.domination`, `Compare.tangent` | check |
| C5 pair inequality | Lean | `Compare.pair`, `Compare.pair_critical` | check |
| C6 pencil identity | Lean | `Rim.identity`, `Rim.bound` | check |
| C7 maximum of the continuation | Lean | `Contact.osculating_maximum`, `Cell.unique` | check |
| C7 fixed-point index | Sketch | report 5 | none |
| Intercept sweep | Lean | `Sweep.spatial`, `Sweep.missing_between` | check |
| First missing hemisphere | Lean | `Birth.small`, `Exit.exists_first` | check |
| Concentric bounds | Lean | `Growth.growth`, `Shell.shell` | check |
| F1 defects at pairs of maxima | Float | `Defect.lean` | `defect bed $R/gadB_m2.txt 1500 1 40` |
| F2 random two-sided statistics | Float | `Defect.lean` | `defect rand 3 1 20 1 1000`, four more |
| F3 certificate of `Φ_Q`, contact | Float | `Oscul.lean` | `oscul chk 3 1 10 1 2000`, three more |
| F4 cells, C4, C5 on beds | Float | `Oscul.lean` | `oscul bed $R/dep14.txt 60 1`, `oscul mono` |
| F5 pencil | Float | `Pencil.lean` | `pencil bed $R/dep14.txt 60 1 400` |
| F6 four atoms, moments of T | Float | `Oscul.lean` | `oscul four 4 2 10 2 2000` |
| R1 Voronoi separation | Refuted | `records/dep14.txt` | `oscul bed $R/dep14.txt 60 1` |
| R2 monotone in mutual cells | Refuted | `records/dep14.txt` | `oscul mono $R/dep14.txt 30000 1` |
| R3 fourth atom concave | Refuted | `Oscul.lean` | `oscul four 3 1 10 1 2000` |
| O1 S2 | Conjecture | report 8 | none |

The runs behind each Float claim, with their arguments:

- F1: `defect bed $R/B.txt 1500 1 40` for `B` in `gadA_m2`, `gadB_m2`, `gadC_m2`, `gadD_m2`,
  `gadD_m3`, `m3c5`; `defect bed $R/dep14.txt 1500 1 60`.
- F2: `defect rand` with `3 1 20 1 1000`, `4 2 20 2 1000`, `3 0 10 3 1000`, `2 2 10 4 1000`,
  `5 2 10 5 1000`.
- F3: `oscul chk` with `3 1 10 1 2000`, `4 2 10 2 2000`, `3 3 10 3 2000`, `3 0 10 4 2000`.
- F4: `oscul bed $R/B.txt 40 1` for `B` in `gadB_m2`, `gadC_m2`, `gadD_m3`, `m3c5`;
  `oscul bed $R/dep14.txt 60 1`; `oscul mono $R/B.txt 30000 1` for the same five and
  `oscul mono rand:3:1:S 30000 1` for `S` in 1, 2, 4. The window of two maxima of R1:
  `oscul bed $R/dep14_qN.txt 60 1` for the four records.
- F5: `pencil bed $R/B.txt 40 1 400` for `B` in `gadB_m2`, `gadD_m3`, `m3c5`;
  `pencil bed $R/dep14.txt 60 1 400`; `pencil mono F 30000 1 40 80` for `F` in
  `$R/gadB_m2.txt`, `$R/m3c5.txt`, `$R/dep14.txt`, `rand:3:1:1`, `rand:3:1:2`.
- F6: `oscul four` with `3 1 10 1 2000`, `4 2 10 2 2000`, `3 0 10 3 2000`, `3 3 10 4 2000`.
