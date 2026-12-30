# Support: (GK) for one-sided configurations, hence T1 (round two on M ≤ m)

Fifteenth session (19 December 2026), round two of the attack on M ≤ m, the main result of the
round. For a positive measure μ on the closed lower half-space (every planar one-sided
configuration), the sweep onto the wall Σ and one algebraic identity (Theorem A) give a pointwise
certificate for the defect D(x₁ → x₂) of the u-gradient F = grad_u P (Theorem 1), hence (GK) on
the set where Hess_u P ≤ 0 (Theorem 2) and T1: F is injective there, so f = P - α/r_a - β/r_b has
at most one local maximum in H+, degenerate or not (Corollary 3). The algebra (Theorem A, Löwner's
positivity, the pairing with the Hessian, (GK) for finitely many wall atoms) and the derivative
formulas of one wall source are Lean (`Core.lean`, `Wall.lean`); the sweep, differentiation under
the integral and the strict forms are Paper; every statement was also tested in `Float`. The
verifier found all 14 claims valid.

## Sources

- `/Volumes/helio-clytie/scratch/max/tmp/max.XqJaaw2x`: the prover. `REPORT.txt` (now
  `reports/Support.txt`); `lean/Full.lean` (now `Core.lean`) and its partial copies
  `lean/Core.lean`, `LoewnerPart.lean`, `DefectPart.lean`, `SourcePart.lean`, `PairingPart.lean`,
  `CapPart.lean`; Float programs built by `build.sh NAME BIN parts...` from the parts `LPLib.lean`
  (Big-M simplex, generator, argument parsing), `SciLib.lean` (`sci`), `Jets.lean` (x-jets to
  u-Hessian) and one `XMain.lean` per program; output logs `gk2_runs.log`, `mi_runs.log`.
- `/Volumes/helio-clytie/scratch/max/tmp/max.JT447p3q`: the adversarial verifier. `REPORT.txt`
  (now `reports/SupportCheck.txt`); `lean/Wall32.lean` (now `Wall.lean`, section 3.2 in Lean) with
  its check log; a byte-identical copy `lean/Full.lean` of the prover's file; `V.lean` (own
  program, now `Verify.lean`) and `P.lean` (own harness for R1, now `PeanoCheck.lean`); output
  logs `runs_*.log`; `rerun/` (the prover's binaries rerun).
- Records read by the commands but kept elsewhere: the test beds `gadA_m2`, `gadB_m3`, `gadC_m2`,
  `gadD_m2` of `max.Img9lYq6` and `m3c5`, `m4c7`, `m5c9b` of `max.qJM8pI2z`, read by `v bed`.
  They are copied into `records/` unchanged (rows `x y z q` with the negative sites first for the
  `gad` beds, one `CFG` line for the others; `v bed` reads both).

## Files

Lean proofs (checked with `lake env lean -DwarningAsError=true`, no `sorry`, axioms `propext`,
`Classical.choice`, `Quot.sound`):

| file | from | content |
| --- | --- | --- |
| `Core.lean` | `lean/Full.lean` (prover) | Theorem A, Löwner, pairing, `gk_abstract` |
| `Wall.lean` | `lean/Wall32.lean` (verifier) | section 3.2: derivatives of one wall source |

Both files keep their statements and proofs; the changes are the namespace, narrower Mathlib
imports (the sources imported all of Mathlib), the removal of the closing `#print axioms` lines
and wrapped long lines. In `Wall.lean` each tactic `first | (norm_num; done) | ...` that closed a
`congr_deriv` goal is replaced by the alternative that succeeded (`norm_num; field_simp`, once
`norm_num; ring`); the linter flagged the others as unreachable, an error under
`warningAsError`. Neither file needs private library declarations; neither imports the library.

Programs (each self-contained: the parts it was built from are inlined in the order `build.sh`
concatenated them; nothing is changed but the namespace, the name `run` for the old `main`, a
top-level `main` that calls it, and wrapped lines: long comments and docstrings broken at spaces,
trailing comments of structure fields moved above the field, long `IO.println s!"..."` split into
`IO.println <| s!"..." ++ s!"..."` with the same text, long expressions broken between operands):

| file | binary | built from | role |
| --- | --- | --- | --- |
| `Master.lean` | `mi` | LPLib, SciLib, MIMain | F1: Theorem A, identity and sum of squares |
| `EndToEnd.lean` | `gk2` | LPLib, SciLib, Jets, GK2Main | F2: Theorems 1, 2, Corollary 3 |
| `Pointwise.lean` | `pci` | LPLib, PCIMain | F3: Theorem 1, first driver |
| `CertLp.lean` | `cert1` | LPLib, Cert1Main | F4: certificate LP on wall measures |
| `MuZero.lean` | `mu0` | LPLib, Mu0Main | F4: Ψ ≥ 0 for n = 3 on a grid |
| `Peano.lean` | `peano` | LPLib, PeanoMain | R1: the matrix Peano kernel |
| `Verify.lean` | `v` | the verifier's `V.lean` | the verifier's checks |
| `PeanoCheck.lean` | `p` | the verifier's `P.lean` | the verifier's harness for R1 |

All import nothing.

Records (`records/`): `gadA_m2.txt`, `gadB_m3.txt`, `gadC_m2.txt`, `gadD_m2.txt` (rows),
`m3c5.txt`, `m4c7.txt`, `m5c9b.txt` (one `CFG` line each, longer than 100 characters). All have
positives on both sides of the line through the negative charges, so they lie outside the scope
of the theorems; the verifier ran them as a control. The other programs generate their
configurations from a seed.

Reports: `reports/Support.txt` (prover), `reports/SupportCheck.txt` (verifier), copied verbatim
(neither had trailing spaces; lines longer than 100 characters kept as written). Paths in the
reports name the source directories.

## Building and running

From `proofs/`, with `TMPDIR=/Volumes/helio-clytie/scratch/max/tmp` and
`LAKE_CACHE_DIR=/Volumes/helio-clytie/scratch/max/lake-cache`:

```
F=Max/Hypotheses/PolyMax/Scratch/Maxima/Support; R=$F/records; B=$TMPDIR/support; mkdir -p $B
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
lake env lean -DwarningAsError=true $F/Core.lean
lake env lean -DwarningAsError=true $F/Wall.lean
lake env lean -c $B/mi.c $F/Master.lean && $L/leanc -O2 $B/mi.c -o $B/mi
```

and the same for every program with the binary name of the table. In the commands below a
binary `x` is `$B/x`; the commands of the reports (`./x ...`) are the same.

## Claims

Labels of the prover: Paper, Sketch, Float, Conjecture, Lean, Refuted. "Verdict" is that of
`reports/SupportCheck.txt`, whose claim names are given in brackets. A Paper claim has no program
of its own; the programs listed are its float checks.

- **Theorem 1** (pointwise certificate; Paper, algebra in Lean, Float; valid
  [T1-pointwise-certificate]). For all x₁, x₂ in H+, D(x₁ → x₂) ≥ Σ A1(ρ_i,ρ_j) W_ij(x₁) +
  Σ A2(ρ_i,ρ_j) W_ij(x₂), strict when x₁ ≠ x₂ and μ charges the open half-space. Lean: Theorem A
  below and `Wall.lean`. Float: F2, F3 below. Check: `v sweep 300`, `v sweep 600` (the sweep
  3.1), the 36 runs of `v pci` (float-end-to-end below).
- **Theorem 2** (GK, strong form; Paper, Lean `Core.gk_abstract` for finitely many wall sources
  given 3.2; valid [GK-strong, gk-abstract]). If Hess_u P ≤ 0 at x₁ and x₂ then D(x₁ → x₂) ≥ 0,
  strictly under the conditions of the report. Lean: `Core.lean`, `gk_abstract`, `A1_pairing`,
  `A2_pairing`, `gram_pairing`; the formulas of 3.2 are `Wall.lean`; the instantiation of
  `gk_abstract` with them is not written. Float: the K × K pairs of F2 (1.7 million, 0 failures)
  and of `v pci` (1,390,254 pairs, D ≤ 0 twice, both rounding).
- **Corollary 3** (T1, strong form; Paper; valid [T1-strong]). Monotonicity of F on K0, hence at
  most one local maximum of f in H+. Float: the `MON failures` of F2 and of `v pci` (0).
- **Theorem A** (master inequality; Lean `Core.source_certificate`, sum of squares Paper + Float;
  valid [TheoremA-source-certificate, core-identity, equality-case]). Lean: `Core.lean`,
  `core_identity`, `master_identity`, `master_nonneg`, `master`, `defect_nonneg`,
  `source_certificate`. Float (F1): `mi 2 40000 1 0`, `mi 3 40000 2 0`, `mi 4 40000 3 0`,
  `mi 6 40000 4 0`, `mi 8 40000 7 0` (max gap 6.4e-15, no negatives); integral form
  `mi 3 400 5 20000`, `mi 5 400 6 20000` (gap ≤ 1.8e-14). Check: `v tha 60000 1`,
  `v tha 60000 2` (min Ψ/abs -3.1e-16; the `EQ` lines are the equality cases).
- **Löwner positivity** (Lean; valid [loewner-psd]). `Core.lean`, `gram_mul_sub`, `gram_self`,
  `gram_psd`, `loewnerPSD`.
- **Pairing, section 3.4** (Lean; valid [pairing]). `Core.lean`, `gram_pairing`, `A1_pairing`,
  `A2_pairing`.
- **Sections 3.1 and 3.2** (sweep and derivatives; Paper, (b) now Lean; valid
  [sweep-and-derivatives]). Lean: `Wall.lean`, `hasDerivAt_phi_a`, `hasDerivAt_phi_b`,
  `hasDerivAt_phi_ab`, `hasDerivAt_phi_aa`, `W_ab`, `W_ac`, `defect_formula`. Check:
  `v src 40000 2 1 1 6`, `v src 40000 4 5 0`; `v sweep 300`, `v sweep 600`. The report quotes the
  sweep error as "1.1e-5 -> 2.7e-6": these are the first sample of each run; the `SWEEP` summary
  line gives the maximum over the 12 samples, 9.4e-4 and 5.6e-4, at points on the line x₂ = 0
  near a shallow source (rerun here, same lines as the verifier's `runs_core.log`).
- **Lemma A** (round one, `max.ppAZeYjO`; Paper; valid [LemmaA]). No program.
- **F1** (Float; valid, rerun [float-end-to-end]). See Theorem A. Rerun by the verifier:
  `mi 3 40000 2 0`, `mi 8 40000 7 0`.
- **F2** (Float; valid, rerun [float-end-to-end]). `gk2 M 60 SEED 3000 MODE` for M = 1, 2, 4, 8,
  MODE = 0 ... 6 and SEED = 10 MODE + M (28 runs, the seeds as in the prover's `gk2_runs.log`):
  0 GK and monotonicity failures, margins -5.9e-17 to 8.4e-11. Control `gk2 2 60 77 3000 7`
  (137607 of 360000 pairs violate Theorem 1). Rerun by the verifier: `gk2 2 60 42 3000 4`,
  `gk2 2 60 77 3000 7`.
- **F3** (Float; valid, rerun [float-end-to-end]). `pci 1 300 1 2000 0`, `pci 3 300 2 2000 0`,
  `pci 6 200 3 2000 0` (0 violations); control `pci 2 300 5 2000 1` (252721 violations). Rerun by
  the verifier: `pci 3 300 2 2000 0`, `pci 2 300 5 2000 1`.
- **F4** (Float; not checked). `cert1 40 1` (optimum ≥ 0 in 40 of 40, both dual forms of rank
  one); `mu0 300 1 80 3.0` (Ψ ≥ 0 for n = 3, 300 triples).
- **Verifier's end to end** (Float; [float-end-to-end]). `v pci M 30 S 1200 MODE` with
  S = 10 M + MODE for M = 1, 2, 4, 8 and MODE = 0, 1, 2, 3, 4, 6, 7, 8, 9 (36 runs, 5,184,000
  pairs, min margin -3.4e-16). Beds, outside the scope: `v bed $R/gadA_m2.txt 4000 1` and the same
  for `gadB_m3`, `gadC_m2`, `gadD_m2`, `m3c5`, `m4c7`, `m5c9b` (the pointwise inequality fails on
  at least one side of each; no (GK) failure on the sampled pairs of K × K).
- **R1** (Refuted; valid [refuted-peano-matrix]). The matrix Peano kernel M(t) is not positive
  semidefinite: `peano 200 1 2000` (identity error 0, min 2x2 minor ratio -4.41, min det ratio
  -0.51). Check: `p` (identity to 1e-6, ρ = (0.2308, 0.5705, 1.5644), t = 0.975,
  `vᵀ M v = -1.96`).
- **R2** (Refuted, by hand; not checked). No program.
- **R3, R4** (Discarded; not checked). No program.
- **R5** (Float; valid [refuted-two-sided]). Two-sided configurations: Theorem 1 fails (the
  controls of F2, F3). Check: `v pci M 30 S 1200 5` with S = 10 M + 5, M = 2, 4, 8 (51481, 37066,
  53035 violations of 144000).
- **n = 2 by N(τ) and by a Peano kernel** (superseded by Theorem A). No program.

## Smoke runs (this move)

Every `.lean` file passes `lake env lean -DwarningAsError=true`. Every program was compiled from
`proofs/` with binaries in `$TMPDIR` and run next to the source binary (the prover's `mi`, `gk2`,
`pci`, `cert1`, `mu0`, `peano`, the verifier's `v`, `p`) with the same arguments; the outputs are
identical:

- `mi 3 2000 2 0`, `mi 3 20 5 2000`; `gk2 2 2 42 300 4`, `gk2 2 2 77 300 7`;
  `pci 3 5 2 300 0`, `pci 2 5 5 300 1`; `cert1 2 1`; `mu0 10 1 30 3.0`; `peano 10 1 300`.
- `v tha 2000 1`, `v src 2000 2 1 1 6`, `v sweep 40`, `v pci 2 2 25 200 5`,
  `v bed $R/gadA_m2.txt 200 1`, `v bed $R/m3c5.txt 200 1`.
- `p` (the full run, no arguments): identical to the verifier's `runs_peano.log`. `v sweep 300`
  and `v sweep 600` give the `SWEEP` lines of `runs_core.log`; `v pci 1 30 10 1200 0` and
  `v pci 2 30 25 1200 5` give lines of `runs_pci.log` exactly (which confirms the seeds
  S = 10 M + MODE).

## Left behind

- The partial copies `lean/Core.lean`, `LoewnerPart.lean`, `DefectPart.lean`, `SourcePart.lean`,
  `PairingPart.lean`, `CapPart.lean`: every line of each is a line of `lean/Full.lean`, and every
  declaration of them is in `Core.lean` here. The verifier's copy `lean/Full.lean` is
  byte-identical to the prover's.
- `lean/Full.check.log`, `lean/Full.recheck.log`, `lean/Wall32.check.log`: compiler output (the
  axioms they print are listed above; the warnings of `Wall32.check.log` are gone).
- The parts `LPLib.lean`, `SciLib.lean`, `Jets.lean`, the `XMain.lean` files, the concatenations
  `MI.lean`, `GK2.lean`, `PCI.lean`, `Cert1.lean`, `Mu0.lean`, `Peano.lean` and `build.sh`:
  inlined into the programs.
- The binaries and `.c` files of both directories, `rerun/` included.
- Logs not copied (each is reproduced by the commands of its claim, and its counts are in the
  reports): the prover's `gk2_runs.log` and `mi_runs.log`, the verifier's `runs_core.log`,
  `runs_src.log`, `runs_pci.log`, `runs_bed.log`, `runs_peano.log`. The seeds of the 28 runs of
  `gk2_runs.log` and of the 36 runs of `runs_pci.log` are written out above.
