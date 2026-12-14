import Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory
import Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows

/-! The rows of the drift radius kernel (`kernel/drift/sharp/radius.rs`) on real words, and the
height bound they read out.

The radius is entered once, `R_0 ≥ e`; per radius cell `n` it is stepped by the roots of the
growth-free recursion checked by their squares, `A_n ^ 2 ≥ R_n ^ 2 + I_n / 2` and
`B_n ^ 2 ≥ D_n K_n / 2` with `A_n, B_n ≥ 0`, and `R_{n+1} ≥ A_n + B_n + Ba_n`; it is read out
once, `H ≥ G R_N` (`DriftRadiusRows`). The words `I_n`, `K_n`, `D_n` are those of the radius
cell: the momentum and kinematic charges `evaluate_cell` returns for packet `n`, which
`FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_words_successful`
(`OriginalWords.ChargesMeaning`) identifies with the charges `I`, `K` of
`OriginalWords.cellData` of the packet and its dual, that is of `h.cell n` for the history of
the words (`HistoryWords.cell_before`), and its duration word, `h.duration n`
(`HistoryWords.duration_before`). Their analytic meaning
is Lean's own, per mode and on every prefix of the cell: `residual_prefix_charge` bounds
`∫ ‖residual‖ ^ 2` by `modeI` and `kinematic_prefix_charge` bounds `∫ ‖kinematic insert‖` by
`√(D modeK)`, with `I = ∑_m modeI` and `K = ∑_m modeK`; `drift_cell_bound` divides the joint root
by `√2`, so `I` enters at `I / 2` and `K` at `D K / 2`.

The time rows of the same kernel (`s 0 = 0`, `cell 0 = 0`, the end row, the next time and cell,
`cell N = C`) are `RadiusTiling`: radius cell `n` lies inside the certificate cell `cell n` and
inherits its rates. The kernel's start row binds the packet's start word to `s n` and its
capacity row bounds the steps per certificate cell; no Lean cell reads either.

The allowance word `Ba_n` is the quadrature of the mode allowances, `√(∑_m a_m ^ 2) / √2 ≤ Ba_n`,
a premise of the radius kernel's assumed step allowance; as a row on exact words it is
`∑_m a_m ^ 2 ≤ 2 Ba_n ^ 2` (`quadrature_of_row`), which the allowance kernel (`allowance.rs`)
checks with the mode allowance rows on exact reader moments (`sharp_checked_height_bound` in
`DriftCheckedHeight`, the moments by `readersBelow_of_moments`). The rows give the
`entry` and `outward` of the history theorems (`DriftRadiusRows.entry_of`,
`DriftRadiusRows.outward`), and the readout bound on every radius cell
(`radius_height_bound`, `sharp_radius_height_bound`, the latter with the allowance rows of
`DriftAllowanceRows` in place of `allowed`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DefiniteCertificate
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftAllowanceRows
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The rows -/

/-- The rows of `radius.rs` on real words over the radius cells `n < N`: the entry `R_0 ≥ e`,
the combined root `A_n ^ 2 ≥ R_n ^ 2 + I_n / 2`, the kinematic root `B_n ^ 2 ≥ D_n K_n / 2`, the
next radius `R_{n+1} ≥ A_n + B_n + Ba_n` and the readout `H ≥ G R_N`. Radius words are
nonnegative. -/
structure DriftRadiusRows (N : ℕ) (e : ℝ) (I K D R A B Ba : ℕ → ℝ) (G H : ℝ) : Prop where
  entry : e ≤ R 0
  combinedWord : ∀ n, n < N → 0 ≤ A n
  combined : ∀ n, n < N → R n ^ 2 + I n / 2 ≤ A n ^ 2
  kinematicWord : ∀ n, n < N → 0 ≤ B n
  kinematic : ∀ n, n < N → D n * K n / 2 ≤ B n ^ 2
  next : ∀ n, n < N → A n + B n + Ba n ≤ R (n + 1)
  readout : G * R N ≤ H

/-- The allowance quadrature by its square: `0 ≤ Ba` and `∑_m a_m ^ 2 ≤ 2 Ba ^ 2` give
`√(∑_m a_m ^ 2) / √2 ≤ Ba`. -/
theorem quadrature_of_row {a : Fin 3 → ℝ} {Ba : ℝ} (word : 0 ≤ Ba)
    (row : ∑ m, a m ^ 2 ≤ 2 * Ba ^ 2) : Real.sqrt (∑ m, a m ^ 2) / Real.sqrt 2 ≤ Ba := by
  have root : Real.sqrt (∑ m, a m ^ 2) ≤ Real.sqrt 2 * Ba := by
    calc Real.sqrt (∑ m, a m ^ 2) ≤ Real.sqrt (2 * Ba ^ 2) := Real.sqrt_le_sqrt row
      _ = Real.sqrt 2 * Ba := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq word]
  rw [div_le_iff₀ (Real.sqrt_pos.2 two_pos)]
  linarith

section Meaning

variable {N : ℕ} {e : ℝ} {I K D R A B Ba : ℕ → ℝ} {G H : ℝ}

/-- **Entry.** The entry row and the premise on the entry word give `entry`. -/
theorem DriftRadiusRows.entry_of (rows : DriftRadiusRows N e I K D R A B Ba G H)
    (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (premise : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0 :=
  premise.trans rows.entry

/-- **Steps.** With the charge and duration words of each radius cell those of the history and
the allowance words above the quadrature of the mode allowances, the step rows give `outward`. -/
theorem DriftRadiusRows.outward (rows : DriftRadiusRows N e I K D R A B Ba G H)
    (h : History.Data) (allowance : ℕ → Fin 3 → ℝ)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (quadrature : ∀ n, n < N → Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ Ba n) :
    ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1) := by
  intro n hn
  obtain ⟨hI, hK, hD⟩ := charges n hn
  rw [hI, hK, hD]
  have root {x r : ℝ} (word : 0 ≤ r) (row : x ≤ r ^ 2) : Real.sqrt x ≤ r :=
    (Real.sqrt_le_sqrt row).trans (Real.sqrt_sq word).le
  have first := root (rows.combinedWord n hn) (rows.combined n hn)
  have second := root (rows.kinematicWord n hn) (rows.kinematic n hn)
  linarith [quadrature n hn, rows.next n hn]

end Meaning

/-! ### The readout -/

/-- **The readout on finer radius cells.** The hypotheses of `refined_height_history_final`
with the radius rows in place of `entry` and `outward`: the radius rows, the charge and
duration words of the history, the entry premise and the allowance quadrature. Then on every
radius cell `n < N` the joint height error root is at most `H`. -/
theorem radius_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G)
    {e H : ℝ} {I K D R A B Ba : ℕ → ℝ} (rows : DriftRadiusRows N e I K D R A B Ba G H)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (premise : errorRoot h hv initial U 0 (initial : ℝ) ≤ e)
    (quadrature : ∀ n, n < N → Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ Ba n) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  intro n hn t ht
  exact (refined_height_history_final h hv initial N M joined cf τ u U solution cell t0 t1 inside
    ordered ε κ g ρ ports dominated allowance allowed R (rows.entry_of h hv initial U premise)
    (rows.outward h allowance charges quadrature) X G exponent range growth n hn t ht).trans
    rows.readout

/-- **The height bound of a sharp drift history from rows and premises.** Every word enters
through a row on exact words; what remains are premises. Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M` and the history rows
(`sharp_refined_height_history`); the radius rows over the radius cells `n < N` at the
history's growth word `G`, with their time rows on the radius times `s` and the certificate
cells `cell n` (`RadiusTiling`); per radius cell and along-wind mode the allowance rows at the layer
words `lw n m`, the reader moments `Mo n m` and the roots `r n m`, a nonnegative crosswind word
and the allowance quadrature by its square (rows the allowance kernel `allowance.rs` checks on
exact reader moments, read by `sharp_checked_height_bound` in `DriftCheckedHeight`).

Alignment of the contact: the lane parameters, the history starting at `initial = 0`, the
charge and duration words of each radius cell those of the history, exact joins, and the pi
words. With the history rows `t0 0 = 0` and `t0 (c + 1) = t1 c`, the time rows put radius
cell `n` inside certificate cell `cell n < M` (`RadiusTiling.history_inside`).

Analytic premises: `StepProfilePremise` on the radius cells.

Layer premise words: per radius cell and along-wind mode the coefficients below the layer words
almost everywhere (`LayerAt`) and the readers of the decoded reference below the moments
(`ReadersBelow`). The moments are polynomial integrals of the decoded reference, which the
allowance kernel computes exactly; `readersBelow_of_moments` (`DriftReaders`) discharges
`ReadersBelow` from them.

Modelling premises: the slices, the actual solution on each radius cell and the entry premise
`errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_radius_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (lw : ℕ → Fin 3 → LayerWords)
    (Mo : ℕ → Fin 3 → ReaderMoments) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 → AllowanceRows (point (h.cell n) (h.cell_valid hv n))
      (frequency m) (D n) (lw n m) (Mo n m) (r n m) (a n m))
    (crosswind : ∀ n, n < N → 0 ≤ a n 1)
    (quadrature : ∀ n, n < N → 0 ≤ Ba n ∧ ∑ m, a n m ^ 2 ≤ 2 * Ba n ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- layer premise words
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t) (lw n m))
    (below : ∀ n, n < N → ∀ m, m ≠ 1 → ReadersBelow (point (h.cell n) (h.cell_valid hv n))
      (frequency m) (semanticStart h initial n) (semanticStart h initial (n + 1)) (lw n m).level
      (form (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (Mo n m))
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have inside := tiling.history_inside h hv initial history.first history.contact origin
    fun n hn => (charges n hn).2.2
  have allowed (n : ℕ) (hn : n < N) (m : Fin 3) :
      driftAllowance (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤
        a n m :=
    allowed_of_rows (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) cf (lw n) (Mo n)
      (r n) (a n)
      (by intro m along; have e := layer n hn m along; rw [succ] at e; exact e)
      (by intro m along; have e := below n hn m along; rw [succ] at e; exact e)
      (by
        intro m along
        have e := allowances n hn m along
        rw [← (charges n hn).2.2] at e
        exact e)
      (crosswind n hn) m
  intro n hn t ht
  exact (sharp_refined_height_history_final h hv initial N M b w cert cf τ u U reserve X G basis
    cells history parameters cell inside pi premise slices solution joined a allowed R
    (radius.entry_of h hv initial U start)
    (radius.outward h a charges fun n hn =>
      quadrature_of_row (quadrature n hn).1 (quadrature n hn).2) n hn t ht).trans
    radius.readout

end

end Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.quadrature_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.quadrature_of_row

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.entry_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.entry_of

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.outward

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.radius_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.radius_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.sharp_radius_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.sharp_radius_height_bound
