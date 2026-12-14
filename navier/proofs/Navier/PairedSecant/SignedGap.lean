import Navier.PairedSecant.PairedHistory
import Navier.PairedSecant.PhaseDiscrepancy

/-! Compose the interior phase budget and excluded weight for each source window. -/

namespace Navier.PairedSecant.SignedGap

open PhaseDiscrepancy Transport
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure PhaseBound (ι : Type*) where
  interior : Finset ι
  phase : ι → ℝ
  discrepancy : ℝ
  excludedMass : ℝ

def PhaseBound.allowance (bound : PhaseBound ι) : ℝ :=
  4 * bound.discrepancy + bound.excludedMass / 2

/-- The checks bind the phases to the source and the mass bounds to its actual adjoint. -/
structure PhaseBound.Valid (bound : PhaseBound ι) (row source : ι → ℝ) : Prop where
  phase_range : ∀ i, bound.phase i ∈ Set.Ico (0 : ℝ) 1
  phase_source : ∀ i, source i = residual (bound.phase i)
  discrepancy_le : ∀ t ∈ breakpoints bound.interior bound.phase,
    |discrepancyRight bound.interior row bound.phase t| ≤ bound.discrepancy ∧
      |discrepancyLeft bound.interior row bound.phase t| ≤ bound.discrepancy
  excluded_mass_le : (∑ i ∈ bound.interiorᶜ, |row i|) ≤ bound.excludedMass

theorem PhaseBound.Valid.abs_dotProduct_le {bound : PhaseBound ι} {row source : ι → ℝ}
    (valid : bound.Valid row source) : |row ⬝ᵥ source| ≤ bound.allowance := by
  have phase_range (i : ι) (_ : i ∈ bound.interior) := valid.phase_range i
  have regular := abs_pairing_le phase_range
    (abs_discrepancyRight_le_of_breakpoints phase_range valid.discrepancy_le)
  have excluded : |∑ i ∈ bound.interiorᶜ, row i * residual (bound.phase i)| ≤
      bound.excludedMass / 2 := by
    calc
      _ ≤ ∑ i ∈ bound.interiorᶜ, |row i * residual (bound.phase i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ bound.interiorᶜ, |row i| * (1 / 2) := by
        simp only [abs_mul]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (abs_residual_le (valid.phase_range i)) (abs_nonneg _)
      _ ≤ bound.excludedMass / 2 := by
        rw [← Finset.sum_mul, ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right valid.excluded_mass_le (by norm_num)
  have split : row ⬝ᵥ source = pairing bound.interior row bound.phase +
      ∑ i ∈ bound.interiorᶜ, row i * residual (bound.phase i) := by
    simp only [dotProduct, valid.phase_source, pairing, Finset.sum_add_sum_compl]
  rw [split, PhaseBound.allowance]
  exact (abs_add_le ..).trans (add_le_add regular excluded)

/-- Compose the phase bounds after the linear stages and injections have been supplied. -/
theorem abs_replay_query_le (rho : ℝ) (rho_nonneg : 0 ≤ rho) (history : List (Stage ι))
    (terminal : ι → ℝ)
    (bound : Matrix ι ι ℝ → ℝ → (ι → ℝ) → List (Stage ι) → PhaseBound ι)
    (windows : ∀ (earlier : List (Stage ι)) P elapsed source later,
      history = earlier ++ .evolution P elapsed source :: later →
        0 ≤ elapsed ∧ (bound P elapsed source later).Valid (adjoint later terminal) source) :
    |terminal ⬝ᵥ replay rho history 0| ≤
      rho * sumSources history (fun P elapsed source later => (bound P elapsed source later).allowance) := by
  apply abs_replay_zero_pairing_le rho rho_nonneg
  intro earlier P elapsed source later split
  obtain ⟨elapsed_nonneg, valid⟩ := windows earlier P elapsed source later split
  exact ⟨elapsed_nonneg, valid.abs_dotProduct_le⟩

open PairedHistory (Node)

/-- Bound the paired states reached by the elapsed prefix on the registered
meshes. The trace ends before or after the same interpolation used in the adjoint. -/
theorem abs_paired_query_le {cells : ℕ} (nonlinearity quantum : ℝ) {h : ℝ}
    (h_pos : 0 < h) (quantum_nonneg : 0 ≤ quantum) (history : List (PairedHistory.Step cells))
    (initial : PairedHistory.Pair cells) (common : initial.rounded = initial.exact)
    (terminal : Node cells → ℝ)
    (bound : Matrix (Node cells) (Node cells) ℝ → ℝ → (Node cells → ℝ) →
      List (Stage (Node cells)) → PhaseBound (Node cells)) :
    let trace := PairedHistory.stages nonlinearity quantum history initial
    let reached := PairedHistory.run nonlinearity quantum history initial
    (∀ (earlier : List (Stage (Node cells))) P elapsed source later,
      trace = earlier ++ .evolution P elapsed source :: later →
        0 ≤ elapsed ∧ (bound P elapsed source later).Valid (adjoint later terminal) source) →
    |terminal ⬝ᵥ Window.normalized h reached.rounded reached.exact| ≤
      (quantum / h) * sumSources trace (fun P elapsed source later => (bound P elapsed source later).allowance) := by
  dsimp only
  intro windows
  rw [PairedHistory.normalized_run_of_common nonlinearity quantum h_pos.ne' history initial common]
  exact abs_replay_query_le _ (div_nonneg quantum_nonneg h_pos.le) _ terminal bound windows

/-- At the even-lower midpoint, a shift of size `ε` in the circle coordinate
changes the residual by `1 - 2ε`. A phase error bound needs a threshold budget. -/
theorem midpoint_sensitivity {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 2) :
    |residual (1 / 4 + ε) - residual (1 / 4)| = 1 - 2 * ε := by
  rw [residual_midpoints.1, PhaseDiscrepancy.residual, if_pos (by linarith), if_neg (by linarith)]
  rw [show -2 * (1 / 4 + ε) + 1 + 0 - -(1 / 2) = 1 - 2 * ε by ring]
  exact abs_of_nonneg (by linarith)

end

end Navier.PairedSecant.SignedGap

/-- info: 'Navier.PairedSecant.SignedGap.abs_paired_query_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SignedGap.abs_paired_query_le
