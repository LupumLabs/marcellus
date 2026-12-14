import Navier.PairedSecant.PairedHistory
import Navier.PairedSecant.PhaseDiscrepancy

/-! The finite discrepancy check pays the signed source at the actual query. -/

namespace Navier.MeanDensityTransport.PhaseBudget

open Navier.PairedSecant PairedHistory Transport Window
open Set
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The retained face phases must reproduce the source that was actually injected. -/
structure BreakpointBound (row residual : ι → ℝ) where
  retained : Finset ι
  phase : ι → ℝ
  radius : ℝ
  valid : ∀ i ∈ retained, phase i ∈ Ico (0 : ℝ) 1
  source : ∀ i ∈ retained, residual i = PhaseDiscrepancy.residual (phase i)
  breakpoints : ∀ t ∈ PhaseDiscrepancy.breakpoints retained phase,
    |PhaseDiscrepancy.discrepancyRight retained row phase t| ≤ radius ∧
      |PhaseDiscrepancy.discrepancyLeft retained row phase t| ≤ radius
  omittedCap : ι → ℝ
  omitted : ∀ i ∉ retained, |residual i| ≤ omittedCap i

variable [Fintype ι]

def BreakpointBound.charge {row residual : ι → ℝ} (c : BreakpointBound row residual) : ℝ :=
  4 * c.radius + ∑ i ∈ Finset.univ \ c.retained, |row i| * c.omittedCap i

theorem BreakpointBound.abs_pairing_le {row residual : ι → ℝ} (c : BreakpointBound row residual) :
    |row ⬝ᵥ residual| ≤ c.charge := by
  have bound := PhaseDiscrepancy.abs_pairing_le c.valid
    (PhaseDiscrepancy.abs_discrepancyRight_le_of_breakpoints c.valid c.breakpoints)
  have retained_eq : (∑ i ∈ c.retained, row i * residual i) =
      PhaseDiscrepancy.pairing c.retained row c.phase :=
    Finset.sum_congr rfl fun i hi => by rw [c.source i hi]
  have omitted_le : |∑ i ∈ Finset.univ \ c.retained, row i * residual i| ≤
      ∑ i ∈ Finset.univ \ c.retained, |row i| * c.omittedCap i := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (c.omitted i (Finset.mem_sdiff.mp hi).2) (abs_nonneg _)
  unfold dotProduct
  rw [← Finset.sum_sdiff (Finset.subset_univ c.retained), retained_eq]
  exact (abs_add_le ..).trans ((add_le_add omitted_le bound).trans_eq (add_comm _ _))

/-- Each finite bound applies immediately after its evolution and includes the
entire remaining suffix in its row. Omitted faces keep their own charges. -/
theorem abs_query_le {cells : ℕ} {h lam quantum : ℝ} (h_pos : 0 < h) (quantum_nonneg : 0 ≤ quantum)
    (history : List (Step cells)) (initial : Pair cells) (common : initial.rounded = initial.exact)
    (terminal : Node cells → ℝ)
    (budget : Matrix (Node cells) (Node cells) ℝ → ℝ → (Node cells → ℝ) →
      List (Stage (Node cells)) → ℝ)
    (covered : ∀ earlier P s residual later,
      stages lam quantum history initial = earlier ++ .evolution P s residual :: later →
      ∃ c : BreakpointBound (adjoint later terminal) residual, 0 ≤ s ∧ c.charge ≤ budget P s residual later) :
    let reached := run lam quantum history initial
    |terminal ⬝ᵥ normalized h reached.rounded reached.exact| ≤
      quantum / h * sumSources (stages lam quantum history initial) budget := by
  dsimp only
  rw [normalized_run_of_common lam quantum h_pos.ne' history initial common, replay_zero_pairing,
    abs_mul, abs_neg, abs_of_nonneg (div_nonneg quantum_nonneg h_pos.le)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg quantum_nonneg h_pos.le)
  apply abs_sourceSum_le
  intro earlier P s residual later split
  obtain ⟨c, hs, hcost⟩ := covered earlier P s residual later split
  exact ⟨hs, c.abs_pairing_le.trans hcost⟩

/-- A dropped exact midpoint can carry the entire signed contribution. -/
theorem omitted_midpoint_charge :
    let row : Bool → ℝ := fun i => if i then -1 else 0
    let source : Bool → ℝ := fun i => if i then PhaseDiscrepancy.residual (3 / 4) else 0
    ∃ c : BreakpointBound row source, c.retained = {false} ∧ c.radius = 0 ∧
      c.charge = 1 / 2 ∧ |row ⬝ᵥ source| = 1 / 2 := by
  dsimp only
  let row : Bool → ℝ := fun i => if i then -1 else 0
  let r : Bool → ℝ := fun i => if i then PhaseDiscrepancy.residual (3 / 4) else 0
  let c : BreakpointBound row r :=
    { retained := {false}
      phase := fun _ => 0
      radius := 0
      valid := by intro i hi; norm_num [mem_Ico]
      source := by
        intro i hi
        have eq := Finset.mem_singleton.mp hi
        subst i
        norm_num [r, PhaseDiscrepancy.residual]
      breakpoints := by
        intro t ht
        norm_num [row, PhaseDiscrepancy.discrepancyRight, PhaseDiscrepancy.discrepancyLeft]
      omittedCap := fun _ => 1 / 2
      omitted := by intro i hi; cases i <;> norm_num [r, PhaseDiscrepancy.residual] }
  refine ⟨c, rfl, rfl, ?_, ?_⟩
  · have diff : (Finset.univ : Finset Bool) \ {false} = {true} := by decide
    norm_num [BreakpointBound.charge, c, diff, row]
  · norm_num [dotProduct, Fintype.sum_bool, row, r, PhaseDiscrepancy.residual]

end

end Navier.MeanDensityTransport.PhaseBudget
