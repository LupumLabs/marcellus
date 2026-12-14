import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.RingMasks

/-! The scalar replay uses only the old coefficients selected by an admitted
mask and their pairings with one fixed physical row. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks

/-- Subtract one signed contribution for each supplied coefficient and pairing. -/
def replayReadout (start : ℚ) (removed : List (ℚ × ℚ)) : ℚ :=
  removed.foldl (fun value entry => value - entry.1 * entry.2) start

theorem replayReadout_eq (start : ℚ) (removed : List (ℚ × ℚ)) :
    replayReadout start removed = start - (removed.map fun entry => entry.1 * entry.2).sum := by
  induction removed generalizing start with
  | nil => simp [replayReadout]
  | cons entry rest ih =>
    change replayReadout (start - entry.1 * entry.2) rest = _
    rw [ih, List.map_cons, List.sum_cons]
    ring

section Physical

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
private theorem readout_synthesis (row : E →L[ℝ] ℝ) (modes : ι → E) (c : ι → ℝ) :
    row (synthesis modes c) = ∑ i, c i * row (modes i) := by
  simp only [synthesis, map_sum, map_smul, smul_eq_mul]

/-- Exact signed change after a fixed-hierarchy deletion. -/
theorem readout_erase (row : E →L[ℝ] ℝ) (modes : ι → E) (anchor : E)
    (mask : Finset ι) (c : ι → ℝ) :
    row (anchor + synthesis modes (erase mask c)) =
      row (anchor + synthesis modes c) - ∑ i ∈ mask, c i * row (modes i) := by
  have removed : (∑ i, (c i * row (modes i) - erase mask c i * row (modes i))) =
      ∑ i ∈ mask, c i * row (modes i) := by
    calc
      _ = ∑ i, if i ∈ mask then c i * row (modes i) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ mask <;> simp [erase, h]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [Finset.sum_sub_distrib] at removed
  simp only [map_add, readout_synthesis]
  linarith only [removed]

/-- At the endpoint each erased coordinate is charged once at its initial value. -/
theorem readout_after_history (row : E →L[ℝ] ℝ) (modes : ι → E) (anchor : E)
    (mask : ℕ → Finset ι) (c : ℕ → ι → ℝ) (n : ℕ)
    (step : ∀ k < n, c (k + 1) = erase (mask k) (c k)) :
    row (anchor + synthesis modes (c n)) =
      row (anchor + synthesis modes (c 0)) - ∑ i ∈ erasedBefore mask n, c 0 i * row (modes i) := by
  rw [coeff_at mask c n step, readout_erase]

/-- A distinct list of admitted slots replays the same physical observation
when its operands and starting value are bound to the supplied row. -/
theorem replayReadout_sound (row : E →L[ℝ] ℝ) (modes : ι → E) (anchor : E)
    (keys : List ι) (distinct : keys.Nodup) (physical : ι → ℝ)
    (coefficient pairing : ι → ℚ) (start : ℚ)
    (initial : (start : ℝ) = row (anchor + synthesis modes physical))
    (coefficient_eq : ∀ i ∈ keys, (coefficient i : ℝ) = physical i)
    (pairing_eq : ∀ i ∈ keys, (pairing i : ℝ) = row (modes i)) :
    (replayReadout start (keys.map fun i => (coefficient i, pairing i)) : ℝ) =
      row (anchor + synthesis modes (erase keys.toFinset physical)) := by
  rw [replayReadout_eq, List.map_map, ← List.sum_toFinset _ distinct, readout_erase]
  push_cast
  rw [initial]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply, Rat.cast_mul]
  have key := List.mem_toFinset.mp hi
  rw [coefficient_eq i key, pairing_eq i key]

end Physical

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks
