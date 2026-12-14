import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.Basic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! # Displacement under deletion of fixed physical modes

The mesh-specific premise of a ring edit is that it clears its supplied coordinates
in one fixed family. The same coordinate can occur in several masks. Only its first
deletion contributes to the coefficient account. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks

noncomputable section

variable {ι E : Type*} [DecidableEq ι]

/-- Clear the coordinates in a mask. An empty mask represents an identity field edit. -/
def erase (s : Finset ι) (c : ι → ℝ) (i : ι) : ℝ := if i ∈ s then 0 else c i

theorem erase_erase (s t : Finset ι) (c : ι → ℝ) :
    erase t (erase s c) = erase (s ∪ t) c := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [erase, hs, ht]

/-- Coordinate erasures commute on fields wherever each edit order is admitted. -/
theorem erase_commute (s t : Finset ι) (c : ι → ℝ) : erase t (erase s c) = erase s (erase t c) := by
  rw [erase_erase, erase_erase, Finset.union_comm]

/-- The union records every coordinate ever selected, regardless of repeated appearances. -/
def erasedBefore (mask : ℕ → Finset ι) (n : ℕ) : Finset ι :=
  (Finset.range n).biUnion mask

theorem coeff_at (mask : ℕ → Finset ι) (c : ℕ → ι → ℝ) (n : ℕ)
    (step : ∀ k < n, c (k + 1) = erase (mask k) (c k)) :
    c n = erase (erasedBefore mask n) (c 0) := by
  induction n with
  | zero => funext i; simp [erasedBefore, erase]
  | succ n ih =>
    rw [step n (by omega), ih (fun k hk => step k (by omega)), erase_erase]
    simp [erasedBefore, Finset.range_add_one, Finset.union_comm]

/-- A coordinate erased at `i` is already zero at every later cut of the same history. -/
theorem zero_after_erase (mask : ℕ → Finset ι) (c : ℕ → ι → ℝ) {i j : ℕ}
    (step : ∀ k < j, c (k + 1) = erase (mask k) (c k)) (hij : i < j)
    {v : ι} (erased : v ∈ mask i) : c j v = 0 := by
  rw [coeff_at mask c j step]
  exact if_pos (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hij, erased⟩)

variable [Fintype ι]

/-- Squared coefficient norm in the fixed coordinates. -/
def coeffSq (c : ι → ℝ) : ℝ := ∑ i, c i ^ 2

private theorem erase_energy (s : Finset ι) (c : ι → ℝ) :
    coeffSq (c - erase s c) = coeffSq c - coeffSq (erase s c) := by
  unfold coeffSq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [erase, h]

/-- Summed squared deleted coefficients equal those removed between the endpoints,
with no dependence on the number or ordering of masks. -/
theorem coefficient_account (mask : ℕ → Finset ι) (c : ℕ → ι → ℝ) (n : ℕ)
    (step : ∀ k < n, c (k + 1) = erase (mask k) (c k)) :
    (∑ k ∈ Finset.range n, coeffSq (c k - c (k + 1))) = coeffSq (c 0 - c n) := by
  calc
    _ = ∑ k ∈ Finset.range n, (coeffSq (c k) - coeffSq (c (k + 1))) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [step k (Finset.mem_range.mp hk), erase_energy]
    _ = coeffSq (c 0) - coeffSq (c n) := Finset.sum_range_sub' (fun k => coeffSq (c k)) n
    _ = _ := by rw [coeff_at mask c n step, erase_energy]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
private theorem synth_sub (modes : ι → E) (a b : ι → ℝ) :
    synthesis modes (a - b) = synthesis modes a - synthesis modes b := by
  simp only [synthesis, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- A physical upper synthesis bound and a lower bound for each actual edit give a
squared-loss bound for the whole history. The fixed field may include an affine anchor. -/
theorem endpoint_sq_le (modes : ι → E) (anchor : E) (mask : ℕ → Finset ι)
    (c : ℕ → ι → ℝ) (x : ℕ → E) (n : ℕ) {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam)
    (step : ∀ k < n, c (k + 1) = erase (mask k) (c k))
    (rep : ∀ k ≤ n, x k = anchor + synthesis modes (c k))
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ B * coeffSq a)
    (lower : ∀ k < n, lam * coeffSq (c k - c (k + 1)) ≤ ‖x k - x (k + 1)‖ ^ 2) :
    ‖x 0 - x n‖ ^ 2 ≤ B / lam * squaredLoss x n := by
  have account : lam * coeffSq (c 0 - c n) ≤ squaredLoss x n := by
    rw [← coefficient_account mask c n step, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => lower k (Finset.mem_range.mp hk)
  have change : x 0 - x n = synthesis modes (c 0 - c n) := by
    rw [rep 0 (Nat.zero_le n), rep n le_rfl, synth_sub, add_sub_add_left_eq_sub]
  calc
    _ = ‖synthesis modes (c 0 - c n)‖ ^ 2 := by rw [change]
    _ ≤ B * coeffSq (c 0 - c n) := upper _
    _ ≤ B * (squaredLoss x n / lam) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hlam).2 (by simpa only [mul_comm lam] using account)) hB
    _ = _ := by ring

/-- A negative observation of depth `b` costs at least the squared initial-to-final
observation gap divided by the squared row norm and the displacement factor. -/
theorem reversal_cost (row : E →L[ℝ] ℝ) {u v : E} {b C S : ℝ} (initial : 0 < row u)
    (hb : 0 ≤ b) (reversed : row v ≤ -b) (displacement : ‖u - v‖ ^ 2 ≤ C * S) :
    (row u + b) ^ 2 ≤ ‖row‖ ^ 2 * (C * S) := by
  have hgap : row u + b ≤ ‖row‖ * ‖u - v‖ := by
    calc
      row u + b ≤ row u - row v := by linarith only [reversed]
      _ ≤ |row u - row v| := le_abs_self _
      _ ≤ _ := signed_change_le row u v
  have hs := (sq_le_sq₀ (add_nonneg initial.le hb) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hgap
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left displacement (sq_nonneg _))

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks
