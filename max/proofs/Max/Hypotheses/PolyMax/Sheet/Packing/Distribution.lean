import Max.Hypotheses.PolyMax.Sheet.Packing.Volume

/-! # Fourth moments from packing above each threshold -/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def capacity : ℝ := 8 * 16 ^ 3

theorem capacity_pos : 0 < capacity := by norm_num [capacity]

theorem packed (A : Finset (Fin n)) (y : Fin n → Space) {s : ℝ} (hs : 0 < s)
    (unit : s ≤ 1) (bd : ∀ i ∈ A, ‖y i‖ ≤ 1)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s / 8 ≤ dist (y i) (y j)) :
    (A.card : ℝ) * s ^ 3 ≤ capacity := by
  have vol := volume_bound A y (fun _ => s / 16) bd (fun _ _ => by positivity)
    (fun _ _ => by linarith) (fun i hi j hj ne => by linarith only [sep i hi j hj ne])
  rw [sum_const, nsmul_eq_mul] at vol
  unfold capacity
  linarith only [vol]

private theorem fourth_aux (z : Fin n → ℝ) {B : ℝ} (pos : 0 < B)
    (A : Finset (Fin n)) (unit : ∀ i ∈ A, 0 < z i ∧ z i ≤ 1)
    (pack : ∀ S ⊆ A, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ i ∈ S, s ≤ z i) →
      (S.card : ℝ) * s ^ 3 ≤ B)
    {a : ℝ} (ha : 0 ≤ a) (bd : ∀ i ∈ A, z i ≤ a) :
    ∑ i ∈ A, z i ^ 4 ≤ 16 * B * a := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | nonempty
    · rw [sum_empty]
      positivity
    obtain ⟨j, hj, high⟩ := exists_max_image _ z nonempty
    obtain ⟨pj, uj⟩ := unit j hj
    let T := A.filter fun i => z j / 2 ≤ z i
    let R := A.filter fun i => ¬ z j / 2 ≤ z i
    have sub : R ⊆ A := filter_subset _ _
    have lt : R ⊂ A := filter_ssubset.mpr ⟨j, hj, not_not.mpr (by linarith)⟩
    have low := ih R lt (fun i hi => unit i (sub hi))
      (fun S hS => pack S (hS.trans sub)) (half_pos pj).le
      (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
    have size := pack T (filter_subset _ _) (z j / 2)
      (half_pos pj) (by linarith) (fun _ hi => (mem_filter.mp hi).2)
    have top : ∑ i ∈ T, z i ^ 4 ≤ 8 * B * z j := by
      have upper := sum_le_card_nsmul T (fun i => z i ^ 4) (z j ^ 4)
        (fun i hi => pow_le_pow_left₀ (unit i (mem_filter.mp hi).1).1.le
          (high i (mem_filter.mp hi).1) _)
      rw [nsmul_eq_mul] at upper
      linarith only [upper, mul_le_mul_of_nonneg_right size pj.le]
    rw [← sum_filter_add_sum_filter_not A (fun i => z j / 2 ≤ z i)]
    change (∑ i ∈ T, z i ^ 4) + ∑ i ∈ R, z i ^ 4 ≤ _
    linarith only [top, low, mul_le_mul_of_nonneg_left (bd j hj) pos.le]

/-- Cut the finite set at half its current maximum. An inverse cube
bound on the tail suffices for a uniform fourth moment. -/
theorem fourth (z : Fin n → ℝ) {B : ℝ} (pos : 0 < B)
    (A : Finset (Fin n)) (unit : ∀ i ∈ A, 0 < z i ∧ z i ≤ 1)
    (pack : ∀ S ⊆ A, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ i ∈ S, s ≤ z i) →
      (S.card : ℝ) * s ^ 3 ≤ B) :
    ∑ i ∈ A, z i ^ 4 ≤ 16 * B := by
  simpa using fourth_aux z pos A unit pack zero_le_one (fun i hi => (unit i hi).2)

end
end Max.Hypotheses.PolyMax.Sheet.Packing
