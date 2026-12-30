import Max.Hypotheses.PolyMax.Annulus.Survival.Selection.Score

/-! # A group at the cutoff cannot maximize the reward -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Selection

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {m : ℕ} {ε : ℝ} {t : Fin m → ℝ} {s : Finset (Fin m)}

theorem Sparse.total (h : Sparse ε t) (le : ∀ i ∈ s, t i ≤ 8) :
    ∑ i ∈ s, t i ≤ mass ε s := by
  have rare : ((s.filter (fun i => 1 ≤ t i)).card : ℝ) ≤ ε/8 * m := by
    have sub := filter_subset_filter (fun i => 1 ≤ t i) (Finset.subset_univ s)
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans h
  calc
    _ ≤ ∑ i ∈ s, (1 + if 1 ≤ t i then 8 else 0 : ℝ) := by
      apply sum_le_sum
      intro i hi
      split
      · linarith [le i hi]
      linarith
    _ = (s.card : ℝ) + ((s.filter (fun i => 1 ≤ t i)).card : ℝ) * 8 := by
      rw [sum_add_distrib,← sum_filter]
      simp
    _ ≤ _ := by unfold mass; linarith

private theorem drop {x d a : ℝ} (hd : 0 < d) (ha : 0 < a) (bound : 8+x ≤ d+1) :
    Real.log ((d+1)/a) - (8+x)/(d+1) < Real.log (d/a) - x/d := by
  have log : Real.log ((d+1)/a) - Real.log (d/a) ≤ 1/d := by
    rw [Real.log_div (by positivity) ha.ne',Real.log_div hd.ne' ha.ne',sub_sub_sub_cancel_right,
      ← Real.log_div (by positivity) hd.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
  have avg : 1/d < (8+x)/(d+1) - x/d := by
    field_simp
    linarith
  linarith

/-- The mean deficit is at most one. Removing a deficit of eight
recovers more than the loss in the logarithmic reward. -/
theorem Sparse.drop (h : Sparse ε t) (hm : 0 < m) (he : 0 < ε)
    (le : ∀ i ∈ s, t i ≤ 8) {i : Fin m} (hi : i ∈ s) (cut : t i = 8) :
    gain ε t s < gain ε t (s.erase i) := by
  have mass_eq : mass ε s = mass ε (s.erase i) + 1 := by
    have card : ((s.erase i).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hi
    unfold mass
    linarith
  have sum_eq : ∑ j ∈ s, t j = 8 + ∑ j ∈ s.erase i, t j := by
    rw [← add_sum_erase s t hi,cut]
  have bound := h.total le
  unfold gain
  rw [mass_eq,sum_eq] at bound ⊢
  exact Selection.drop (mass_pos hm he _) (by positivity) bound

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Selection
