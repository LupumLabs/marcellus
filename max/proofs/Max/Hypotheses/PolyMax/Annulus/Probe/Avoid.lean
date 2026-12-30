import Max.Hypotheses.PolyMax.Annulus.Probe.Interpolation

/-! # Finding an integer that simultaneously separates low degree tests -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset

set_option autoImplicit false
noncomputable section

variable {H X : ℝ}

private theorem bad_card (big : 8 ≤ H) (s : Finset ℕ) (cap : ∀ j ∈ s, (j:ℝ) ≤ H)
    (f : Fin 10 → ℂ) (large : ∃ j, H^112 * X < ‖f j‖) :
    (s.filter (fun i : ℕ => ‖∑ j, f j * (i:ℂ)^j.val‖ ≤ X)).card ≤ 9 := by
  let b := s.filter (fun i : ℕ => ‖∑ j, f j * (i:ℂ)^j.val‖ ≤ X)
  change b.card ≤ 9
  by_contra! many
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 10) (β := b)
    (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  obtain ⟨j,hj⟩ := large
  have mem (i) := mem_filter.mp (show (e i).val ∈ b from (e i).property)
  exact hj.not_ge (coefficient big (u := fun i => (e i).val)
    (Subtype.val_injective.comp e.injective) (fun i => cap _ (mem i).1) f (fun i => (mem i).2) j)

/-- Each failed test removes at most nine candidate integers. -/
theorem avoid {ι : Type*} [Fintype ι] {A : ℝ} (big : 8 ≤ H)
    (start : 0 ≤ A) (room : A + 1 + 9 * Fintype.card ι ≤ H)
    (f : ι → Fin 10 → ℂ) (large : ∀ i, ∃ j, H^112 * X < ‖f i j‖) :
    ∃ t : ℕ, A ≤ (t:ℝ) ∧ (t:ℝ) ≤ H ∧ ∀ i, X < ‖∑ j, f i j * (t:ℂ)^j.val‖ := by
  classical
  let s := Icc ⌈A⌉₊ (⌈A⌉₊ + 9 * Fintype.card ι)
  have cap (i) (hi : i ∈ s) : (i:ℝ) ≤ H := by
    have eq : (i:ℝ) ≤ (⌈A⌉₊:ℝ) + 9 * Fintype.card ι := by
      exact_mod_cast (mem_Icc.mp hi).2
    linarith [Nat.ceil_lt_add_one start]
  let bad := fun i => s.filter (fun t : ℕ => ‖∑ j, f i j * (t:ℂ)^j.val‖ ≤ X)
  have bd := card_biUnion_le_card_mul univ bad 9 (fun i _ => bad_card big s cap (f i) (large i))
  have more : (univ.biUnion bad).card < s.card := by
    rw [card_univ] at bd
    unfold s
    rw [Nat.card_Icc]
    omega
  obtain ⟨t,ht,out⟩ := not_subset.mp (show ¬ s ⊆ univ.biUnion bad from
    fun h => more.not_ge (card_le_card h))
  refine ⟨t,(Nat.le_ceil A).trans (Nat.cast_le.mpr (mem_Icc.mp ht).1),cap t ht,fun i => ?_⟩
  exact lt_of_not_ge (fun h => out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ht,h⟩⟩))

end
end Max.Hypotheses.PolyMax.Annulus.Probe
