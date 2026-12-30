import Max.Hypotheses.PolyMax.Projective.Generic.Eliminate

/-! # Recovering the pivot weights from all remaining entries -/

namespace Max.Hypotheses.PolyMax.Projective.Generic

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d w : Fin n → ℝ} {v : ℂ} {S : Finset ℂ} {B : Finset (Fin n)}

theorem denominator_ne (hs : ∀ u ∈ S, Root d w u) (hv : Root d w v) (j : Fin n) :
    denominator S v (d j) ≠ 0 :=
  mul_ne_zero (hv.1 j) (prod_ne_zero_iff.mpr fun u hu => (hs u hu).1 j)

theorem numerator_ne (hd : Function.Injective d) (B : Finset (Fin n)) (j : Fin n) :
    numerator d (B.erase j) j ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
  exact fun h => (mem_erase.mp hi).1 (hd (Complex.ofReal_injective h)).symm

/-- The coordinates in B are determined by the complement and the values
of the common denominator. Real part gives a real map on all inputs. -/
def recover (d : Fin n → ℝ) (B : Finset (Fin n)) (D : Fin n → ℂ)
    (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ B then
    ((-∑ j ∈ Bᶜ, (t j : ℂ) * numerator d (B.erase i) j / D j) * D i /
      numerator d (B.erase i) i).re
  else t i

theorem recover_eq (hd : Function.Injective d) (hs : ∀ u ∈ S, Root d w u) (hv : Root d w v)
    (repeated : v ∈ S → cross d w v v = 0) (size : B.card = S.card + 1)
    {t : Fin n → ℝ} (ht : ∀ j ∉ B, t j = w j) :
    recover d B (fun j => denominator S v (d j)) t = w := by
  funext i
  rw [recover]
  split
  · rename_i hi
    have eq := eliminate hs hv repeated (B.erase i) (by rw [card_erase_of_mem hi,size]; omega)
    rw [← sum_add_sum_compl B, sum_eq_single_of_mem i hi] at eq
    · rw [sum_congr (s₂ := Bᶜ) rfl (fun j hj => by
          rw [ht j (mem_compl.mp hj)] : ∀ j ∈ Bᶜ,
            (t j : ℂ) * numerator d (B.erase i) j / denominator S v (d j) =
            (w j : ℂ) * numerator d (B.erase i) j / denominator S v (d j)),
        ← eq_neg_of_add_eq_zero_left eq,div_mul_cancel₀ _ (denominator_ne hs hv i),
        mul_div_cancel_right₀ _ (numerator_ne hd B i),Complex.ofReal_re]
    · intro j hj hji
      have hz : numerator d (B.erase i) j = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hji,hj⟩) (sub_self _)
      rw [hz,mul_zero,zero_div]
  exact ht i ‹_›

theorem card_lt (hd : Function.Injective d) (hs : ∀ u ∈ S, Root d w u) (hv : Root d w v)
    (repeated : v ∈ S → cross d w v v = 0) (nw : ∃ i, w i ≠ 0) :
    S.card < n := by
  obtain ⟨i,hi⟩ := nw
  by_contra! h
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq (s := S) (show n - 1 ≤ S.card by omega)
  have eq := recover_eq (B := univ) (S := T) (t := w) hd
    (fun z hz => hs z (hT hz)) hv (fun hz => repeated (hT hz))
    (by rw [card_univ, Fintype.card_fin,sz]; have := i.isLt; omega) (fun _ _ => rfl)
  exact hi (by simpa [recover] using (congrFun eq i).symm)

end
end Max.Hypotheses.PolyMax.Projective.Generic
