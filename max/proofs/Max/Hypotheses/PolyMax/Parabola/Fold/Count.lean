import Max.Hypotheses.PolyMax.Parabola.Fold.Isolation

/-! # A quadratic count on the symmetry plane, away from the source plane -/

namespace Max.Hypotheses.PolyMax.Parabola

open Filter Topology Set Projective.Quadratic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {t c : Fin n → ℝ}

def folded (t c : Fin n → ℝ) : Set Space :=
  {x ∈ isolatedLocus (site ∘ t) c | x 0 = 0 ∧ x 2 ≠ 0}

namespace Fold

private theorem count {S : Set (ℝ × ℝ)} (cover : ∀ x ∈ folded t c, coeff x ∈ S) :
    (folded t c).encard ≤ 2 * S.encard := by
  let f := fun x : Space => (decide (0 < x 2),coeff x)
  have incl : MapsTo f (folded t c) ((Set.univ : Set Bool) ×ˢ S) :=
    fun x h => ⟨mem_univ _,cover x h⟩
  have inj : InjOn f (folded t c) := by
    intro x hx y hy h
    have signs : 0 < x 2 ↔ 0 < y 2 := by simpa [f] using congrArg Prod.fst h
    have eq : coeff x = coeff y := congrArg Prod.snd h
    have first := congrArg Prod.fst eq
    have last := congrArg Prod.snd eq
    simp only [coeff] at first last
    have e : x 1 = y 1 := by linarith
    rw [e] at last
    have z : x 2 = y 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel last) with hz|hz
      · exact hz
      rcases lt_or_gt_of_ne hy.2.2 with lt|lt
      · linarith [signs.mp (by linarith)]
      · linarith [signs.mpr lt]
    ext i
    fin_cases i
    · exact hx.2.1.trans hy.2.1.symm
    · exact e
    · exact z
  have le := Set.encard_le_encard_of_injOn incl inj
  rw [Set.encard_prod,Set.encard_univ] at le
  simpa using le

theorem cancelled (h : ∀ u ∈ nodes t, group t c u = 0) :
    (folded t c).encard ≤ ((nodes t).card * ((nodes t).card-1) : ℕ) := by
  by_cases empty : folded t c = ∅
  · simp [empty]
  have active : ∃ u ∈ nodes t, odd t c u ≠ 0 := by
    by_contra! all
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
    have eq := odd_level hx.2.1 hx.2.2 hx.1 h
    have zero (p) : scalar (nodes t) (odd t c) (3/2) p = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [all u hu,zero_div]
    have near := eq.filter_mono (nhdsWithin_le_nhds (s := {coeff x}ᶜ))
    obtain ⟨p,hp,ne⟩ := (near.and self_mem_nhdsWithin).exists
    exact ne (hp ((zero _).trans (zero _).symm))
  refine le_trans (count ?_) (bound active (α := 1+3/2) (by norm_num))
  intro x hx
  exact isolated_scalar (by norm_num) (positive_nodes hx.2.1 hx.2.2 t)
    (odd_level hx.2.1 hx.2.2 hx.1 h)

end Fold

open Fold

/-- Folding uses only the distinct squared parameters. Complete cancellation
of the grouped strengths passes to the stationary scalar equation. -/
theorem folded_bound (t c : Fin n → ℝ) :
    (folded t c).encard ≤ ((nodes t).card * ((nodes t).card-1) : ℕ) := by
  by_cases active : ∃ u ∈ nodes t, group t c u ≠ 0
  · refine le_trans (Fold.count ?_) (bound active (α := 3/2) (by norm_num))
    intro x hx
    obtain ⟨zero,_,two⟩ := (Fold.field hx.2.1 hx.2.2).mp hx.1.1
    exact ⟨positive_nodes hx.2.1 hx.2.2 t,zero,two⟩
  push Not at active
  exact cancelled active

end
end Max.Hypotheses.PolyMax.Parabola
