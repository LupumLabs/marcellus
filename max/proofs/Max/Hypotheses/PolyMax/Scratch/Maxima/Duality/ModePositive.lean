import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeMatrix

/-! # Positive column rescaling

The replacement rule is invariant under independent positive scaling
of all ten columns. The proof includes singular matrices and vanishing
Cramer numerators, and it does not divide by a replacement determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositive

open Jet ModeMatrix Matrix

set_option autoImplicit false
noncomputable section

variable {u v : I → Two} {T : Two} {w : I → ℝ}

theorem independent (h : Bad v T) : LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have e : table v *ᵥ c = 0 := by rw [product,hc,map_zero]
  by_contra! no
  obtain ⟨i,hi⟩ := no
  exact h.1 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,fun eq => hi (congrFun eq i),e⟩)

theorem unscale (pos : ∀ i, 0 < w i) (eq : ∀ i, v i = w i • u i) (h : Bad v T) :
    Bad u T := by
  have li := independent h
  have mono : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have e : ∑ j, (c j / w j) • v j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hc
      intro j _
      rw [eq,smul_smul,div_mul_cancel₀ _ (pos j).ne']
    have z := Fintype.linearIndependent_iff.mp li (fun j => c j / w j) e i
    exact (div_eq_zero_iff.mp z).resolve_right (pos i).ne'
  obtain ⟨c,hc,sum⟩ := solution h
  refine bad_of_solution (c := fun i => c i * w i) mono ?_
    (fun j => mul_nonneg (hc j) (pos _).le)
  exact Eq.trans (Finset.sum_congr rfl fun i _ => by rw [eq,smul_smul]) sum

theorem rescale (pos : ∀ i, 0 < w i) (eq : ∀ i, v i = w i • u i) :
    Bad v T ↔ Bad u T := by
  refine ⟨unscale pos eq,unscale (w := fun i => (w i)⁻¹) (fun i => inv_pos.mpr (pos i)) ?_⟩
  intro i
  rw [eq,inv_smul_smul₀ (pos i).ne']

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositive
