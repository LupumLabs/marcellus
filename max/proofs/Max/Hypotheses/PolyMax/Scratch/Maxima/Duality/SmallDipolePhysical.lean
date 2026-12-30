import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleSaddle
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # Strict dominance at two opposite physical saddles with two positive sites

A single four-charge potential has one dominant critical point on each
side of the negative line. Each has two tangent directions of opposite
Hessian signs. A proof of S1 for m = 2 must distinguish this case from
strict planar maxima. No counterexample to that statement follows here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipolePhysical

open Challenge Electrostatics Offplane Jet Actual SmallDipoleData
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

/-- The Hessian plus its planar trace times the identity is strictly negative,
although the Hessian itself is indefinite in the physical plane. -/
def Saddle (p : Fin 4 → Space) (q : Fin 4 → ℝ) (v X : Space) : Prop :=
  X ∈ equilibria q p ∧ ⟪v,X⟫ = 0 ∧
    (∀ u : Space, ⟪v,u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) X ![u,u] +
        (∑ j, weight p q X j) * ‖u‖ ^ 2 < 0) ∧
    (∃ u : Space, ⟪v,u⟫ = 0 ∧ iteratedFDeriv ℝ 2 (potential q p) X ![u,u] < 0) ∧
      ∃ u : Space, ⟪v,u⟫ = 0 ∧ 0 < iteratedFDeriv ℝ 2 (potential q p) X ![u,u]

variable {v X : Space} {p : Fin 4 → Space} {q : Fin 4 → ℝ} (B : Axes v)

theorem transfer (level : ∀ j, ⟪v,p j⟫ = 0) (on : ⟪v,X⟫ = 0) (off : ∀ j, X ≠ p j)
    (h : SmallDipoleSaddle.Saddle (load (coord B ∘ p) (coord B X) q)) :
    Saddle p q v X := by
  obtain ⟨⟨zero,neg⟩,⟨u,hu⟩,w,hw⟩ := h
  rw [grad_eq B level on,neg_eq_zero] at zero
  have tang : ⟪v,field p q X⟫ = 0 := by
    simp [field,inner_sum,real_inner_smul_right,inner_sub_right,on,level]
  rw [hess_eq B level on off] at hu hw
  refine ⟨mem_iff.mpr ⟨off,?_⟩,on,?_,⟨_,flat B u,hu⟩,_,flat B w,hw⟩
  · rw [← vector_coord B tang,zero,vector]
    simp
  intro z hz nz
  have ne : coord B z ≠ 0 := by
    intro he
    apply nz
    rw [← vector_coord B hz,he,vector]
    simp
  have eq := hess_eq (q := q) B level on off (coord B z)
  rw [quad_hess,trace_load B level on off,coord_dot,vector_coord B hz,
    real_inner_self_eq_norm_sq] at eq
  linarith only [neg _ ne,eq]

private theorem project (u z : V) :
    ⟪vector B n,vector B z - vector B u⟫ = dot n (z - u) := by
  rw [inner_sub_right,← coord_dot,← coord_dot,coord_vector]
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

/-- The unrestricted dominance relaxation already fails with two positive labels. -/
theorem counterexample :
    ∃ (P : Fin 4 → Space) (Q : Fin 4 → ℝ) (e : Space),
      Function.Injective P ∧ Q 0 < 0 ∧ Q 1 < 0 ∧ 0 < Q 2 ∧ 0 < Q 3 ∧
      (∀ i, ⟪v,P i⟫ = 0) ∧ ⟪v,e⟫ = 0 ∧ ⟪e,P 1 - P 0⟫ = 0 ∧
      ⟪e,P 2 - P 0⟫ < 0 ∧ 0 < ⟪e,P 3 - P 0⟫ ∧
      0 < ⟪e,(0 : Space) - P 0⟫ ∧ ⟪e,B.e - P 0⟫ < 0 ∧
      Saddle P Q v 0 ∧ Saddle P Q v B.e := by
  obtain ⟨p,q,h⟩ := SmallDipoleSaddle.pair
  let P := vector B ∘ p
  have level (i) : ⟪v,P i⟫ = 0 := flat B _
  have obs (z : V) (off : ∀ i, p i ≠ z) (hs : SmallDipoleSaddle.Saddle (load p z q)) :
      Saddle P q v (vector B z) := by
    apply transfer B level (flat B z)
    · intro i eq
      exact off i ((Function.LeftInverse.injective (coord_vector B)) eq.symm)
    rw [coord_vector,show coord B ∘ P = p from funext fun i => coord_vector B (p i)]
    exact hs
  refine ⟨P,q,vector B n,(Function.LeftInverse.injective (coord_vector B)).comp h.inj,
    h.negative.1,h.negative.2,h.positive.1,h.positive.2,level,flat B n,
    (project B _ _).trans h.axis,(project B _ _).trans_lt h.sides.1,
    h.sides.2.trans_eq (project B _ _).symm,?_,?_,?_,?_⟩
  · simpa [P,x,vector] using h.marked.1.trans_eq (project B (p 0) x).symm
  · simpa [P,y,vector] using (project B (p 0) y).trans_lt h.marked.2
  · simpa [x,vector] using obs x (fun i => (h.off i).1) h.left
  simpa [y,vector] using obs y (fun i => (h.off i).2) h.right

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipolePhysical
