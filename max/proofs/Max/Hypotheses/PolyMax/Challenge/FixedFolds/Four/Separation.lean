import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Generic
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Dependent

/-! # Separation of the two conormals for a tetrahedron -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x y v w : Space}
  {s : Set (Fin 4 × Fin 3)}

/-- The two dipole fields cannot agree on all four sites. Only the
equilibrium equations at their poles enter this assertion. -/
theorem no_match (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0) (left : Equilibrium p q x)
    (right : Equilibrium p q y) (ne : x ≠ y) (unit : ‖v‖^2 = 1) (nw : w ≠ 0)
    (eq : ∀ i, tidal v (x-p i) = tidal w (y-p i)) : False := by
  have loc (i) : Site (x-y) v w (x-p i) (y-p i) :=
    ⟨by abel,sub_ne_zero.mpr ne,sub_ne_zero.mpr (left.1 i),sub_ne_zero.mpr (right.1 i),eq i⟩
  by_cases nh : ∀ i, h (x-y) v w (x-p i) (y-p i) ≠ 0
  · exact generic hs ind aff hq left right unit loc nh
  push Not at nh
  obtain ⟨i,hi⟩ := nh
  have nv : v ≠ 0 := by rintro rfl; norm_num at unit
  exact dependent hs ind aff hq left right nv nw loc
    (show Exceptional (x-y) v w (x-p i) (y-p i) from ⟨loc i,hi⟩)

theorem second (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0) : Five.Second p q := by
  intro x v y w left right ne c d flat
  have eq := match_of_flat hq left.root.1 right.root.1 flat
  by_cases hc : c = 0
  · have e := eq 0
    rw [Five.scale,Five.scale,hc,zero_smul] at e
    exact ⟨hc,(smul_eq_zero.mp e.symm).resolve_right
      (action_ne (sub_ne_zero.mpr (right.root.1 0)) right.ne)⟩
  have dw : d • w ≠ 0 := by
    have e := eq 0
    intro h
    rw [h,tidal_eq 0,inner_zero_right,smul_zero,mul_zero,zero_div,zero_smul,sub_self] at e
    exact action_ne (sub_ne_zero.mpr (left.root.1 0)) (smul_ne_zero hc left.ne) e
  exfalso
  refine no_match hs ind aff hq left.root right.root ne left.unit
    (smul_ne_zero (inv_ne_zero hc) dw) ?_
  intro i
  rw [Five.scale,← eq i,Five.scale,inv_smul_smul₀ hc]

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
