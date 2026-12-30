import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleField

/-! # Arbitrary strengths on one source circle

For an observation off the source plane, the normal equation forces
the signed inverse-cube sum to vanish. Together with the other field
equations this preserves the entire zero whenever all source distances
are multiplied by a common positive factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSites

open Electrostatics BranchCircleFrame BranchCircleField Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c e u : Space} {R a : ℝ}

structure Ring (p : Fin n → Space) (c e : Space) (R : ℝ) : Prop where
  unit : ‖e‖ = 1
  plane : ∀ i, ⟪e,p i-c⟫ = 0
  radius : ∀ i, ‖p i-c‖ = R

def origin (x u : Space) := x+(4/7:ℝ) • u

theorem ring (h : Frame p x e u) : Ring p (origin x u) e (3/7) := by
  constructor
  · exact h.unit
  · intro i
    rw [origin,← sub_sub,inner_sub_right,real_inner_smul_right,h.orth,← neg_sub x (p i),
      inner_neg_right,h.plane]
    ring
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/7)).mp
  rw [origin,← sub_sub,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    h.horiz,real_inner_smul_right,real_inner_comm u (p i-x),← dist_eq_norm,dist_comm]
  linarith only [h.law i]

theorem project (h : Ring p c e R) (q : Fin n → ℝ) (y : Space) :
    ⟪e,field p q y⟫ = ⟪e,y-c⟫ * value p q y := by
  rw [field,inner_sum,value,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right,← sub_sub_sub_cancel_right y (p i) c,inner_sub_right,h.plane,
    sub_zero,mul_comm]

theorem balanced (h : Ring p c e R) (root : Equilibrium p q y) (high : ⟪e,y-c⟫ ≠ 0) :
    value p q y = 0 := by
  have eq := project h q y
  rw [root.2,inner_zero_right] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left high

theorem preserve (root : Equilibrium p q x) (zero : value p q x = 0)
    (pos : 0 < a) (ratio : ∀ i, dist y (p i) = a * dist x (p i)) :
    Equilibrium p q y := by
  refine ⟨fun i => dist_pos.mp ((ratio i).symm ▸ mul_pos pos (dist_pos.mpr (root.1 i))),?_⟩
  have eq : field p q y = (a^3)⁻¹ • (field p q x + value p q x • (y-x)) := by
    rw [field,field,value,sum_smul,← sum_add_distrib,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [← smul_add,show x-p i+(y-x) = y-p i by abel,weight,weight,ratio,mul_pow,smul_smul]
    congr 1
    ring
  rw [eq,root.2,zero,zero_smul,add_zero,smul_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSites
