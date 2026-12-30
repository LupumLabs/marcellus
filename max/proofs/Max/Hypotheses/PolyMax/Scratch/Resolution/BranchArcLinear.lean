import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcScalar

/-! # Kernel of the moving balance equations

In a velocity solving the three vector and two scalar equations,
the varying weights annihilate the constant test, and their signed
squared-distance moment is twice the radial displacement moment.
Testing the vector equation on the tangent and bend now gives the
two remaining cancellations, without a choice of observer velocity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcLinear

open Electrostatics BranchArcFrame BranchArcTerms BranchArcRate BranchCircleInverse Finset
open BranchArcScalar BranchCircleSystem
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e v y : Space} {a b : ℝ} {d : Data 4}

theorem projection (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (df : HasDerivAt (fun t : ℝ => field (p+t • d.1) (q+t • d.2) (x+t • y)) 0 0)
    (z : Space) :
    ∑ i, rate p q x y d 3 i * ⟪z,x-p i⟫ = shift p q x z d := by
  let J := fun i => weight p q x i • (y-d.1 i) + rate p q x y d 3 i • (x-p i)
  have der : HasDerivAt (fun t : ℝ => field (p+t • d.1) (q+t • d.2) (x+t • y))
      (∑ i, J i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have m := (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x).fun_sub
      (((hasDerivAt_id' (0:ℝ)).smul_const (d.1 i)).const_add (p i))
    have r := (single root.1 q y d 3 (Or.inr rfl) i).smul m
    simpa only [zero_smul,one_smul,add_zero,zero_mul,J,weight] using! r
  have eq : ⟪z,∑ i, J i⟫ =
      (∑ i, rate p q x y d 3 i * ⟪z,x-p i⟫) +
      (∑ i, weight p q x i)*⟪z,y⟫ - shift p q x z d := by
    rw [shift,inner_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [show J i = _ + _ from rfl,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,inner_sub_right]
    ring
  rw [zero,zero_mul,add_zero,der.unique df,inner_zero_right] at eq
  exact sub_eq_zero.mp eq.symm

theorem silent (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0)
    (df : HasDerivAt (fun t : ℝ => field (p+t • d.1) (q+t • d.2) (x+t • y)) 0 0)
    (dl : HasDerivAt (fun t : ℝ => scalar ((p,q)+t • d) (x+t • y) 3) 0 0)
    (dm : HasDerivAt (fun t : ℝ => scalar ((p,q)+t • d) (x+t • y) 1) 0 0) :
    Silent p q x e v a b d := by
  have l := (scalar_deriv root.1 q y d 3 (Or.inr rfl)).unique dl
  have m := (scalar_deriv root.1 q y d 1 (Or.inl rfl)).unique dm
  rw [potential root] at m
  have aux (z : Space) (r u : ℝ) (hz : ∀ i, u+2*⟪z,x-p i⟫ = r*dist x (p i)^2) :
      shift p q x z d = r * offset p q x d := by
    have eq : u * (∑ i, rate p q x y d 3 i) + 2*shift p q x z d =
        r * ∑ i, rate p q x y d 3 i * dist x (p i)^2 := by
      rw [← projection root zero df,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      linear_combination rate p q x y d 3 i * hz i
    rw [l,second root] at eq
    linear_combination 1/2 * eq + r/2 * m
  exact ⟨m,aux e a 0 (by simpa using h.tangent),aux v b 1 h.bend⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcLinear
