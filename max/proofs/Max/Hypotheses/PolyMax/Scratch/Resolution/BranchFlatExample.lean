import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatConfinement
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel

/-! # A singular physical component with a fourth-power certificate

The twelve-site model has zero field and zero spatial derivative at
the origin. For its normalized quadratic, a list of fifteen rational
terms produces each fourth power with total cost 192/5, less than
2^6. At all doubled precisions j ≥ 8 this bounds the entire component
by 64 distinct equilibria. The derivative vanishes, so quantitative
confinement strengthens the result to a singleton.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatExample

open Electrostatics BranchPhysical BranchFlatMoment BranchFlatIdeal BranchFlatNormal
open BranchFlatModel

set_option autoImplicit false
noncomputable section

private def coeff : Fin 15 → ℝ :=
  ![-41/10,37/5,-23/10,8/5,2/5,2,-17/10,3,-11/10,18/5,-16/5,-29/10,3/5,1/10,-22/5]

private def pair (i j : Fin 3) : Index := Pi.single i 1 + Pi.single j 1

private def powers (x y z : Fin 3) : Fin 15 → Index :=
  ![pair z z,pair y z,pair y y,pair x z,pair x y,pair x x,
    pair z z,pair y z,pair y y,pair x z,pair x y,pair z z,pair y z,pair y y,pair x z]

private def slot (x y z : Fin 3) : Fin 15 → Fin 3 :=
  ![x,x,x,x,x,x,y,y,y,y,y,z,z,z,z]

private theorem price : ∑ i, |coeff i| = 192/5 := by
  simp only [Fin.sum_univ_succ,coeff,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty]
  norm_num

private theorem identity (x y z : Fin 3) (w : Space)
    (sum : ∑ k, w k = w x + w y + w z)
    (squares : ∑ k, w k ^ 2 = w x ^ 2 + w y ^ 2 + w z ^ 2) :
    w x ^ 4 = ∑ i, coeff i * (mon (powers x y z i) w * leading p q 0 w (slot x y z i)) := by
  simp only [Fin.sum_univ_succ (n := 14),coeff,powers,slot]
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,pair,mon_add,mon_single,pow_one]
  simp only [formula,sum,squares]
  ring

/-- One cyclic family of rational identities in the physical quadratic. -/
theorem generated : Generated (leading p q 0) 4 6 := by
  intro x
  refine ⟨15,coeff,powers x (x+1) (x+2),slot x (x+1) (x+2),?_,?_⟩
  · rw [price]
    norm_num
  intro w
  apply identity
  · rw [← Equiv.sum_comp (Equiv.addLeft x) (fun i => w i),Fin.sum_univ_three]
    simp
  · rw [← Equiv.sum_comp (Equiv.addLeft x) (fun i => w i^2),Fin.sum_univ_three]
    simp

theorem singleton (j : ℕ) (hj : 8 ≤ j) : cluster p q 0 j = {0} := by
  have h : 2*level (6+4)+24 ≤ 2^j :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact BranchFlatConfinement.singleton ⟨0,active 0⟩ root derivative generated.control h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatExample
