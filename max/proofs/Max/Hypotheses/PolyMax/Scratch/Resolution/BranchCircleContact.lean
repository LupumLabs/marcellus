import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCap
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSites

/-! # Crowded perturbations have first-order contact with the circle condition

For four sites the unique affine dependence kills a scalar sample
exactly when the sample is affine on their plane. The Z and B+7A/4
tests give precisely this criterion on normal and radial speeds.
The remaining moment A also involves the charge variation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleContact

open Electrostatics BranchCircleInverse BranchCircleSites BranchCircleTerms
open BranchCircleData BranchCircleCone Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def Tangent {n : ℕ} (z : Fin n → Space) (c v : Space) (R : ℝ) (f : Fin n → Space) :=
  ∃ a b : Space, ∃ r : ℝ, ⟪v,b⟫ = 0 ∧
    ∀ i, ⟪v,f i-a⟫ + ⟪b,z i-c⟫ = 0 ∧ ⟪z i-c,f i-a⟫ = R*r

theorem radial {n : ℕ} (z : Fin n → Space) (w : Fin n → ℝ) (x v : Space) (d : Data n) :
    ∑ i, weight z w x i * ⟪z i-origin x v,d.1 i⟫ =
      -(A z w x d + 4/7*B z w x v d) := by
  rw [A,B,mul_sum,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [origin,← sub_sub,inner_sub_left,real_inner_smul_left,← neg_sub (z i) x,inner_neg_left]
  ring

def center := origin 0 u

theorem affine (f : Fin 4 → ℝ) (eq : ∑ i, weight p (q 0) 0 i * f i = 0) :
    ∃ l : ℝ, ∃ v : Space, ⟪e,v⟫ = 0 ∧ ∀ i, f i = l+⟪v,p i-center⟫ := by
  simp [weights,w,Fin.sum_univ_four] at eq
  let v : Space := WithLp.toLp 2 ![7/6*(f 0-f 1),25/6*(f 2-f 3),0]
  refine ⟨(f 0+f 1)/2,v,?_,?_⟩
  · simp [e,v,EuclideanSpace.inner_single_left]
  intro i
  fin_cases i <;>
    norm_num [v,p,center,origin,u,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.single_apply,Matrix.cons_val_two] <;> linarith!

theorem tangent (d : Data 4) (a : A p (q 0) 0 d = 0) (b : B p (q 0) 0 u d = 0)
    (z : Z p (q 0) 0 e d = 0) : Tangent p center e (3/7) d.1 := by
  obtain ⟨l,v,orth,normal⟩ := affine (fun i => ⟪e,d.1 i⟫) z
  obtain ⟨m,w,trans,horiz⟩ := affine (fun i => ⟪p i-center,d.1 i⟫)
    (by rw [center,radial,a,b]; ring)
  refine ⟨w+l • e,-v,m/(3/7),by rw [inner_neg_right,orth,neg_zero],?_⟩
  intro i
  have flat : ⟪e,p i-center⟫ = 0 := (BranchCircleSites.ring frame).plane i
  constructor
  · rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      frame.unit,inner_neg_left,trans,normal i]
    ring
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_comm e (p i-center),flat,real_inner_comm w (p i-center),horiz i]
  ring

theorem contact (d : Data 4)
    (crowded : ∀ ρ > 0, ¬ Cap (p,q 0) 0 d ρ 3) :
    Tangent p center e (3/7) d.1 ∧ A p (q 0) 0 d = 0 := by
  obtain ⟨C⟩ := BranchCircleChart.exists_chart (ε := 0) le_rfl (by norm_num)
  obtain ⟨a,b,z⟩ := BranchCircleCap.obstruction (C := C) frame
    (by rw [value]; ring) crowded
  exact ⟨tangent d a b z,a⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleContact
