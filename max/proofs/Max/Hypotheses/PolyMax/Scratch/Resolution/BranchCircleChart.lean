import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleData

/-! # A uniform physical chart through axial degeneracy

The same two transverse directions gain at least 54 throughout
the charge interval. This gives a physical chart of fixed positive
radius including the balanced singular endpoint.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleChart

open Electrostatics Conditioned SplitScale BranchCone BranchCircleData
open BranchChartLine
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

theorem derivative (ε : ℝ) (v : Space) (i : Fin 3) :
    fderiv ℝ (field p (q ε)) 0 v i = diag ε i * v i := by
  rw [fderiv_field (BranchCircleFrame.off frame),jacobian_apply]
  simp only [distance]
  fin_cases i <;>
    simp [Fin.sum_univ_four,p,q,r,diag,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem gain (lo : 0 ≤ ε) (v : Space) (h : ⟪e,v⟫ = 0) :
    54 * ‖v‖ ≤ ‖fderiv ℝ (field p (q ε)) 0 v‖ := by
  simp [e,EuclideanSpace.inner_single_left] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three,derivative,Real.norm_eq_abs,sq_abs,mul_pow,h,mul_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  rw [mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (54:ℝ)^2 ≤ (-54-12*ε)^2
    nlinarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (54:ℝ)^2 ≤ (54+6*ε)^2
  nlinarith

theorem strong (lo : 0 ≤ ε) (hi : ε ≤ 1/4) : Transverse p (q ε) 0 e 1 := by
  intro v h
  rw [pow_one,unsigned lo hi]
  linarith [gain lo v h,mul_le_mul_of_nonneg_right hi (norm_nonneg v),norm_nonneg v]

theorem regular (lo : 0 < ε) : Nondegenerate p (q ε) 0 := by
  refine ⟨root ε,?_⟩
  have nz (i : Fin 3) : diag ε i ≠ 0 := by fin_cases i <;> simp [diag] <;> linarith
  refine ⟨?_,fun v => ⟨WithLp.toLp 2 fun i => v i / diag ε i,?_⟩⟩
  · intro u v h
    ext i
    have eq := congrArg (fun x : Space => x i) h
    rw [derivative,derivative] at eq
    exact mul_left_cancel₀ (nz i) eq
  ext i
  rw [derivative]
  exact mul_div_cancel₀ _ (nz i)

abbrev Chart (ε : ℝ) := Param p (q ε) 0 e 1 1

theorem exists_chart (lo : 0 ≤ ε) (hi : ε ≤ 1/4) : Nonempty (Chart ε) :=
  obtain_param ⟨0,active lo hi _⟩ (root ε) (BranchCircleField.axis frame _)
    (strong lo hi) le_rfl

def width : ℝ := 1/(7*2^21)

theorem width_eq : radius p 0 1 = width := by
  norm_num [BranchChartLine.radius,reach,clearance,width]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleChart
