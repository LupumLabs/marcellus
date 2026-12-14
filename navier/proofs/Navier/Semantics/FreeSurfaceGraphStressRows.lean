import Navier.Semantics.FreeSurfaceGraphStressPiola
import Navier.Semantics.FreeSurfaceGraphStressAlgebra

/-! Actual reference derivatives of the chart matrix and of its tensor rows.
The Hessian contraction is derived from these scalar derivatives; it is not a
premise or a correction chosen from retained equilibrium equations. -/
namespace Navier.Semantics.FreeSurfaceGraphStressRows
open FreeSurfaceGraphStressChart FreeSurfaceGraphStressDifferential
open FreeSurfaceGraphStressAlgebra FreeSurfaceGraphStressPiola
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def hessianRow3 (g : Chart) (x : Point) (i : Fin 2) : Point :=
  ![g.hessian (horizontal x) i 0,g.hessian (horizontal x) i 1,0]

theorem slope_line_hasDerivAt (g : Chart) (x : Point) (i : Fin 2) (j : Fin 3) :
    HasDerivAt (fun u => g.slope (horizontal (line x j u)) i) (hessianRow3 g x i j) (x j) := by
  have atLine : HasFDerivAt (fun X => g.slope X i) (linearForm (g.hessian (horizontal x) i))
      (horizontal (line x j (x j))) := by
    rw [line_self]
    exact g.slope_derivative _ _
  have composed := atLine.comp_hasDerivAt (x j) (line_horizontal_hasDerivAt x j (x j))
  have coefficient : linearForm (g.hessian (horizontal x) i) (horizontal (basis j))=
      hessianRow3 g x i j := by
    fin_cases j <;> simp [linearForm_apply,horizontal_apply,basis,hessianRow3,Fin.sum_univ_succ]
  simpa only [Function.comp_def,coefficient] using! composed

theorem A_line_hasDerivAt (g : Chart) (x : Point) (i a j : Fin 3) :
    HasDerivAt (fun u => A g (line x j u) i a)
      (if i=2 then mapHessian g x a j else 0) (x j) := by
  by_cases hi : i=2
  · subst i
    fin_cases a
    · have product := (r_line_hasDerivAt g x j).mul (slope_line_hasDerivAt g x 0 j)
      change HasDerivAt (fun u => r g (line x j u)*g.slope (horizontal (line x j u)) 0)
        (mapHessian g x 0 j) (x j)
      have coefficient : (basis j 2/g.depth)*g.slope (horizontal x) 0+
          r g x*hessianRow3 g x 0 j=mapHessian g x 0 j := by
        fin_cases j <;> simp [basis,hessianRow3,mapHessian]
        ring
      simpa only [line_self,coefficient] using! product
    · have product := (r_line_hasDerivAt g x j).mul (slope_line_hasDerivAt g x 1 j)
      change HasDerivAt (fun u => r g (line x j u)*g.slope (horizontal (line x j u)) 1)
        (mapHessian g x 1 j) (x j)
      have coefficient : (basis j 2/g.depth)*g.slope (horizontal x) 1+
          r g x*hessianRow3 g x 1 j=mapHessian g x 1 j := by
        fin_cases j <;> simp [basis,hessianRow3,mapHessian]
        ring
      simpa only [line_self,coefficient] using! product
    · have jac := jacobian_line_hasDerivAt g x j
      fin_cases j <;> simpa [A,mapHessian,slope3] using! jac
  · have constant : ∀ y, A g y i a=if i=a then 1 else 0 := by
      intro y
      fin_cases i <;> fin_cases a <;> simp_all [A]
    simpa only [constant,if_neg hi] using! hasDerivAt_const (x j) (if i=a then (1:ℝ) else 0)

theorem actual_map_hessian (g : Chart) (x : Point) (i a j : Fin 3) :
    coordinatePartial (fun y => A g y i a) j x=
      if i=2 then mapHessian g x a j else 0 :=
  (A_line_hasDerivAt g x i a j).deriv

def seedRow (g : Chart) (Z : Point → Tensor) (x : Point) (i : Fin 3) : Point :=
  fun b => ∑ a, A g x i a*Z x a b

def tensorDivergence (Z : Point → Tensor) (x : Point) : Point :=
  fun i => ∑ j, coordinatePartial (fun y => Z y i j) j x

theorem A_differentiableAt (g : Chart) (x : Point) (i a : Fin 3) :
    DifferentiableAt ℝ (fun y => A g y i a) x := by
  let read : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have projection := read.hasFDerivAt (x := x)
  have radial := (projection.mul_const g.depth⁻¹).const_add 1
  have hr : DifferentiableAt ℝ (r g) x := by
    simpa only [r,div_eq_mul_inv] using! radial.differentiableAt
  have height := (g.height_derivative (horizontal x)).comp x horizontal.hasFDerivAt
  have hj := (height.mul_const g.depth⁻¹).const_add 1
  have hJ : DifferentiableAt ℝ (jacobian g) x := by
    simpa only [jacobian,div_eq_mul_inv,Function.comp_def] using! hj.differentiableAt
  have hs (k : Fin 2) : DifferentiableAt ℝ (fun y => g.slope (horizontal y) k) x :=
    ((g.slope_derivative (horizontal x) k).comp x horizontal.hasFDerivAt).differentiableAt
  fin_cases i <;> fin_cases a <;> simp only [A]
  all_goals first | exact differentiableAt_const _ | exact hJ |
    simpa using! hr.mul (hs 0) | simpa using! hr.mul (hs 1)

theorem seedRow_differentiableAt (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x) (i b : Fin 3) :
    DifferentiableAt ℝ (fun y => seedRow g Z y i b) x := by
  have term := fun a => (A_differentiableAt g x i a).mul (hZ a b).differentiableAt
  have all := (term 0).add ((term 1).add (term 2))
  simpa [seedRow,Fin.sum_univ_succ] using! all

theorem scalar_line_hasDerivAt (f : Point → ℝ) (df : Point →L[ℝ] ℝ)
    (x : Point) (hf : HasFDerivAt f df x) (j : Fin 3) :
    HasDerivAt (fun u => f (line x j u)) (coordinatePartial f j x) (x j) := by
  have atLine : HasFDerivAt f df (line x j (x j)) := by rwa [line_self]
  have composed := atLine.comp_hasDerivAt (x j) (line_hasDerivAt x j (x j))
  simpa only [Function.comp_def,coordinatePartial_eq f df x hf] using! composed

theorem seedRow_partial (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x) (i j : Fin 3) :
    coordinatePartial (fun y => seedRow g Z y i j) j x=
      ∑ a, ((if i=2 then mapHessian g x a j else 0)*Z x a j+
        A g x i a*coordinatePartial (fun y => Z y a j) j x) := by
  have term := fun a => (A_line_hasDerivAt g x i a j).mul
    (scalar_line_hasDerivAt (fun y => Z y a j) (dZ a j) x (hZ a j) j)
  have all := (term 0).add ((term 1).add (term 2))
  simpa [coordinatePartial,seedRow,Fin.sum_univ_succ,line_self] using! all.deriv

theorem seedRow_divergence (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x) (i : Fin 3) :
    vectorDivergence (fun y => seedRow g Z y i) x=
      ∑ a, A g x i a*tensorDivergence Z x a+(if i=2 then defect g Z x else 0) := by
  simp only [vectorDivergence,seedRow_partial g Z dZ x hZ]
  by_cases hi : i=2
  · simp only [hi,ite_true,tensorDivergence,defect,Fin.sum_univ_succ]
    ring
  · simp only [hi,ite_false,tensorDivergence,Fin.sum_univ_succ]
    ring

end
end Navier.Semantics.FreeSurfaceGraphStressRows
