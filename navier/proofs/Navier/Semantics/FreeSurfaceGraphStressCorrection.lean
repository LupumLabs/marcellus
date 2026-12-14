import Navier.Semantics.FreeSurfaceGraphStressTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The top-zero vertical primitive corrects the actual physical divergence.
Only its vertical derivative is used; horizontal derivatives of C33 are not
assumed. This is a classical pointwise result, not a weak H(div) extension or
a numerical geometry/coercivity certificate. -/
namespace Navier.Semantics.FreeSurfaceGraphStressCorrection
open MeasureTheory FreeSurfaceGraphStressChart FreeSurfaceGraphStressDifferential
open FreeSurfaceGraphStressAlgebra FreeSurfaceGraphStressPiola FreeSurfaceGraphStressRows
open FreeSurfaceGraphStressTransport
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def fibrePrimitive (g : Chart) (Z : Point → Tensor) (X : Horizontal) (s : ℝ) : ℝ :=
  ∫ u in s..0, defect g Z (point X u)

def correction (g : Chart) (Z : Point → Tensor) (p : Point) : Tensor :=
  verticalTensor (fibrePrimitive g Z (horizontal p) ((psi g p) 2))

def corrected (g : Chart) (Z : Point → Tensor) (p : Point) : Tensor :=
  uncorrected g Z p+correction g Z p

theorem primitive_top (g : Chart) (Z : Point → Tensor) (X : Horizontal) :
    fibrePrimitive g Z X 0=0 := by simp [fibrePrimitive]

theorem primitive_hasDerivAt (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (continuous : Continuous (fun u => defect g Z (point X u))) (s : ℝ) :
    HasDerivAt (fibrePrimitive g Z X) (-defect g Z (point X s)) s := by
  simpa only [fibrePrimitive] using!
    intervalIntegral.integral_hasDerivAt_left (continuous.intervalIntegrable s 0)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem correction_representation (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0) :
    correction g Z (phi g x)=verticalTensor (fibrePrimitive g Z (horizontal x) (x 2)) := by
  simp only [correction,phi_horizontal,psi_phi g x hj]

theorem correction_top (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (hj : jacobian g (point X 0)≠0) : correction g Z (phi g (point X 0))=0 := by
  rw [correction_representation g Z (point X 0) hj]
  simp [point,primitive_top,verticalTensor_zero]

theorem correction33_hasDerivAt (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0)
    (continuous : Continuous (fun u => defect g Z (point (horizontal x) u))) :
    HasDerivAt (fun u => correction g Z (line (phi g x) 2 u) 2 2)
      (-defect g Z x/jacobian g x) ((phi g x) 2) := by
  have inner := (ContinuousLinearMap.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt
    ((phi g x) 2) (psi_line_hasDerivAt g x 2 hj)
  have outer : HasDerivAt (fibrePrimitive g Z (horizontal x)) (-defect g Z x)
      ((psi g (line (phi g x) 2 ((phi g x) 2))) 2) := by
    rw [line_self,psi_phi g x hj]
    simpa only [point_eta] using! primitive_hasDerivAt g Z (horizontal x) continuous (x 2)
  have composed := outer.comp ((phi g x) 2) inner
  simpa [correction,verticalTensor,horizontal_line_vertical,phi_horizontal,inverseA,
    Function.comp_def,div_eq_mul_inv] using! composed

theorem correction_divergence (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0)
    (continuous : Continuous (fun u => defect g Z (point (horizontal x) u))) (i : Fin 3) :
    tensorDivergence (correction g Z) (phi g x) i=
      if i=2 then -defect g Z x/jacobian g x else 0 := by
  have derivative := (correction33_hasDerivAt g Z x hj continuous).deriv
  fin_cases i
  · simp [tensorDivergence,coordinatePartial,correction,verticalTensor]
  · simp [tensorDivergence,coordinatePartial,correction,verticalTensor]
  · simpa [tensorDivergence,Fin.sum_univ_succ,coordinatePartial,correction,verticalTensor] using!
      derivative

theorem corrected_symmetric (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0) (symmetric : (Z x).transpose=Z x) :
    (corrected g Z (phi g x)).transpose=corrected g Z (phi g x) := by
  rw [corrected,Matrix.transpose_add,uncorrected_symmetric g Z x hj symmetric]
  simp only [correction,verticalTensor_symmetric]

theorem corrected_top_traction (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (hj : jacobian g (point X 0)≠0) :
    (corrected g Z (phi g (point X 0))).mulVec (normal g X)=
      (A g (point X 0)).mulVec ((Z (point X 0)).mulVec (basis 2)) := by
  rw [corrected,correction_top g Z X hj,add_zero]
  exact uncorrected_top_traction g Z X hj

theorem corrected_divergence (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x)
    (hj : jacobian g x≠0)
    (continuous : Continuous (fun u => defect g Z (point (horizontal x) u))) (i : Fin 3) :
    tensorDivergence (corrected g Z) (phi g x) i=
      (∑ a, A g x i a*tensorDivergence Z x a)/jacobian g x := by
  by_cases hi : i=2
  · subst i
    have regular := uncorrected_vertical_differentiableAt g Z dZ x hZ hj
    have primitive := correction33_hasDerivAt g Z x hj continuous
    have sumDerivative := (regular.hasDerivAt.add primitive).deriv
    have sum33 : coordinatePartial (fun p => corrected g Z p 2 2) 2 (phi g x)=
        coordinatePartial (fun p => uncorrected g Z p 2 2) 2 (phi g x)-
          defect g Z x/jacobian g x := by
      simpa only [coordinatePartial,corrected,Pi.add_apply,sub_eq_add_neg,neg_div] using!
        sumDerivative
    have same0 : (fun p => corrected g Z p 2 0)=(fun p => uncorrected g Z p 2 0) := by
      funext p
      simp [corrected,correction,verticalTensor]
    have same1 : (fun p => corrected g Z p 2 1)=(fun p => uncorrected g Z p 2 1) := by
      funext p
      simp [corrected,correction,verticalTensor]
    have total : tensorDivergence (corrected g Z) (phi g x) 2=
        tensorDivergence (uncorrected g Z) (phi g x) 2-defect g Z x/jacobian g x := by
      simp [tensorDivergence,Fin.sum_univ_succ]
      rw [same0,same1,sum33]
      ring
    rw [total,uncorrected_divergence g Z dZ x hZ hj]
    simp only [ite_true]
    ring
  · have sameRow (j : Fin 3) : (fun p => corrected g Z p i j)=
        (fun p => uncorrected g Z p i j) := by
      funext p
      simp [corrected,correction,verticalTensor,hi]
    have same : tensorDivergence (corrected g Z) (phi g x) i=
        tensorDivergence (uncorrected g Z) (phi g x) i := by
      unfold tensorDivergence
      simp only [sameRow]
    rw [same,uncorrected_divergence g Z dZ x hZ hj]
    simp [hi]

theorem corrected_representation (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0) :
    corrected g Z (phi g x)=
      (jacobian g x)⁻¹ • (A g x*Z x*(A g x).transpose)+
        verticalTensor (fibrePrimitive g Z (horizontal x) (x 2)) := by
  rw [corrected,uncorrected_representation g Z x hj,correction_representation g Z x hj]
  rfl

theorem map_hessian_is_actual (g : Chart) (x : Point) (i a j : Fin 3) :
    coordinatePartial (fun y => coordinatePartial (fun z => phi g z i) a y) j x=
      if i=2 then mapHessian g x a j else 0 := by
  have first : (fun y => coordinatePartial (fun z => phi g z i) a y)=(fun y => A g y i a) :=
    funext (fun y => chart_derivative g y i a)
  rw [first]
  exact actual_map_hessian g x i a j

/-- Physical positive-depth specialization of the pointwise commuting law.
No smallness or boundary-force compatibility condition is needed. -/
theorem corrected_divergence_positive (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x)
    (hj : 0<jacobian g x)
    (continuous : Continuous (fun u => defect g Z (point (horizontal x) u))) :
    tensorDivergence (corrected g Z) (phi g x)=
      (jacobian g x)⁻¹ • (A g x).mulVec (tensorDivergence Z x) := by
  funext i
  change tensorDivergence (corrected g Z) (phi g x) i=
    (jacobian g x)⁻¹*(∑ a, A g x i a*tensorDivergence Z x a)
  rw [corrected_divergence g Z dZ x hZ (ne_of_gt hj) continuous i]
  ring

end
end Navier.Semantics.FreeSurfaceGraphStressCorrection
