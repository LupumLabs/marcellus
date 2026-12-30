import Navier.Semantics.FreeSurfaceGraphStressCorrection

/-! Smooth local controls: identity, constant-height scaling, and an affine
slope whose bottom-fixed chart has a nonzero mixed Hessian defect even though
the surface Hessian vanishes. The affine graph is local, not periodic. -/
namespace Navier.Semantics.FreeSurfaceGraphStressRegressions
open FreeSurfaceGraphStressChart FreeSurfaceGraphStressDifferential
open FreeSurfaceGraphStressAlgebra FreeSurfaceGraphStressPiola FreeSurfaceGraphStressRows
open FreeSurfaceGraphStressTransport FreeSurfaceGraphStressCorrection
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def constantChart (h : ℝ) (hh : 0<h) (c : ℝ) : Chart where
  depth := h
  depth_pos := hh
  height _ := c
  slope _ := 0
  hessian _ := 0
  height_derivative X := by simpa [linearForm] using! hasFDerivAt_const c X
  slope_derivative X i := by simpa [linearForm] using! hasFDerivAt_const (0:ℝ) X

theorem constant_jacobian (h : ℝ) (hh : 0<h) (c : ℝ) (x : Point) :
    jacobian (constantChart h hh c) x=1+c/h := rfl

theorem constant_defect (h : ℝ) (hh : 0<h) (c : ℝ) (Z : Point → Tensor) (x : Point) :
    defect (constantChart h hh c) Z x=0 := by
  simp [defect,mapHessian,constantChart,Fin.sum_univ_succ]

theorem constant_correction (h : ℝ) (hh : 0<h) (c : ℝ) (Z : Point → Tensor) (p : Point) :
    correction (constantChart h hh c) Z p=0 := by
  simp [correction,fibrePrimitive,constant_defect,verticalTensor_zero]

theorem flat_A (h : ℝ) (hh : 0<h) (x : Point) : A (constantChart h hh 0) x=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A,constantChart,jacobian]

theorem flat_phi (h : ℝ) (hh : 0<h) (x : Point) : phi (constantChart h hh 0) x=x := by
  funext i
  fin_cases i <;> simp [phi,point,constantChart,horizontal_apply]

theorem flat_pushforward (h : ℝ) (hh : 0<h) (Z : Point → Tensor) (x : Point) :
    pushforward (constantChart h hh 0) Z x=Z x := by
  rw [pushforward,flat_A,constant_jacobian]
  simp

theorem flat_corrected (h : ℝ) (hh : 0<h) (Z : Point → Tensor) (x : Point) :
    corrected (constantChart h hh 0) Z x=Z x := by
  have hj : jacobian (constantChart h hh 0) x≠0 := by simp [constant_jacobian]
  have flat := uncorrected_representation _ Z x hj
  rw [flat_phi, flat_pushforward] at flat
  rw [corrected, constant_correction, add_zero, flat]

theorem constant_horizontal_block (h : ℝ) (hh : 0<h) (c : ℝ)
    (Z : Point → Tensor) (x : Point) (i j : Fin 2) :
    pushforward (constantChart h hh c) Z x i.castSucc j.castSucc=
      Z x i.castSucc j.castSucc/(1+c/h) := by
  change (jacobian (constantChart h hh c) x)⁻¹*
    (∑ k, (∑ a, A (constantChart h hh c) x i.castSucc a*Z x a k)*
      A (constantChart h hh c) x j.castSucc k)=_
  fin_cases i <;> fin_cases j <;>
    simp [A,constantChart,jacobian,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm]

theorem constant_cross_block (h : ℝ) (hh : 0<h) (c : ℝ)
    (Z : Point → Tensor) (x : Point) (i : Fin 2) (hj : 1+c/h≠0) :
    pushforward (constantChart h hh c) Z x i.castSucc 2=Z x i.castSucc 2 := by
  change (jacobian (constantChart h hh c) x)⁻¹*
    (∑ k, (∑ a, A (constantChart h hh c) x i.castSucc a*Z x a k)*
      A (constantChart h hh c) x 2 k)=_
  fin_cases i <;> simp [A,constantChart,jacobian,Fin.sum_univ_succ]
  all_goals rw [mul_comm _ (1 + c / h), inv_mul_cancel_left₀ hj]

theorem constant_vertical_block (h : ℝ) (hh : 0<h) (c : ℝ)
    (Z : Point → Tensor) (x : Point) (hj : 1+c/h≠0) :
    pushforward (constantChart h hh c) Z x 2 2=(1+c/h)*Z x 2 2 := by
  change (jacobian (constantChart h hh c) x)⁻¹*
    (∑ k, (∑ a, A (constantChart h hh c) x 2 a*Z x a k)*
      A (constantChart h hh c) x 2 k)=_
  simp [A,constantChart,jacobian,Fin.sum_univ_succ]
  rw [mul_comm _ (1 + c / h), inv_mul_cancel_left₀ hj]

def affineChart (h : ℝ) (hh : 0<h) (c a b : ℝ) : Chart where
  depth := h
  depth_pos := hh
  height X := c+linearForm ![a,b] X
  slope _ := ![a,b]
  hessian _ := 0
  height_derivative X := by
    simpa only using! ((linearForm ![a,b]).hasFDerivAt (x := X)).const_add c
  slope_derivative X i := by
    simpa [linearForm] using! hasFDerivAt_const (![a,b] i) X

def tilted : Chart := affineChart 1 (by norm_num) 0 1 0
def origin : Point := ![0,0,0]
def mixedSeed : Point → Tensor := fun _ => !![0,0,1;0,0,0;1,0,0]

theorem tilted_surface_hessian_zero : tilted.hessian (horizontal origin)=0 := rfl

theorem tilted_depth_positive : 0<jacobian tilted origin := by
  norm_num [jacobian,tilted,affineChart,origin,linearForm_apply,Fin.sum_univ_succ,horizontal_apply]

theorem tilted_mixed_hessian : mapHessian tilted origin 0 2=1 ∧
    mapHessian tilted origin 2 0=1 := by
  norm_num [mapHessian,tilted,affineChart]
  exact ⟨rfl, rfl⟩

theorem mixedSeed_symmetric (x : Point) : (mixedSeed x).transpose=mixedSeed x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mixedSeed_derivative (x : Point) (i j : Fin 3) :
    HasFDerivAt (𝕜 := ℝ) (fun y => mixedSeed y i j) 0 x := by
  simpa only [mixedSeed] using! hasFDerivAt_const ((mixedSeed x) i j) x

theorem mixedSeed_divergence (x : Point) : tensorDivergence mixedSeed x=0 := by
  funext i
  simp [tensorDivergence,coordinatePartial,mixedSeed]

theorem omitted_defect_nonzero : defect tilted mixedSeed origin=2 := by
  norm_num [defect,mapHessian,tilted,affineChart,mixedSeed,Fin.sum_univ_succ]

theorem tilted_fibre_continuous :
    Continuous (fun u => defect tilted mixedSeed (point (horizontal origin) u)) := by
  have same : (fun u => defect tilted mixedSeed (point (horizontal origin) u))=fun _ => (2:ℝ) := by
    funext u
    norm_num [defect,mapHessian,tilted,affineChart,mixedSeed,Fin.sum_univ_succ]
  rw [same]
  exact continuous_const

theorem uncorrected_mixed_divergence :
    tensorDivergence (uncorrected tilted mixedSeed) (phi tilted origin) 2=2 := by
  rw [uncorrected_divergence tilted mixedSeed (fun _ _ => 0) origin
    (mixedSeed_derivative origin) (ne_of_gt tilted_depth_positive),
    omitted_defect_nonzero,mixedSeed_divergence]
  norm_num [jacobian,tilted,affineChart,origin,linearForm_apply,Fin.sum_univ_succ,horizontal_apply]

theorem corrected_mixed_divergence :
    tensorDivergence (corrected tilted mixedSeed) (phi tilted origin)=0 := by
  funext i
  rw [corrected_divergence tilted mixedSeed (fun _ _ => 0) origin
    (mixedSeed_derivative origin) (ne_of_gt tilted_depth_positive) tilted_fibre_continuous,
    mixedSeed_divergence]
  simp

end
end Navier.Semantics.FreeSurfaceGraphStressRegressions
