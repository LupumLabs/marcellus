import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.RawResidual
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval

/-! The finite matrix rows, positive LDLᵀ pivots and their interval budgets. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace BigOperators
open ContinuousLinearMap (adjoint_inner_right)
open NavierReciprocalGraphDecisionSource (weight weight_words)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

abbrev Coordinates (ι : Type) := EuclideanSpace ℝ ι

def rowMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (a : Matrix ι κ ℝ) :
    Coordinates κ →L[ℝ] Coordinates ι :=
  a.toEuclideanLin.toContinuousLinearMap

theorem rowMap_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (a : Matrix ι κ ℝ)
    (x : Coordinates κ) (i : ι) :
    rowMap a x i = ∑ j, a i j * x j := rfl

theorem rowMap_adjoint {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : Matrix ι κ ℝ) (x : Coordinates ι) (j : κ) :
    (rowMap a).adjoint x j = ∑ i, a i j * x i := by
  have h : (rowMap a).adjoint = rowMap a.conjTranspose := by
    ext1 z
    exact LinearMap.congr_fun (Matrix.toEuclideanLin_conjTranspose_eq_adjoint a).symm z
  simp [h, rowMap_apply]

private def diagonalScale {ι : Type} [Fintype ι] (d : ι → ℝ) (nonzero : ∀ i, d i ≠ 0) :
    Coordinates ι ≃L[ℝ] Coordinates ι :=
  ({ toFun := fun x => WithLp.toLp 2 (fun i => d i * x i)
     invFun := fun x => WithLp.toLp 2 (fun i => x i / d i)
     left_inv := by
       intro x
       apply PiLp.ext
       intro i
       change d i * x i / d i = x i
       field_simp [nonzero i]
     right_inv := by
       intro x
       apply PiLp.ext
       intro i
       change d i * (x i / d i) = x i
       field_simp [nonzero i]
     map_add' := by
       intro x y
       apply PiLp.ext
       intro i
       exact mul_add _ _ _
     map_smul' := by
       intro c x
       apply PiLp.ext
       intro i
       change d i * (c * x i) = c * (d i * x i)
       ring } : Coordinates ι ≃ₗ[ℝ] Coordinates ι).toContinuousLinearEquiv

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The upper triangular factor is the transpose of the unit lower LDLᵀ
factor. The kinetic energy scaling is the square root of its pivots times it. -/
def finiteMetric (upper : Coordinates ι ≃L[ℝ] Coordinates ι)
    (pivots : ι → ℝ) (c : κ → ℝ)
    (pivots_pos : ∀ i, 0 < pivots i) (stiffness_pos : ∀ i, 0 < c i) :
    Metric (Coordinates ι) (Coordinates κ) :=
  ⟨upper.trans (diagonalScale (fun i => Real.sqrt (pivots i)) (fun i => (Real.sqrt_pos.2 (pivots_pos i)).ne')),
    diagonalScale (fun i => Real.sqrt (c i)) (fun i => (Real.sqrt_pos.2 (stiffness_pos i)).ne')⟩

section Metric

variable (upper : Coordinates ι ≃L[ℝ] Coordinates ι) (pivots : ι → ℝ) (c : κ → ℝ)
  (pivots_pos : ∀ i, 0 < pivots i) (stiffness_pos : ∀ i, 0 < c i)

local notation "metric" => finiteMetric upper pivots c pivots_pos stiffness_pos

theorem finiteMetric_height (x : Coordinates κ) (i : κ) :
    (metric).height x i = Real.sqrt (c i) * x i := rfl

theorem finiteMetric_stiffness (x : Coordinates κ) (i : κ) :
    (metric).stiffness x i = c i * x i := by
  have exactC :
      (metric).stiffness x = WithLp.toLp 2 (fun i => c i * x i) := by
    apply ext_inner_left ℝ
    intro v
    rw [Metric.stiffness, ContinuousLinearMap.comp_apply, adjoint_inner_right]
    simp only [ContinuousLinearEquiv.coe_coe, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (Real.sqrt (c j) * x j) * (Real.sqrt (c j) * v j) = (c j * x j) * v j
    rw [show Real.sqrt (c j) * x j * (Real.sqrt (c j) * v j) =
      (Real.sqrt (c j)) ^ 2 * x j * v j by ring, Real.sq_sqrt (stiffness_pos j).le]
  exact congrArg (fun w : Coordinates κ => w i) exactC

/-- The factor identity means that the raw velocity row uses the original
mass, as checked by its quadratic bilinear form. -/
theorem finiteMetric_mass (x v : Coordinates ι) :
    inner ℝ v ((metric).mass x) = ∑ i, pivots i * (upper x i) * (upper v i) := by
  rw [Metric.mass, ContinuousLinearMap.comp_apply, adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (Real.sqrt (pivots i) * upper x i) * (Real.sqrt (pivots i) * upper v i) = _
  rw [show Real.sqrt (pivots i) * upper x i * (Real.sqrt (pivots i) * upper v i) =
    (Real.sqrt (pivots i)) ^ 2 * upper x i * upper v i by ring, Real.sq_sqrt (pivots_pos i).le]

theorem finiteMetric_dual (r y : Coordinates ι)
    (forward : upper.toContinuousLinearMap.adjoint y = r) :
    ‖(metric).dual r‖ ^ 2 = ∑ i, y i ^ 2 / pivots i := by
  have dualValue : (metric).dual r = WithLp.toLp 2 (fun i => y i / Real.sqrt (pivots i)) := by
    apply ext_inner_left ℝ
    intro test
    rw [Metric.dual, adjoint_inner_right, ← forward, adjoint_inner_right]
    have equiv (i : ι) : upper ((metric).velocity.symm test) i = test i / Real.sqrt (pivots i) := by
      have atIndex := congrArg (fun v : Coordinates ι => v i) ((metric).velocity.apply_symm_apply test)
      change Real.sqrt (pivots i) * upper ((metric).velocity.symm test) i = test i at atIndex
      apply (eq_div_iff (Real.sqrt_pos.2 (pivots_pos i)).ne').2
      simpa only [mul_comm (upper ((metric).velocity.symm test) i)] using atIndex
    simp only [ContinuousLinearEquiv.coe_coe, PiLp.inner_apply, equiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    change y i * (test i / Real.sqrt (pivots i)) = (y i / Real.sqrt (pivots i)) * test i
    ring
  rw [dualValue, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖y i / Real.sqrt (pivots i)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (pivots_pos i).le]

theorem finiteMetric_primal (r : Coordinates κ) :
    ‖(metric).height r‖ ^ 2 = ∑ i, c i * (r i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finiteMetric_height, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (stiffness_pos i).le]

end Metric

theorem viscous_factor_nonnegative (U K : Coordinates ι →L[ℝ] Coordinates ι) (d : ι → ℝ)
    (pivots : ∀ i, 0 ≤ d i)
    (factor : ∀ x, K x = U.adjoint (WithLp.toLp 2 (fun i => d i * U x i))) (x : Coordinates ι) :
    0 ≤ inner ℝ x (K x) := by
  rw [factor, adjoint_inner_right]
  simp only [PiLp.inner_apply]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ d i * (U x i) * (U x i)
  rw [mul_assoc, ← pow_two]
  exact mul_nonneg (pivots i) (sq_nonneg _)

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
