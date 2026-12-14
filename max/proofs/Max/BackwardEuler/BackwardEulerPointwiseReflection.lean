import Max.BackwardEuler.BackwardEulerCoupledWindows
import Max.BackwardEuler.BackwardEulerPointwiseMixture

/-! # Pointwise rows for the reflected Euler pair -/

namespace Max.BackwardEulerCoupled

open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

/-- All centered mixed-moment rows for the Householder pair at unit Euler steps.
The components of `x` are in the first spectral basis. -/
def reflectedMomentRows {K : Type*} [Fintype K] (w u v : K → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, ∑ i : Fin 3, reflection j i * x i *
    (moment w u v i.val j.val - unitMoment i.val * unitMoment j.val) = 0

private theorem first_eigen_one (i : Fin 3) :
    firstGenerator.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ((1 : ℝ) * (i.val : ℝ)) • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simpa only [one_mul] using firstGenerator_eigen i

private theorem reflected_eigen_one (j : Fin 3) :
    secondGenerator.toEuclideanLin (reflectedBasis j) = ((1 : ℝ) * (j.val : ℝ)) • reflectedBasis j := by
  simpa only [one_mul] using reflected_eigen j

private theorem reflected_stateRowResidual (x : Fin 3 → ℝ) (u v : ℝ) (j : Fin 3) :
    stateRowResidual (EuclideanSpace.basisFun (Fin 3) ℝ) reflectedBasis Fin.val Fin.val
      1 (1, 1) (WithLp.toLp 2 x) u v j =
    coordinateRowResidual reflection x Fin.val Fin.val 1 (1, 1) u v j := by
  simp only [stateRowResidual, reflected_overlap, EuclideanSpace.basisFun_inner]

/-- With normalized weights, summing the centered atom rows is the same as
evaluating the centered moment rows of the single joint law. -/
theorem reflectedMomentRows_iff {K : Type*} [Fintype K] (x : Fin 3 → ℝ) (w u v : K → ℝ)
    (mass : ∑ k, w k = 1) : reflectedMomentRows w u v x ↔
      ∀ j, ∑ k, w k * coordinateRowResidual reflection x Fin.val Fin.val 1 (1, 1) (u k) (v k) j = 0 := by
  have row (j : Fin 3) :
      (∑ k, w k * coordinateRowResidual reflection x Fin.val Fin.val 1 (1, 1) (u k) (v k) j) =
      ∑ i : Fin 3, reflection j i * x i *
        (moment w u v i.val j.val - unitMoment i.val * unitMoment j.val) := by
    simp only [coordinateRowResidual, NNReal.coe_one, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have centered :
        (∑ k, w k * (u k ^ i.val * v k ^ j.val - unitMoment i.val * unitMoment j.val)) =
          moment w u v i.val j.val - unitMoment i.val * unitMoment j.val := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul, moment]
    rw [← centered, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold unitMoment
    ring
  simp only [reflectedMomentRows, row]

/-- All reflected moment rows characterize reproduction of this physical Euler endpoint. -/
theorem reflected_pointwise_mixture_iff_rows {K : Type*} [Fintype K] (x : Fin 3 → ℝ) (w : K → ℝ)
    (t : K → ℝ≥0 × ℝ≥0) (mass : ∑ k, w k = 1) :
    (∑ k, w k • exactPair firstGenerator secondGenerator (t k) (WithLp.toLp 2 x)) =
      unitEulerPair firstGenerator secondGenerator (WithLp.toLp 2 x) ↔
    reflectedMomentRows w (fun k => decay (t k).1) (fun k => decay (t k).2) x := by
  rw [reflectedMomentRows_iff x _ _ _ mass]
  simpa only [unitEulerPair, reflected_stateRowResidual, scaledDecay, decay, mul_one] using
    pointwise_mixture_iff_rowResidual firstGenerator_psd secondGenerator_psd
      (EuclideanSpace.basisFun (Fin 3) ℝ) reflectedBasis Fin.val Fin.val (β := 1) (by norm_num)
      first_eigen_one reflected_eigen_one (1, 1) (WithLp.toLp 2 x) w t mass

/-- A submitted normalized law with verified coordinate rows and product cutoff
reproduces the reflected Euler endpoint at the given total deadline. -/
theorem reflected_euler_mem_pointwiseTimeHull_of_rows {K : Type*} [Fintype K]
    (x : Fin 3 → ℝ) (w u v : K → ℝ) (hu : ∀ k, u k ∈ Set.Ioc 0 1) (hv : ∀ k, v k ∈ Set.Ioc 0 1)
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1) {q : ℝ} (hq : 0 < q)
    (support : ∀ k, 0 < w k → q ≤ u k * v k)
    (rows : ∀ j, ∑ k, w k *
      coordinateRowResidual reflection x Fin.val Fin.val 1 (1, 1) (u k) (v k) j = 0) :
    unitEulerPair firstGenerator secondGenerator (WithLp.toLp 2 x) ∈
      pointwiseTimeHull firstGenerator secondGenerator (WithLp.toLp 2 x) (-Real.log q) := by
  simpa only [unitEulerPair, div_one] using
    eulerPair_mem_pointwiseTimeHull_of_rowResidual firstGenerator_psd secondGenerator_psd
      (EuclideanSpace.basisFun (Fin 3) ℝ) reflectedBasis Fin.val Fin.val (β := 1) (by norm_num)
      first_eigen_one reflected_eigen_one (1, 1) (WithLp.toLp 2 x) w u v hu hv hw mass hq support
      (by simpa only [reflected_stateRowResidual] using rows)

/-- info: 'Max.BackwardEulerCoupled.reflected_pointwise_mixture_iff_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_pointwise_mixture_iff_rows

/-- info: 'Max.BackwardEulerCoupled.reflected_euler_mem_pointwiseTimeHull_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_euler_mem_pointwiseTimeHull_of_rows

end

end Max.BackwardEulerCoupled
