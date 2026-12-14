import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Source

/-! Exact support and factored spatial operands for a quadrature node. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (pair rational)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

theorem heightTime_degree (c : Trajectory) : (heightTime c).natDegree ≤ c.temporalDegree :=
  timeBand_degree _ fun j hj m ph => c.heightCoefficient_zero m ph j hj

theorem slopeTime_degree (c : Trajectory) (a : Fin 2) : (slopeTime c a).natDegree ≤ c.temporalDegree := by
  apply timeBand_degree
  intro j hj m ph
  fin_cases ph <;> simp [slopePhase, fun i => c.heightCoefficient_zero m i j hj, Stretching.quarterTurn]

theorem depthTime_degree (c : Trajectory) : (depthTime c).natDegree ≤ c.temporalDegree :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (heightTime_degree c))

theorem loadTime_degree (c : Trajectory) (a : Fin 3) : (loadTime c a).natDegree ≤ 1 :=
  timeBand_degree _ fun j hj _ _ => by omega

theorem slopeSquareTime_degree (c : Trajectory) :
    (slopeSquareTime c).natDegree ≤ 2 * c.temporalDegree :=
  natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 (slopeTime_degree c 0))
    (natDegree_pow_le_of_le 2 (slopeTime_degree c 1))

theorem areaTime_degree (q : TimeSpectrum) : (areaTime q).natDegree ≤ 3 * q.natDegree := by
  unfold areaTime
  apply natDegree_add_le_of_degree_le
  · have h₁ : (1 + C (rational (1 / 2)) * q).natDegree ≤ q.natDegree :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_le _ _)
    have h₂ : (C (rational (1 / 8)) * q ^ 2).natDegree ≤ 2 * q.natDegree :=
      (natDegree_C_mul_le _ _).trans natDegree_pow_le
    exact (natDegree_sub_le_of_le h₁ h₂).trans (max_le (by omega) (by omega))
  · exact (natDegree_C_mul_le _ _).trans natDegree_pow_le

theorem graphLoadTime_degree (c : Trajectory) {k : BasisIndex} (active : c.active k) :
    (graphLoadTime c k).natDegree ≤ 1 + (c.depthDegree + 6) * c.temporalDegree := by
  have area : (areaTime (slopeSquareTime c)).natDegree ≤ 6 * c.temporalDegree := by
    apply (areaTime_degree _).trans
    change 3 * (slopeSquareTime c).natDegree ≤ (3 * 2) * c.temporalDegree
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (slopeSquareTime_degree c)
  have load : (∑ a, loadTime c a * basisGraphTime c k a).natDegree ≤ 1 + c.depthDegree * c.temporalDegree := by
    apply natDegree_sum_le_of_forall_le
    intro a _
    apply natDegree_mul_le_of_le (loadTime_degree c a)
    exact (natDegree_eval₂_C_le _ _).trans (Nat.mul_le_mul (basisDepth_degree c active a) (depthTime_degree c))
  exact (natDegree_mul_le_of_le area load).trans (by rw [Nat.add_mul]; omega)

theorem lidLoadTime_degree (c : Trajectory) (k : BasisIndex) : (lidLoadTime c k).natDegree ≤ 1 := by
  unfold lidLoadTime
  apply natDegree_sum_le_of_forall_le
  intro a _
  exact (natDegree_mul_le_of_le (loadTime_degree c a) (show (basisLidTime c k a).natDegree ≤ 0 by
    simp [basisLidTime])).trans (by simp)

def sampleCoefficient (c : Trajectory) (k : BasisIndex) (m a : Fin 3) (ph : Fin 2) (d : ℕ) : ℚ :=
  (basisModal c k m a ph).coeff d

def sampleDepth (c : Trajectory) (θ : ℚ) (moving : Bool) (d : ℕ) : ExactSpectrum :=
  if moving then (atTime θ (depthTime c)) ^ d else 1

def samplePhase (m : Fin 3) (ph : Fin 2) : ExactSpectrum :=
  pair (responseBand.frequency m).wavevector (fun h => if h = ph then 1 else 0)

def sampleLoad (c : Trajectory) (θ : ℚ) (moving : Bool) (m a : Fin 3) (ph : Fin 2) : ExactSpectrum :=
  ((if moving then atTime θ (areaTime (slopeSquareTime c)) else 1) * atTime θ (loadTime c a)) * samplePhase m ph

def sampleSpectrum (c : Trajectory) (θ : ℚ) (moving : Bool) (k : BasisIndex) : ExactSpectrum :=
  ∑ a : Fin 3, ∑ m : Fin 3, ∑ ph : Fin 2, ∑ d : Fin (c.depthDegree + 1),
    rational (sampleCoefficient c k m a ph d.val) * (sampleDepth c θ moving d.val * sampleLoad c θ moving m a ph)

theorem eval_basisDepth (c : Trajectory) {k : BasisIndex} (active : c.active k)
    (r : ExactSpectrum) (a : Fin 3) :
    (basisDepth c k a).eval r = ∑ m : Fin 3, ∑ ph : Fin 2, ∑ d : Fin (c.depthDegree + 1),
      rational (sampleCoefficient c k m a ph d.val) * r ^ d.val * samplePhase m ph := by
  have expand (m : Fin 3) (ph : Fin 2) :
      (basisModal c k m a ph).eval₂ rational r =
        ∑ d : Fin (c.depthDegree + 1), rational (sampleCoefficient c k m a ph d.val) * r ^ d.val := by
    have degree : (basisModal c k m a ph).natDegree < c.depthDegree + 1 :=
      Nat.lt_succ_of_le (basisModal_degree c active m a ph)
    rw [eval₂_eq_sum_range' rational degree, ← Fin.sum_univ_eq_sum_range]
    rfl
  simp only [basisDepth, GraphKinetic.modePolynomial, eval_finsetSum, eval_add, eval_mul, eval_C, eval_map]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fin.sum_univ_two, expand m 0, expand m 1, Finset.sum_mul, Finset.sum_mul]
  rfl

theorem sample_sum_eq (c : Trajectory) (θ : ℚ) (moving : Bool) {k : BasisIndex} (active : c.active k) :
    sampleSpectrum c θ moving k = atTime θ (if moving then graphLoadTime c k else lidLoadTime c k) := by
  have graph (a : Fin 3) : atTime θ (basisGraphTime c k a) = (basisDepth c k a).eval (atTime θ (depthTime c)) := by
    rw [basisGraphTime, Polynomial.hom_eval₂]
    have h : (atTime θ).comp C = RingHom.id ExactSpectrum := RingHom.ext fun v => Polynomial.eval_C
    rw [h]
    rfl
  have lid (a : Fin 3) : atTime θ (basisLidTime c k a) = (basisDepth c k a).eval 1 := Polynomial.eval_C
  cases moving
  · simp only [sampleSpectrum, Bool.false_eq_true, if_false, sampleDepth, sampleLoad, one_mul,
      lidLoadTime, map_sum, map_mul, lid, eval_basisDepth c active, one_pow, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro ph _
    exact Finset.sum_congr rfl fun d _ => by ring
  · simp only [sampleSpectrum, if_true, sampleDepth, sampleLoad, graphLoadTime, map_sum, map_mul,
      graph, eval_basisDepth c active, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro ph _
    exact Finset.sum_congr rfl fun d _ => by ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
