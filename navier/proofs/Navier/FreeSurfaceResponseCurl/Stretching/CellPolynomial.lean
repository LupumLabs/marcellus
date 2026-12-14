import Navier.FreeSurfaceResponseCurl.VolumeGram

/-! Exact integration of a signed rational polynomial in unit depth and time.
The outer variable is depth and its coefficients are polynomials in time. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial

open Polynomial
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def timeValueRingHom (theta : ℝ) : Polynomial ℚ →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℚ ℝ) theta

def timeValue (p : Polynomial ℚ) (theta : ℝ) : ℝ :=
  timeValueRingHom theta p

def evalRingHom (r theta : ℝ) : Polynomial (Polynomial ℚ) →+* ℝ :=
  Polynomial.eval₂RingHom (timeValueRingHom theta) r

def eval (p : Polynomial (Polynomial ℚ)) (r theta : ℝ) : ℝ :=
  evalRingHom r theta p

def depthAt (p : Polynomial (Polynomial ℚ)) (r : ℚ) : Polynomial ℚ :=
  p.eval (C r)

theorem depthAt_value (p : Polynomial (Polynomial ℚ)) (r : ℚ) (theta : ℝ) :
    timeValue (depthAt p r) theta = eval p (r : ℝ) theta := by
  change timeValueRingHom theta (p.eval (C r)) = p.eval₂ (timeValueRingHom theta) (r : ℝ)
  rw [← eval₂_at_apply]
  simp [timeValueRingHom]

/-- Take the unit-interval moment of each depth monomial and retain time. -/
def depthMoment (p : Polynomial (Polynomial ℚ)) : Polynomial ℚ :=
  p.sum fun k c => C ((k + 1 : ℚ)⁻¹) * c

/-- The signed mean on the unit interval, computed from monomial moments. -/
def timeMean (p : Polynomial ℚ) : ℚ :=
  p.sum fun k c => c / (k + 1 : ℚ)

theorem depthAt_coeff_eq (p : Polynomial (Polynomial ℚ)) {n : ℕ} (hp : p.natDegree ≤ n)
    (r : ℚ) (j : ℕ) :
    (depthAt p r).coeff j = ∑ k : Fin (n + 1), (p.coeff k.val).coeff j * r ^ k.val := by
  simp only [depthAt, eval_eq_sum, coeff_sum, ← map_pow, coeff_mul_C]
  rw [p.sum_over_range' (fun _ => by simp) (n + 1) (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range]

theorem depthMoment_coeff_eq (p : Polynomial (Polynomial ℚ)) {n : ℕ} (hp : p.natDegree ≤ n)
    (j : ℕ) :
    (depthMoment p).coeff j =
      ∑ k : Fin (n + 1), (p.coeff k.val).coeff j / (k.val + 1 : ℚ) := by
  simp only [depthMoment, coeff_sum, coeff_C_mul]
  rw [p.sum_over_range' (fun _ => by simp) (n + 1) (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv, mul_comm]

theorem timeMean_eq_coefficients (p : Polynomial ℚ) {n : ℕ} (hp : p.natDegree ≤ n) :
    timeMean p = ∑ k : Fin (n + 1), p.coeff k.val / (k.val + 1 : ℚ) := by
  rw [timeMean, p.sum_over_range' (fun _ => by simp) (n + 1) (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range]

theorem timeValue_continuous (p : Polynomial ℚ) : Continuous (timeValue p) := by
  change Continuous (fun theta : ℝ => p.eval₂ (algebraMap ℚ ℝ) theta)
  simp_rw [eval₂_eq_eval_map]
  exact (p.map (algebraMap ℚ ℝ)).continuous

private theorem integral_eval₂ {R : Type*} [Semiring R] (p : Polynomial R) (f : R →+* ℝ) :
    (∫ x in (0 : ℝ)..1, p.eval₂ f x) = p.sum fun k c => f c / (k + 1 : ℝ) := by
  simp_rw [eval₂_eq_sum, sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv, zero_pow (Nat.succ_ne_zero _)]
  · intro k _
    exact ((continuous_id.pow k).const_mul _).intervalIntegrable _ _

theorem depthMoment_value (p : Polynomial (Polynomial ℚ)) (theta : ℝ) :
    timeValue (depthMoment p) theta = ∫ r in (0 : ℝ)..1, eval p r theta := by
  change timeValueRingHom theta (depthMoment p) = ∫ r in (0 : ℝ)..1, p.eval₂ (timeValueRingHom theta) r
  rw [integral_eval₂]
  simp only [depthMoment, sum_def, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show timeValueRingHom theta (C ((k + 1 : ℚ)⁻¹)) = ((k + 1 : ℚ)⁻¹ : ℝ) by
    change (C ((k + 1 : ℚ)⁻¹)).eval₂ (algebraMap ℚ ℝ) theta = _
    simp]
  simp [div_eq_mul_inv, mul_comm]

theorem timeMean_eq_integral (p : Polynomial ℚ) :
    (timeMean p : ℝ) = ∫ theta in (0 : ℝ)..1, timeValue p theta := by
  change (timeMean p : ℝ) = ∫ theta in (0 : ℝ)..1, p.eval₂ (algebraMap ℚ ℝ) theta
  rw [integral_eval₂]
  simp [timeMean, sum_def]

theorem cellMean_eq_integral (p : Polynomial (Polynomial ℚ)) :
    (timeMean (depthMoment p) : ℝ) =
      ∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, eval p r theta := by
  rw [timeMean_eq_integral]
  simp_rw [depthMoment_value]

/-- Bounds on depth degree and on the time degree of every depth coefficient. -/
def HasDegree (p : Polynomial (Polynomial ℚ)) (depth time : ℕ) : Prop :=
  p.natDegree ≤ depth ∧ ∀ k, (p.coeff k).natDegree ≤ time

namespace HasDegree

variable {p q : Polynomial (Polynomial ℚ)} {d t d' t' : ℕ}

theorem mono (hp : HasDegree p d t) (hd : d ≤ d') (ht : t ≤ t') : HasDegree p d' t' :=
  ⟨hp.1.trans hd, fun k => (hp.2 k).trans ht⟩

theorem C {p : Polynomial ℚ} (hp : p.natDegree ≤ t) : HasDegree (Polynomial.C p) 0 t := by
  refine ⟨by simp, fun k => ?_⟩
  cases k <;> simp [hp]

theorem CC (q : ℚ) : HasDegree (Polynomial.C (Polynomial.C q)) 0 0 := C (by simp)

theorem map_C {p : Polynomial ℚ} (hp : p.natDegree ≤ d) :
    HasDegree (p.map (Polynomial.C : ℚ →+* Polynomial ℚ)) d 0 :=
  ⟨natDegree_map_le.trans hp, fun k => by simp⟩

theorem monomial (k : ℕ) {c : Polynomial ℚ} (hc : c.natDegree ≤ t) :
    HasDegree (Polynomial.monomial k c) k t := by
  refine ⟨natDegree_monomial_le _, fun j => ?_⟩
  simp only [coeff_monomial]
  split <;> simp [hc]

theorem add (hp : HasDegree p d t) (hq : HasDegree q d t) : HasDegree (p + q) d t := by
  refine ⟨natDegree_add_le_of_degree_le hp.1 hq.1, fun k => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp.2 k) (hq.2 k)

theorem sub (hp : HasDegree p d t) (hq : HasDegree q d t) : HasDegree (p - q) d t := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun k => ?_⟩
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp.2 k) (hq.2 k))

theorem neg (hp : HasDegree p d t) : HasDegree (-p) d t := by
  simpa only [HasDegree, coeff_neg, natDegree_neg] using hp

theorem mul (hp : HasDegree p d t) (hq : HasDegree q d' t') : HasDegree (p * q) (d + d') (t + t') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun ij _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp.2 ij.1) (hq.2 ij.2))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ))
    (hf : ∀ i ∈ s, HasDegree (f i) d t) : HasDegree (∑ i ∈ s, f i) d t := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => (hf i hi).2 k

theorem derivative (hp : HasDegree p d t) : HasDegree p.derivative d t := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hp.1), fun k => ?_⟩
  rw [coeff_derivative]
  have constant : (↑k + 1 : Polynomial ℚ).natDegree ≤ 0 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (hp.2 (k + 1)) constant)

theorem depthAt (hp : HasDegree p d t) (r : ℚ) : (CellPolynomial.depthAt p r).natDegree ≤ t := by
  rw [CellPolynomial.depthAt, eval_eq_sum, sum_def]
  apply natDegree_sum_le_of_forall_le
  intro k _
  rw [← map_pow, mul_comm, ← smul_eq_C_mul]
  exact (natDegree_smul_le _ _).trans (hp.2 k)

theorem depthMoment (hp : HasDegree p d t) : (CellPolynomial.depthMoment p).natDegree ≤ t := by
  rw [CellPolynomial.depthMoment, sum_def]
  apply natDegree_sum_le_of_forall_le
  intro k _
  rw [← smul_eq_C_mul]
  exact (natDegree_smul_le _ _).trans (hp.2 k)

end HasDegree

/-- Integrating the normalized depth coordinate gives the physical integral per unit depth. -/
theorem normalizedDepthIntegral_eq_physical (f : ℝ → ℝ) {depth : ℝ} (hdepth : 0 < depth) :
    (∫ r in (0 : ℝ)..1, f (depth * r - depth)) =
      depth⁻¹ * ∫ z in -depth..(0 : ℝ), f z := by
  have changeDepth :
      depth * (∫ r in (0 : ℝ)..1, f (depth * r - depth)) = ∫ z in -depth..(0 : ℝ), f z := by
    simpa only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, add_neg_cancel,
      sub_eq_add_neg, add_comm (-depth)] using
      intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f depth (-depth)
  rw [← changeDepth, ← mul_assoc, inv_mul_cancel₀ hdepth.ne', one_mul]

/-- This signed change of variables uses physical seconds and metres. The depth
and duration factors cancel the Jacobians of the two affine charts. -/
theorem normalizedCellIntegral_eq_physical (f : ℝ → ℝ → ℝ) (start : ℝ) {duration depth : ℝ}
    (hduration : 0 < duration) (hdepth : 0 < depth) :
    (∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (start + duration * theta) (depth * r - depth)) =
      (duration * depth)⁻¹ * ∫ seconds in start..start + duration, ∫ z in -depth..(0 : ℝ), f seconds z := by
  have changeTime :
      duration * (∫ theta in (0 : ℝ)..1, ∫ z in -depth..(0 : ℝ), f (start + duration * theta) z) =
        ∫ seconds in start..start + duration, ∫ z in -depth..(0 : ℝ), f seconds z := by
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
      intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (fun seconds => ∫ z in -depth..(0 : ℝ), f seconds z) duration start
  simp_rw [normalizedDepthIntegral_eq_physical _ hdepth, intervalIntegral.integral_const_mul]
  rw [← changeTime, mul_inv, mul_comm duration⁻¹ depth⁻¹, mul_assoc depth⁻¹,
    ← mul_assoc duration⁻¹ duration, inv_mul_cancel₀ hduration.ne', one_mul]

end
end Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial
