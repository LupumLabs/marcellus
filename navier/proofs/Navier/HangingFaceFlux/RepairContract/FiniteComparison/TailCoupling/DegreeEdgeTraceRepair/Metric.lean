import Navier.HangingFaceFlux.RepairContract.DyadicProjection.Interval
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Legendre

/-! The positive-coordinate normal on the intact coarse side restricts to two local polynomial
traces. Both fine intervals have physical length one half. The shifted Legendre convention is
`Lₙ(t) = Pₙ(1 - 2t)`, so the lower and upper local coordinates both increase with height. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair

open Polynomial MeasureTheory PhysicalRTk DyadicProjection

noncomputable section

abbrev Halves := ℝ[X] × ℝ[X]
abbrev coarsePair := pairing 0 1

/-- Coherent restriction of one intact coarse polynomial to the two fine intervals. -/
def restrict : ℝ[X] →ₗ[ℝ] Halves where
  toFun p := (lowerHalf p, upperHalf p)
  map_add' p q := by simp [lowerHalf, upperHalf, add_comp]
  map_smul' c p := by simp [lowerHalf, upperHalf, smul_comp]

/-- The physical lengths weight both local unit-interval pairings. -/
def finePair : Halves →ₗ[ℝ] Halves →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (coarsePair.compl₁₂ (LinearMap.fst ..) (LinearMap.fst ..) +
    coarsePair.compl₁₂ (LinearMap.snd ..) (LinearMap.snd ..))

theorem finePair_apply (f g : Halves) : finePair f g =
    (coarsePair f.1 g.1 + coarsePair f.2 g.2) / 2 := by
  change (1 / 2 : ℝ) * (coarsePair f.1 g.1 + coarsePair f.2 g.2) = _
  ring

theorem coarsePair_comm (p q : ℝ[X]) : coarsePair p q = coarsePair q p := by
  change (∫ x in (0 : ℝ)..1, p.eval x * q.eval x) = ∫ x in (0 : ℝ)..1, q.eval x * p.eval x
  simp_rw [mul_comm]

theorem finePair_comm (p q : Halves) : finePair p q = finePair q p := by
  rw [finePair_apply, finePair_apply, coarsePair_comm p.1, coarsePair_comm p.2]

theorem coarsePair_self_nonneg (p : ℝ[X]) : 0 ≤ coarsePair p p :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) fun x => mul_self_nonneg (p.eval x)

/-- Physical isometry, including the mixed pairing for two arbitrary real polynomials. -/
theorem restrict_isometry (p q : ℝ[X]) : finePair (restrict p) (restrict q) = coarsePair p q := by
  let f := fun x : ℝ => p.eval x * q.eval x
  have cv (a : ℝ) : (1/2 : ℝ) * (∫ x in (0 : ℝ)..1, f (a + (1/2) * x)) =
      ∫ x in a..a+1/2, f x := by
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
      intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (1/2) a
  have hl := cv 0
  have hu := cv (1/2)
  norm_num only [zero_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num] at hl hu
  have hjoin := intervalIntegral.integral_add_adjacent_intervals
    ((p.continuous.mul q.continuous).intervalIntegrable (μ := volume) (0 : ℝ) (1/2))
    ((p.continuous.mul q.continuous).intervalIntegrable (μ := volume) (1/2) 1)
  have he (x : ℝ) : (1/2 : ℝ) * (x+1) = 1/2 + (1/2) * x := by ring
  rw [finePair_apply]
  change ((∫ x in (0 : ℝ)..1, (lowerHalf p).eval x * (lowerHalf q).eval x) +
    (∫ x in (0 : ℝ)..1, (upperHalf p).eval x * (upperHalf q).eval x)) / 2 = ∫ x in (0 : ℝ)..1, f x
  simp only [lowerHalf, upperHalf, eval_comp, eval_mul, eval_C, eval_X, eval_add, eval_one, he]
  change ((∫ x in (0 : ℝ)..1, f ((1/2) * x)) + (∫ x in (0 : ℝ)..1, f (1/2 + (1/2) * x))) / 2 = _
  change (∫ x in (0 : ℝ)..1/2, f x) + (∫ x in (1/2 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, f x at hjoin
  linarith

/-- The report's shifted Legendre mode, now with real coefficients. -/
def mode (n : ℕ) : ℝ[X] := (legendre n).map (algebraMap ℚ ℝ)

def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem scale_powers (n : ℕ) : scale n ^ 2 = (1/4 : ℝ)^n ∧ scale n ^ 4 = (1/16 : ℝ)^n := by
  constructor <;> rw [scale, pow_right_comm] <;> norm_num

theorem mode_mass (n : ℕ) : coarsePair (mode n) (mode n) = 1 / (2 * (n : ℝ) + 1) := by
  have h := Navier.Semantics.FreeSurfacePolynomial.integral_eval (legendre n * legendre n)
  rw [shiftedLegendre_norm] at h
  change (∫ x in (0 : ℝ)..1, (mode n).eval x * (mode n).eval x) = _
  simpa [mode] using h

theorem mode_orthogonal (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ n) :
    coarsePair (mode n) q = 0 := by
  rw [degreeLT_eq_span_X_pow] at hq
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    change (∫ x in (0 : ℝ)..1, (mode n).eval x * ((X : ℝ[X]) ^ i).eval x) = 0
    simpa only [mode, eval_pow, eval_X] using shiftedLegendre_orthogonal_real n i (Finset.mem_range.mp hi)
  | zero => exact map_zero _
  | add p q _ _ hp hq => simp [map_add, hp, hq]
  | smul c p _ hp => simp [map_smul, hp]

@[simp] theorem mode_natDegree (n : ℕ) : (mode n).natDegree = n := by
  rw [mode, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, natDegree_legendre]

theorem mode_coeff_self (n : ℕ) : (mode n).coeff n = (mode n).leadingCoeff := by
  simpa only [mode_natDegree] using (coeff_natDegree (p := mode n))

theorem mode_lc_ne (n : ℕ) : (mode n).leadingCoeff ≠ 0 := by
  apply leadingCoeff_ne_zero.mpr
  intro h
  have hm := mode_mass n
  simp only [h, map_zero] at hm
  exact (by positivity : 0 < 1 / (2 * (n : ℝ) + 1)).ne' hm.symm

theorem mode_degreeLE (n : ℕ) : mode n ∈ degreeLE ℝ n :=
  mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (mode_natDegree n).le)

/-- Top Legendre coefficient for traces of degree at most `n`. -/
def topCoefficient (n : ℕ) (p : ℝ[X]) : ℝ := p.coeff n / (mode n).leadingCoeff

/-- The independent crop removes the top Legendre coefficient on one unit interval. -/
def crop (n : ℕ) (p : ℝ[X]) : ℝ[X] := p - topCoefficient n p • mode n

theorem crop_mem (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) : crop n p ∈ degreeLT ℝ n := by
  have hc := (degreeLE ℝ n).sub_mem hp ((degreeLE ℝ n).smul_mem (topCoefficient n p) (mode_degreeLE n))
  apply mem_degreeLT.mpr
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  rcases hm.eq_or_lt with rfl | hm
  · simp only [crop, coeff_sub, coeff_smul, smul_eq_mul, topCoefficient,
      mode_coeff_self]
    rw [div_mul_cancel₀ _ (mode_lc_ne n), sub_self]
  · exact (degree_le_iff_coeff_zero _ _).mp (mem_degreeLE.mp hc) m (WithBot.coe_lt_coe.mpr hm)

private theorem lower_degree (p : ℝ[X]) : (lowerHalf p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp, lowerHalf]
  · have hl : lowerHalf p ≠ 0 := by
      intro h
      apply hp
      calc p = coarseFromLower (lowerHalf p) := (coarseFromLower_lowerHalf p).symm
           _ = coarseFromLower 0 := congrArg coarseFromLower h
           _ = 0 := by simp [coarseFromLower]
    rw [degree_eq_natDegree hl, degree_lowerHalf, ← degree_eq_natDegree hp]

theorem restrict_mem_low {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ n) :
    (restrict p).1 ∈ degreeLT ℝ n ∧ (restrict p).2 ∈ degreeLT ℝ n := by
  change lowerHalf p ∈ _ ∧ upperHalf p ∈ _
  simpa only [mem_degreeLT, upperHalf_eq_translate, degree_taylor, lower_degree, and_self]
    using mem_degreeLT.mp hp

theorem restrict_mem_degree {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    (restrict p).1 ∈ degreeLE ℝ n ∧ (restrict p).2 ∈ degreeLE ℝ n := by
  change lowerHalf p ∈ _ ∧ upperHalf p ∈ _
  simpa only [mem_degreeLE, upperHalf_eq_translate, degree_taylor, lower_degree, and_self]
    using mem_degreeLE.mp hp

/-- The highest local Legendre coefficient on both actual intervals is `2⁻ⁿ` times the
coarse coefficient. Translation on the upper half preserves the leading term. -/
theorem restrict_top (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    topCoefficient n (restrict p).1 = scale n * topCoefficient n p ∧
    topCoefficient n (restrict p).2 = scale n * topCoefficient n p := by
  have hcap := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp)
  change topCoefficient n (lowerHalf p) = _ ∧ topCoefficient n (upperHalf p) = _
  have hl : (lowerHalf p).coeff n = p.coeff n * scale n := by
    rcases hcap.eq_or_lt with h | h
    · have hdeg : (C (1/2 : ℝ) * X).natDegree = 1 := by simp
      have hcoeff := coeff_comp_degree_mul_degree (p := p) (q := C (1/2 : ℝ) * X) (by rw [hdeg]; decide)
      have hlc : (C (1/2 : ℝ) * X).leadingCoeff = 1/2 := by simp
      rw [hdeg, mul_one, hlc] at hcoeff
      rw [← h]
      exact hcoeff
    · simp [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (show (lowerHalf p).natDegree < n by simpa using h)]
  have hu : (upperHalf p).coeff n = (lowerHalf p).coeff n := by
    rcases hcap.eq_or_lt with h | h
    · rw [upperHalf_eq_translate, ← h, ← degree_lowerHalf p, coeff_taylor_natDegree, coeff_natDegree]
    · simp [upperHalf_eq_translate, coeff_eq_zero_of_natDegree_lt (show (lowerHalf p).natDegree < n by simpa using h),
        coeff_eq_zero_of_natDegree_lt (show (taylor 1 (lowerHalf p)).natDegree < n by simpa using h)]
  rw [topCoefficient, topCoefficient, topCoefficient, hu, hl]
  constructor <;> ring

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
