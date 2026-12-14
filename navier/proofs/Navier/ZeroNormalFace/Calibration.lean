import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral comparison and its equality condition on absolutely continuous paths. -/

open Filter MeasureTheory Set

namespace Navier.ZeroNormalFace

theorem integral_eq_endpoints_of_ae_hasDerivAt {f d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt f (d t) t) :
    (∫ t in a..b, d t) = f b - f a := by
  rw [← hf.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  exact hd.mono fun _ ht ↦ ht.deriv.symm

theorem endpoint_le_of_ae_deriv_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv f t ≤ 0) : f b ≤ f a := by
  have h : 0 ≤ ∫ t in a..b, -(deriv f t) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hd.mono fun _ ht ↦ neg_nonneg.mpr ht
  rw [intervalIntegral.integral_neg, hf.integral_deriv_eq_sub] at h
  linarith

theorem ac_inv_of_pos_lower_bound {f : ℝ → ℝ} {a b lower : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hLower : 0 < lower)
    (bounded : ∀ t ∈ uIcc a b, lower ≤ f t) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t)⁻¹) a b := by
  let K : ℝ := (lower * lower)⁻¹
  have hK : 0 < K := inv_pos.mpr (mul_pos hLower hLower)
  have dist_inv (s t : ℝ) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist (f s)⁻¹ (f t)⁻¹ ≤ K * dist (f s) (f t) := by
    have hsPos := hLower.trans_le (bounded s hs)
    have htPos := hLower.trans_le (bounded t ht)
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hsPos.ne' htPos.ne', abs_div,
      abs_of_pos (mul_pos hsPos htPos), abs_sub_comm (f t) (f s)]
    calc
      |f s - f t| / (f s * f t) ≤ |f s - f t| / (lower * lower) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hLower hLower)
          (mul_le_mul (bounded s hs) (bounded t ht) hLower.le hsPos.le)
      _ = K * |f s - f t| := by rw [div_eq_mul_inv, mul_comm]
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, bound⟩ := hf (ε / K) (div_pos hε hK)
  refine ⟨δ, hδ, fun E hE hsmall ↦ ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact dist_inv _ _ (hE.1 i hi).1 (hE.1 i hi).2
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
      rw [Finset.mul_sum]
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (bound E hE hsmall) hK
    _ = ε := by field_simp

/-- Integrating a constant rate minus a square gives a sharp bound. At equality the
continuous defect vanishes at every point of the interval, including both endpoints. -/
theorem linear_rate_sub_sq_calibration {energy defect : ℝ → ℝ} {a b rate c : ℝ}
    (hab : a < b) (hc : 0 < c) (ac : AbsolutelyContinuousOnInterval energy a b)
    (continuous : ContinuousOn defect (Icc a b))
    (derivative : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt energy (rate - c * defect t ^ 2) t) :
    energy b - energy a ≤ rate * (b - a) ∧
      (energy b - energy a = rate * (b - a) ↔ ∀ t ∈ Icc a b, defect t = 0) := by
  have sqContinuous : ContinuousOn (fun t ↦ c * defect t ^ 2) (Icc a b) :=
    continuousOn_const.mul (continuous.pow 2)
  have ident := integral_eq_endpoints_of_ae_hasDerivAt hab.le ac derivative
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (sqContinuous.intervalIntegrable_of_Icc hab.le), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a) rate] at ident
  have sqNonnegative (t : ℝ) : 0 ≤ c * defect t ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have nonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le sqNonnegative
  refine ⟨by linarith, ⟨?_, ?_⟩⟩
  · intro eq t ht
    by_contra hne
    have positive : 0 < ∫ s in a..b, c * defect s ^ 2 := by
      have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b)) sqContinuous
        (fun _ _ ↦ sqNonnegative _) ⟨t, ht, mul_pos hc (sq_pos_of_ne_zero hne)⟩
      simpa only [intervalIntegral.integral_zero] using strict
    linarith
  · intro allZero
    have intZero : (∫ t in a..b, c * defect t ^ 2) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      simp [allZero t ht]
    linarith

end Navier.ZeroNormalFace
