import Max.Hypotheses.Electrostatics.KernelCircleMoments

/-! # Circular Poisson moments satisfy the shape equations

An exact angular derivative yields the recurrence. At negative heights,
subtracting a constant weight from the first cosine moment preserves its
average and makes the integrand nonnegative.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Interval

variable {r c t : ℝ}

private def amplitude (r c t : ℝ) :=
  2*r*(Real.sqrt (1-c^2)*Real.sqrt (1-t^2))

private theorem amplitude_sq (r : ℝ) (hc : c ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    Shape.D (1+r^2) (2*r) c t = (1+r^2-2*r*c*t)^2 - amplitude r c t ^ 2 := by
  unfold amplitude Shape.D
  rw [mul_pow (2*r) (_ * _), mul_pow (Real.sqrt _) (Real.sqrt _),
    Real.sq_sqrt (by nlinarith [hc.1, hc.2] : 0 ≤ 1-c^2),
    Real.sq_sqrt (by nlinarith [ht.1, ht.2] : 0 ≤ 1-t^2)]
  ring

private theorem angular_algebra (a b x y z : ℝ) (h : y^2 + x^2 = 1) :
    2*b*(x*((a-b*x)*z) + y*(-((2:ℝ)+1)*(b*y)/2*z)) =
      3*(a^2-b^2)*z - 4*a*((a-b*x)*z) + (a-b*x)*((a-b*x)*z) := by
  linear_combination -3*b^2*z*h

private theorem deriv_angular (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x => 2*amplitude r c t*(Real.sin x*ray 3 r c t x))
      (3*Shape.D (1+r^2) (2*r) c t * ray 5 r c t φ -
        4*(1+r^2-2*r*c*t)*ray 3 r c t φ + ray 1 r c t φ) φ := by
  have hd : HasDerivAt (radicand r c t) (amplitude r c t*Real.sin φ) φ := by
    have h := ((Real.hasDerivAt_cos φ).const_mul
      (Real.sqrt (1-c^2)*Real.sqrt (1-t^2))).const_add (c*t)
    apply ((h.const_mul (2*r)).const_sub (1+r^2)).congr_deriv
    unfold amplitude
    ring
  have h₃ : HasDerivAt (ray 3 r c t)
      (-((2:ℝ)+1)*(amplitude r c t*Real.sin φ)/2*ray 5 r c t φ) φ := by
    simpa only [Nat.cast_ofNat] using! deriv_ray_aux 2 r hd (radicand_pos hr hr' hc ht φ)
  apply (((Real.hasDerivAt_sin φ).fun_mul h₃).const_mul (2*amplitude r c t)).congr_deriv
  have h : radicand r c t φ = 1+r^2-2*r*c*t - amplitude r c t*Real.cos φ := by
    unfold radicand dot amplitude
    ring
  rw [amplitude_sq r hc ht, ray_step 1 hr hr' hc ht φ]
  rw [show (1+2:ℕ) = 3 from rfl, ray_step 3 hr hr' hc ht φ, h]
  exact angular_algebra _ _ _ _ _ (Real.sin_sq_add_cos_sq φ)

theorem recurrence (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    3*Shape.D (1+r^2) (2*r) c t*K r c t =
      4*(1+r^2-2*r*c*t)*profile r c t - J r c t := by
  have hi (a : ℝ) (n : ℕ) :
      IntervalIntegrable (fun φ => a * ray n r c t φ) volume 0 (2*Real.pi) :=
    (continuous_const.mul (ray_cont n hr hr' hc ht)).intervalIntegrable _ _
  have h₁ := (ray_cont 1 hr hr' hc ht).intervalIntegrable (μ := volume) (0:ℝ) (2*Real.pi)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ => deriv_angular hr hr' hc ht φ)
    (((hi _ 5).sub (hi _ 3)).add h₁)
  simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, mul_zero, sub_zero] at h
  rw [intervalIntegral.integral_add ((hi _ 5).sub (hi _ 3)) h₁,
    intervalIntegral.integral_sub (hi _ 5) (hi _ 3), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change 3*Shape.D (1+r^2) (2*r) c t * moment 5 r c t =
    4*(1+r^2-2*r*c*t)*moment 3 r c t - moment 1 r c t
  unfold moment average
  linear_combination h / (2*Real.pi)

private theorem slope_formula (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    slope 3 r c t φ = 3*r/(1-t^2) * ((c-t*dot c t φ) * ray 5 r c t φ) := by
  unfold slope
  rw [ray_step 3 hr hr' hc ht φ]
  unfold radicand
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem increasing_weight (hr : 0 < r) (hr' : r < 1) :
    MonotoneOn (fun s : ℝ => (1-r^2) / (Real.sqrt (1+r^2-2*r*s))^5) (Iic 1) := by
  intro x _ y hy hxy
  exact div_le_div_of_nonneg_left (by nlinarith)
    (pow_pos (Real.sqrt_pos.2 (denom_pos hr hr' hy)) _)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (by positivity)) _)) _)

/-- A multiple of cosine bounds the slope from below. For negative heights
use the weight at the mean dot product, so the two deviations have like sign. -/
private theorem slope_lower (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (htc : t ≤ c) :
    ∃ L : ℝ, ∀ φ, L*Real.cos φ ≤ slope 3 r c t φ := by
  have hc' : c ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hc.1], hc.2.le⟩
  have ht' := Ioo_subset_Icc_self ht
  have hw := interior_pos ht
  have hp : 0 < 3*r/(1-t^2) := by positivity
  rcases le_or_gt 0 t with ht₀ | ht₀
  · refine ⟨0, fun φ => ?_⟩
    rw [zero_mul, slope_formula hr hr' hc' ht' φ]
    exact mul_nonneg hp.le (mul_nonneg (sub_nonneg.2
      ((mul_le_of_le_one_right ht₀ (dot_mem hc' ht' φ).2).trans htc))
      (ray_pos 5 hr hr' hc' ht' φ).le)
  let w := fun s : ℝ => (1-r^2) / (Real.sqrt (1+r^2-2*r*s))^5
  have hm : MonotoneOn w (Iic 1) := increasing_weight hr hr'
  have hct : c*t ∈ Iic (1:ℝ) :=
    (mul_nonpos_of_nonneg_of_nonpos hc.1.le ht₀.le).trans zero_le_one
  refine ⟨3*r/(1-t^2)*(-t)*(Real.sqrt (1-c^2)*Real.sqrt (1-t^2))*w (c*t), fun φ => ?_⟩
  have hs : dot c t φ ∈ Iic (1:ℝ) := (dot_mem hc' ht' φ).2
  have hcov : 0 ≤ (dot c t φ - c*t)*(w (dot c t φ) - w (c*t)) := by
    rcases le_total (c*t) (dot c t φ) with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hm hct hs h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hm hs hct h))
  have hpw : 0 < w (dot c t φ) := ray_pos 5 hr hr' hc' ht' φ
  rw [slope_formula hr hr' hc' ht' φ]
  calc
    _ = 3*r/(1-t^2) * (-t * (dot c t φ - c*t) * w (c*t)) := by unfold dot; ring
    _ ≤ 3*r/(1-t^2) * ((c-t*dot c t φ) * w (dot c t φ)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hz := add_nonneg (mul_nonneg (mul_nonneg hc.1.le hw.le) hpw.le)
        (mul_nonneg (neg_nonneg.2 ht₀.le) hcov)
      linarith only [hz]
    _ = _ := rfl

theorem profile_increasing (hr : 0 < r) (hr' : r < 1) (hc : 0 < c) (hc' : c < 1)
    (ht : t ∈ Ioc (-1:ℝ) c) : 0 < deriv (profile r c) t := by
  have hc₁ : c ∈ Icc (-1:ℝ) 1 := ⟨by linarith, hc'.le⟩
  have ht₁ : t ∈ Ioo (-1:ℝ) 1 := ⟨ht.1, ht.2.trans_lt hc'⟩
  have ht₂ := Ioo_subset_Icc_self ht₁
  obtain ⟨L, hL⟩ := slope_lower hr hr' ⟨hc,hc'⟩ ht₁ ht.2
  have hcos : (∫ φ in (0:ℝ)..2*Real.pi, L*Real.cos φ) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => Real.hasDerivAt_sin φ)
        (Real.continuous_cos.intervalIntegrable _ _), Real.sin_two_pi, Real.sin_zero]
    ring
  change 0 < deriv (moment (2+1) r c) t
  rw [(hasDerivAt_average 2 hr hr' hc₁ ht₁).deriv]
  apply div_pos _ (by positivity : 0 < 2*Real.pi)
  apply hcos.symm.trans_lt
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun φ => L*Real.cos φ) (g := slope 3 r c t) (a := 0) (b := 2*Real.pi)
    (by positivity) (continuous_const.mul Real.continuous_cos).continuousOn
    (slope_cont _ hr hr' hc₁ ht₁).continuousOn (fun φ _ => hL φ)
    ⟨Real.pi/2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [Real.cos_pi_div_two, mul_zero, slope_formula hr hr' hc₁ ht₂]
  have hw := interior_pos ht₁
  refine mul_pos (by positivity) (mul_pos ?_ (ray_pos 5 hr hr' hc₁ ht₂ _))
  unfold dot
  rw [Real.cos_pi_div_two]
  nlinarith [mul_pos hc hw]

theorem profile_pos (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < profile r c t := by
  have hp := ray_pos 3 hr hr' hc ht
  exact div_pos (intervalIntegral.integral_pos (f := ray 3 r c t)
    (a := 0) (b := 2*Real.pi) (by positivity) (ray_cont 3 hr hr' hc ht).continuousOn
    (fun φ _ => (hp φ).le) ⟨0, ⟨le_rfl, by positivity⟩, hp 0⟩) (by positivity)

theorem pole (hr : 0 < r) (hr' : r < 1) (hc : c ∈ Icc (-1:ℝ) 1) :
    J r c 1 = (1+r^2-2*r*c)*profile r c 1 := by
  have h : ray 1 r c 1 = fun φ => (1+r^2-2*r*c)*ray 3 r c 1 φ := by
    funext φ
    rw [ray_step 1 hr hr' hc (show (1:ℝ) ∈ Icc (-1) 1 by simp) φ]
    simp [radicand, dot]
  change average (ray 1 r c 1) = (1+r^2-2*r*c)*average (ray 3 r c 1)
  unfold average
  rw [h, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- The actual Poisson profile and its two companion averages satisfy
the complete system used in the strict superlevel argument. -/
theorem circleEquations (hr : 0 < r) (hr' : r < 1) (hc : 0 < c) (hc' : c < 1) :
    Shape.CircleEquations (1+r^2) (2*r) c (profile r c) (J r c) (K r c) := by
  have hc₁ : c ∈ Icc (-1:ℝ) 1 := ⟨by linarith, hc'.le⟩
  have hs : Ioo c 1 ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo hc₁.1 le_rfl
  refine ⟨fun _ ht => profile_pos hr hr' hc₁ (Ioo_subset_Icc_self (hs ht)),
    fun _ ht => profile_increasing hr hr' hc hc' ht, ?_, ?_,
    fun _ ht => recurrence hr hr' hc₁ (Ioo_subset_Icc_self (hs ht)), ?_,
    pole hr hr' hc₁⟩
  · intro x hx
    have h := deriv_moment 2 hr hr' hc₁ (hs hx)
    norm_num at h
    exact h
  · intro x hx
    have h := deriv_moment 0 hr hr' hc₁ (hs hx)
    norm_num at h
    exact h
  · have h := moment_cont 1 hr hr' hc₁ 1 (by simp)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE (by norm_num : (-1:ℝ) < 1)] at h
    exact h

end

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
