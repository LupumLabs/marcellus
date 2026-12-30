import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Two half-line integrals for the sweep

For positive c and h, put D = √(A + (h + c)²). The involution x ↦ c / (h x) of the
positive half-line reverses the sign of y = (h x - c / x) / D. Adding the quartic
integrand to its transform gives a multiple of the Cauchy density in y. This works
also when A = 0 and h = c, when the quartic has a repeated quadratic factor.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

private theorem div_derivative (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => k / z) (-(k / x ^ 2)) x := by
  exact ((hasDerivAt_const x k).div (hasDerivAt_id' x) hx.ne').congr_deriv (by ring)

private theorem inversion {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), k / x ^ 2 * f (k / x)) = ∫ x in Ioi (0 : ℝ), f x := by
  have hj : StrictAntiOn (fun x => k / x) (Ioi (0 : ℝ)) :=
    fun _ hx _ _ hxy => div_lt_div_of_pos_left hk hx hxy
  have hi : (fun x => k / x) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact div_pos hk hy
    · intro hx
      exact ⟨k / x, div_pos hk hx, by field_simp⟩
  have hu := integral_image_eq_integral_abs_deriv_smul (f' := fun x => -(k / x ^ 2))
    measurableSet_Ioi (fun x hx => (div_derivative k hx).hasDerivWithinAt) hj.injOn f
  rw [hi] at hu
  rw [hu]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ k / x ^ 2), smul_eq_mul]

private theorem image_cauchy {c h D : ℝ} (hc : 0 < c) (hh : 0 < h) (hD : 0 < D) :
    (fun x => (h * x - c / x) / D) '' Ioi (0 : ℝ) = univ := by
  refine eq_univ_of_forall fun y => ?_
  -- Solve h x² - w x - c = 0 by its positive root.
  let w := y * D
  let z := Real.sqrt (w ^ 2 + 4 * h * c)
  have hz : -w < z := Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hh hc])
  have hz2 : z ^ 2 = w ^ 2 + 4 * h * c := Real.sq_sqrt (by positivity)
  let x := (w + z) / (2 * h)
  have hx : 0 < x := div_pos (by linarith) (by positivity)
  refine ⟨x, hx, ?_⟩
  change (h * x - c / x) / D = y
  rw [div_eq_iff hD.ne', sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hx.ne']
  change (h * x - w) * x = c
  dsimp [x]
  field_simp
  nlinarith

private theorem cauchy_integral {c h D : ℝ} (hc : 0 < c) (hh : 0 < h) (hD : 0 < D) :
    (∫ x in Ioi (0 : ℝ), ((h + c / x ^ 2) / D) *
      (1 + ((h * x - c / x) / D) ^ 2)⁻¹) = π := by
  let y (x : ℝ) := (h * x - c / x) / D
  have hmono : StrictMonoOn y (Ioi (0 : ℝ)) := by
    intro x hx z _ hxz
    apply div_lt_div_of_pos_right _ hD
    exact sub_lt_sub (mul_lt_mul_of_pos_left hxz hh) (div_lt_div_of_pos_left hc hx hxz)
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt y ((h + c / x ^ 2) / D) (Ioi 0) x := by
    intro x hx
    have hd₁ := ((hasDerivAt_id' x).const_mul h).fun_sub (div_derivative c hx)
    exact ((hd₁.div_const D).congr_deriv (by ring)).hasDerivWithinAt
  have hu := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hmono.injOn
    (fun t => (1 + t ^ 2)⁻¹)
  rw [show y '' Ioi 0 = univ from image_cauchy hc hh hD, setIntegral_univ,
    integral_univ_inv_one_add_sq] at hu
  rw [hu]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (h + c / x ^ 2) / D), smul_eq_mul]

private theorem symmetrize {c h D : ℝ} (hc : 0 < c) (hh : 0 < h) (hD : 0 < D) :
    (∫ x in Ioi (0 : ℝ), 2 / ((x * D) ^ 2 * (1 + ((h * x - c / x) / D) ^ 2))) =
      π / (c * D) := by
  let y (x : ℝ) := (h * x - c / x) / D
  let f (x : ℝ) := 2 / ((x * D) ^ 2 * (1 + y x ^ 2))
  let k := c / h
  have hk : 0 < k := div_pos hc hh
  let g (x : ℝ) := k / x ^ 2 * f (k / x)
  -- The sum of the original density and its transform integrates by y.
  have he : (∫ x in Ioi (0 : ℝ), f x + g x) = 2 / (c * D) * π := by
    rw [← cauchy_integral hc hh hD, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    change 0 < x at hx
    have hflip : y (k / x) = -(y x) := by
      dsimp [y, k]
      field_simp
      ring
    change f x + g x = 2 / (c * D) * ((h + c / x ^ 2) / D * (1 + y x ^ 2)⁻¹)
    dsimp only [g, f]
    rw [hflip, neg_sq]
    dsimp [k]
    field_simp
    ring
  -- The positive integral of the sum gives integrability before splitting it.
  have hi : IntegrableOn (fun x => f x + g x) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [he]
    positivity
  have hf : IntegrableOn f (Ioi 0) := by
    have hm : Measurable f := by unfold f y; fun_prop
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards with x
    have hp : ∀ z, 0 ≤ f z := fun z => by unfold f; positivity
    rw [Real.norm_of_nonneg (hp x)]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hp _))
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using hi.sub hf
  have hinv : (∫ x in Ioi (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), f x := inversion hk f
  rw [integral_add hf hg, hinv] at he
  change (∫ x in Ioi (0 : ℝ), f x) = _
  linear_combination he / 2

/-- For A ≥ 0 and positive c, h the integral over μ > 0 of
2 / (h² μ⁴ + (A + h² + c²) μ² + c²) is π / (c √(A + (h + c)²)). -/
theorem quartic_integral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫ μ in Ioi (0 : ℝ), 2 / (h ^ 2 * μ ^ 4 + (A + h ^ 2 + c ^ 2) * μ ^ 2 + c ^ 2) =
      π / (c * Real.sqrt (A + (h + c) ^ 2)) := by
  let D := Real.sqrt (A + (h + c) ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have hD2 : D ^ 2 = A + (h + c) ^ 2 := Real.sq_sqrt (by positivity)
  rw [← symmetrize hc hh hD]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  congr 1
  rw [mul_pow, div_pow, mul_add, mul_one]
  field_simp
  linear_combination -x ^ 2 * hD2

/-- For A ≥ 0 and positive c, h the function 2 / (h² μ⁴ + (A + h² + c²) μ² + c²) of μ is
integrable over the positive half-line. -/
theorem quartic_integrableOn {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    IntegrableOn (fun μ : ℝ => 2 / (h ^ 2 * μ ^ 4 + (A + h ^ 2 + c ^ 2) * μ ^ 2 + c ^ 2))
      (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [quartic_integral hA hc hh]
  positivity

/-- For A ≥ 0 and positive c, h the integral over m > 0 of
1 / (√m ((1 + m) (c² + m h²) + m A)) is π / (c √(A + (h + c)²)). -/
theorem root_integral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫ m in Ioi (0 : ℝ), 1 / (Real.sqrt m * ((1 + m) * (c ^ 2 + m * h ^ 2) + m * A)) =
      π / (c * Real.sqrt (A + (h + c) ^ 2)) := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) zero_lt_two, ← quartic_integral hA hc hh]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.sqrt_sq hx.le,
    smul_eq_mul]
  field_simp
  ring

/-- For A ≥ 0 and positive c, h the function 1 / (√m ((1 + m) (c² + m h²) + m A)) of m is
integrable over the positive half-line. -/
theorem root_integrableOn {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    IntegrableOn
      (fun m : ℝ => 1 / (Real.sqrt m * ((1 + m) * (c ^ 2 + m * h ^ 2) + m * A))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [root_integral hA hc hh]
  positivity

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
