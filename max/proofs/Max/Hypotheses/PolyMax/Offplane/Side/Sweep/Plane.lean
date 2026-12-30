import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Gauss
import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Mix

/-! # The sweep of the inverse distance onto a plane

The density at depth c is c/(2π) times an inverse cube, with the area factor δ for
the wall coordinates. We compute its mass and its integral against the inverse distance
to a point at height h. Writing the two powers as positive mixtures of Gaussians lets
us integrate first in the wall coordinates by Tonelli.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real
open scoped ENNReal

set_option autoImplicit false

noncomputable section

private def radiusSq (δ : ℝ) (a w : ℝ × ℝ) : ℝ :=
  (δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2

private def cube (r s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt s * Real.exp (-(s * r)))

private def simple (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t * r)) / Real.sqrt t)

private theorem cube_lintegral {r : ℝ} (hr : 0 < r) :
    (∫⁻ s in Ioi (0 : ℝ), cube r s) = ENNReal.ofReal (Real.sqrt π / (2 * Real.sqrt r ^ 3)) := by
  unfold cube
  rw [← ofReal_integral_eq_lintegral_ofReal (sqrt_mul_exp_integrableOn hr)
    (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
    sqrt_mul_exp_integral hr]

private theorem simple_lintegral {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), simple r t) = ENNReal.ofReal (Real.sqrt π / Real.sqrt r) := by
  unfold simple
  rw [← ofReal_integral_eq_lintegral_ofReal (exp_div_sqrt_integrableOn hr)
    (Filter.Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
    exp_div_sqrt_integral hr]

private theorem gauss_lintegral {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t)
    (a b : ℝ × ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(s * radiusSq δ a w + t * radiusSq δ b w)))) =
      ENNReal.ofReal (π / (δ * (s + t)) *
        Real.exp (-(s * t / (s + t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)))) := by
  unfold radiusSq
  rw [← ofReal_integral_eq_lintegral_ofReal (gauss_integrable hδ hs ht a b)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), gauss_integral hδ hs ht]

private theorem cube_on_plane {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (c : ℝ) (a : ℝ × ℝ) :
    (∫⁻ w, cube (radiusSq δ a w + c ^ 2) s) =
      ENNReal.ofReal (π / δ) * simple (c ^ 2) s := by
  have hp : 0 ≤ Real.sqrt s * Real.exp (-(s * c ^ 2)) := by positivity
  calc
    _ = ENNReal.ofReal (Real.sqrt s * Real.exp (-(s * c ^ 2))) *
        ∫⁻ w, ENNReal.ofReal (Real.exp (-(s * radiusSq δ a w + 0 * radiusSq δ a w))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      unfold cube
      rw [← ENNReal.ofReal_mul hp, mul_assoc, ← Real.exp_add]
      ring_nf
    _ = _ := by
      rw [gauss_lintegral hδ hs le_rfl]
      simp only [simple, mul_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero]
      rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (by positivity : 0 ≤ π / δ)]
      congr 1
      have hsq := Real.sq_sqrt hs.le
      field_simp
      nlinarith

/-- For positive δ and c and a point a of the plane, the integral of the inverse cube of
√((δ w.1 - a.1)² + (w.2 - a.2)² + c²) over w is 2π/(δ c). -/
theorem kernel_mass {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (a : ℝ × ℝ) :
    (∫ w : ℝ × ℝ, 1 / Real.sqrt ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 + c ^ 2) ^ 3) =
      2 * π / (δ * c) := by
  let f (w : ℝ × ℝ) := 1 / Real.sqrt (radiusSq δ a w + c ^ 2) ^ 3
  have hm : Measurable f := by unfold f radiusSq; fun_prop
  have hn : ∀ w, 0 ≤ f w := fun w => by unfold f; positivity
  change (∫ w, f w) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    hm.aestronglyMeasurable]
  let F (w : ℝ × ℝ) (s : ℝ) := cube (radiusSq δ a w + c ^ 2) s
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F cube radiusSq
    fun_prop
  have hπ : 0 ≤ 2 / Real.sqrt π := by positivity
  have hval : (∫⁻ w, ENNReal.ofReal (f w)) = ENNReal.ofReal (2 * π / (δ * c)) := by
    calc
      _ = ENNReal.ofReal (2 / Real.sqrt π) * ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), F w s := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        have hp : 0 < radiusSq δ a w + c ^ 2 := by unfold radiusSq; positivity
        unfold f F
        rw [cube_lintegral hp, ← ENNReal.ofReal_mul hπ]
        congr 1
        field_simp
      _ = ENNReal.ofReal (2 / Real.sqrt π) * (ENNReal.ofReal (π / δ) *
          ∫⁻ s in Ioi (0 : ℝ), simple (c ^ 2) s) := by
        rw [lintegral_lintegral_swap hF.aemeasurable]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        exact cube_on_plane hδ hs c a
      _ = _ := by
        rw [simple_lintegral (by positivity), Real.sqrt_sq hc.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ π / δ), ← ENNReal.ofReal_mul hπ]
        congr 1
        field_simp
  rw [hval, ENNReal.toReal_ofReal (by positivity)]

/-- For positive δ and c and a point a of the plane, the inverse cube of
√((δ w.1 - a.1)² + (w.2 - a.2)² + c²) is an integrable function of w. -/
theorem kernel_integrable {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (a : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ =>
      1 / Real.sqrt ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 + c ^ 2) ^ 3) := by
  apply Integrable.of_integral_ne_zero
  rw [kernel_mass hδ hc]
  positivity

private theorem product_lintegral {r u δ c : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hδ : 0 < δ) (hc : 0 < c) :
    ENNReal.ofReal (δ * c / (2 * π) / Real.sqrt r ^ 3 / Real.sqrt u) =
      ENNReal.ofReal (δ * c / π ^ 2) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), cube r s * simple u t := by
  have h₁ : Measurable (cube r) := by unfold cube; fun_prop
  have h₂ : Measurable (simple u) := by unfold simple; fun_prop
  rw [lintegral_lintegral_mul h₁.aemeasurable h₂.aemeasurable,
    cube_lintegral hr, simple_lintegral hu,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt π / (2 * Real.sqrt r ^ 3)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ * c / π ^ 2)]
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private theorem product_on_plane {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (c h : ℝ) (a b : ℝ × ℝ) :
    (∫⁻ w, cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t) =
    ENNReal.ofReal (π / δ) *
      ENNReal.ofReal (Real.sqrt s / Real.sqrt t / (s + t) *
        Real.exp (-(s * c ^ 2 + t * h ^ 2 +
          s * t / (s + t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)))) := by
  let z := Real.sqrt s / Real.sqrt t * Real.exp (-(s * c ^ 2 + t * h ^ 2))
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ = ENNReal.ofReal z *
        ∫⁻ w, ENNReal.ofReal (Real.exp (-(s * radiusSq δ a w + t * radiusSq δ b w))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      unfold cube simple
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hz]
      unfold z
      congr 1
      simp only [mul_add, neg_add, Real.exp_add]
      ring
    _ = _ := by
      rw [gauss_lintegral hδ hs ht.le, ← ENNReal.ofReal_mul hz,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ π / δ)]
      unfold z
      congr 1
      rw [neg_add (s * c ^ 2 + t * h ^ 2), Real.exp_add]
      field_simp

private theorem product_swap (δ c h : ℝ) (a b : ℝ × ℝ) :
    (∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t) =
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w,
      cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t := by
  let F (w : ℝ × ℝ) (s t : ℝ) :=
    cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t
  have hm : Measurable (Function.uncurry (fun w s => ∫⁻ t in Ioi (0 : ℝ), F w s t)) := by
    apply Measurable.lintegral_prod_right (f := fun ws : (ℝ × ℝ) × ℝ => F ws.1 ws.2)
    unfold Function.uncurry F cube simple radiusSq
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun s => ?_
  have hs : Measurable (Function.uncurry (fun w t => F w s t)) := by
    unfold Function.uncurry F cube simple radiusSq
    fun_prop
  exact lintegral_lintegral_swap hs.aemeasurable

private theorem product_integral {δ c h : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hh : 0 < h)
    (a b : ℝ × ℝ) :
    (∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t) =
    ENNReal.ofReal (π / δ) * ENNReal.ofReal (π /
      (c * Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 + (h + c) ^ 2))) := by
  have hA : 0 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by positivity
  rw [product_swap, ← mix_lintegral hA hc hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact product_on_plane hδ hs ht c h a b

/-- The sweep in coordinates. For positive δ, c, h and points a, b of the plane, the integral
over w of δ c / (2π) over the cube of √((δ w.1 - a.1)² + (w.2 - a.2)² + c²) and over
√((δ w.1 - b.1)² + (w.2 - b.2)² + h²) is 1 / √((a.1 - b.1)² + (a.2 - b.2)² + (c + h)²). -/
theorem kernel_integral {δ c h : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hh : 0 < h) (a b : ℝ × ℝ) :
    ∫ w : ℝ × ℝ, δ * c / (2 * π) /
        Real.sqrt ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 + c ^ 2) ^ 3 /
        Real.sqrt ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2 + h ^ 2) =
      1 / Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 + (c + h) ^ 2) := by
  let f (w : ℝ × ℝ) := δ * c / (2 * π) / Real.sqrt (radiusSq δ a w + c ^ 2) ^ 3 /
    Real.sqrt (radiusSq δ b w + h ^ 2)
  have hm : Measurable f := by unfold f radiusSq; fun_prop
  have hn : ∀ w, 0 ≤ f w := fun w => by unfold f; positivity
  change (∫ w, f w) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    hm.aestronglyMeasurable]
  have hval : (∫⁻ w, ENNReal.ofReal (f w)) = ENNReal.ofReal (δ * c / π ^ 2) *
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        cube (radiusSq δ a w + c ^ 2) s * simple (radiusSq δ b w + h ^ 2) t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    apply product_lintegral _ _ hδ hc <;> unfold radiusSq <;> positivity
  rw [hval, product_integral hδ hc hh, ← ENNReal.ofReal_mul (by positivity : 0 ≤ π / δ),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ * c / π ^ 2), ENNReal.toReal_ofReal
      (by positivity), add_comm h c]
  field_simp

end
end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
