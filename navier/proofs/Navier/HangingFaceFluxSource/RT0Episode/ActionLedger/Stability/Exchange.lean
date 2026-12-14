import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exchange of slopes between two ordered graphs

Two graphs `Y₁`, `Y₂` over `(a, b]`, `a ≤ b`, with `Y₁ + d ≤ Y₂`, `d ≥ 0`. The competitors
`Y₂ - d` and `Y₁ + d` exchange the slopes at heights between the two graphs. Constants:
`K₀ ≥ 0`, `μ > 0`.

* `increment_mono`: increments of a convex function are monotone in the base point.
* `exchange_pointwise`: if `F y w` is convex in `y` for slopes `w` in a set `S` and its
  `y`-increments are `K₀`-Lipschitz in `w` on `S`
  (`(F (y + δ) w - F y w) - (F (y + δ) z - F y z) ≤ K₀ δ |w - z|`), the two density
  increases add up to at most `K₀ d |w₁ - w₂|` for `w₁ w₂ ∈ S`. No derivative of `F` is taken.
* `exchange`: if the two density increases add up to at most `K₀ d |Y₂' - Y₁'|` almost
  everywhere on `(a, b]`, and each competitor costs at least `μ ∫ (Y₂' - Y₁')²` more than the
  graph it replaces (quadratic growth, a hypothesis), then
  `∫ |Y₂' - Y₁'| ≤ K₀ / (2 μ) * d * (b - a)`.
* `exchange_of_convex`: the same with the almost-everywhere bound derived from
  `exchange_pointwise`.
* `toy_density`: a polynomial density meeting the hypotheses of `exchange_pointwise` with
  `K₀ = 2`.

Derivatives are Mathlib's total `deriv`; no differentiability of the graphs and no end
condition is asked. The growth inequalities are not consequences of minimality: for a
competitor with the end values of a minimizing graph, minimality gives only a nonnegative
action gap. With `F = 0` every graph minimizes and every gap is zero while `∫ (Y₂' - Y₁')²`
can be positive. Quadratic growth is a property of the functional that a caller must prove
separately.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

/-- Increments of a convex function are monotone in the base point. -/
theorem increment_mono {D : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ D φ) {y y' δ : ℝ}
    (hy : y ∈ D) (hy' : y' + δ ∈ D) (hle : y ≤ y') (hδ : 0 ≤ δ) :
    φ (y + δ) - φ y ≤ φ (y' + δ) - φ y' := by
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.2 hle) hδ) with h0 | hpos
  · have e1 : y' = y := by linarith
    have e2 : δ = 0 := by linarith
    rw [e1, e2]
  set L := y' - y + δ with hL
  set t := δ / L with ht
  have ht0 : 0 ≤ t := div_nonneg hδ hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
  have h1 := hφ.2 hy hy' (sub_nonneg.2 ht1) ht0 (by ring)
  have h2 := hφ.2 hy hy' ht0 (sub_nonneg.2 ht1) (by ring)
  have e1 : (1 - t) • y + t • (y' + δ) = y + δ := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  have e2 : t • y + (1 - t) • (y' + δ) = y' := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- **Pointwise exchange.** `F y w` is convex in `y` on `D` for slopes `w ∈ S`, with
`y`-increments `K₀`-Lipschitz in `w` on `S`. For `0 ≤ d`, heights `y₁`, `y₂` in `D` with
`y₁ + d ≤ y₂`, and slopes `w₁ w₂ ∈ S`: lowering the upper graph by `d` and raising the lower
one by `d`, each with its own slope, raises the two densities by at most `K₀ d |w₁ - w₂|` in
all. -/
theorem exchange_pointwise {D S : Set ℝ} {F : ℝ → ℝ → ℝ} {K₀ : ℝ}
    (hcvx : ∀ w ∈ S, ConvexOn ℝ D fun y => F y w)
    (hmix : ∀ y δ, ∀ w ∈ S, ∀ z ∈ S, y ∈ D → y + δ ∈ D → 0 ≤ δ →
      (F (y + δ) w - F y w) - (F (y + δ) z - F y z) ≤ K₀ * δ * |w - z|)
    {y₁ y₂ d w₁ w₂ : ℝ} (hd : 0 ≤ d) (hgap : y₁ + d ≤ y₂) (h₁ : y₁ ∈ D) (h₂ : y₂ ∈ D)
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    (F (y₂ - d) w₂ - F y₁ w₁) + (F (y₁ + d) w₁ - F y₂ w₂) ≤ K₀ * d * |w₁ - w₂| := by
  have hmid : y₁ + d ∈ D :=
    (hcvx w₁ hw₁).1.ordConnected.out h₁ h₂ ⟨by linarith, hgap⟩
  have hinc := increment_mono (hcvx w₂ hw₂) (y := y₁) (y' := y₂ - d) (δ := d) h₁
    (by rwa [sub_add_cancel]) (by linarith) hd
  rw [sub_add_cancel] at hinc
  have := hmix y₁ d w₁ hw₁ w₂ hw₂ h₁ hmid hd
  linarith

/-- **Exchange.** `g' = Y₂' - Y₁'` on `(a, b]`, with `a ≤ b`, `0 < μ`, `0 ≤ K₀`, `0 ≤ d`. If
the two exchanged competitors raise the densities by at most `K₀ d |g'|` almost everywhere in
all (`hpoint`, from `exchange_pointwise`), the five integrands are integrable, and each
competitor costs at least `μ ∫ g'²` more than the graph it replaces (`hgrow₁`, `hgrow₂`), then
`∫ |g'| ≤ K₀ / (2 μ) * d * (b - a)`. The integrands of the competitors are written with
`deriv Y₂` and `deriv Y₁`, the derivatives of `Y₂ - d` and `Y₁ + d`. -/
theorem exchange {F : ℝ → ℝ → ℝ → ℝ} {K₀ μ d a b : ℝ} {Y₁ Y₂ : ℝ → ℝ} (hab : a ≤ b)
    (hμ : 0 < μ) (hK : 0 ≤ K₀) (hd : 0 ≤ d)
    (hpoint : ∀ᵐ s ∂volume.restrict (Ioc a b),
      (F s (Y₂ s - d) (deriv Y₂ s) - F s (Y₁ s) (deriv Y₁ s)) +
        (F s (Y₁ s + d) (deriv Y₁ s) - F s (Y₂ s) (deriv Y₂ s)) ≤
      K₀ * d * |deriv Y₂ s - deriv Y₁ s|)
    (h₁ : IntegrableOn (fun s => F s (Y₁ s) (deriv Y₁ s)) (Ioc a b))
    (h₂ : IntegrableOn (fun s => F s (Y₂ s) (deriv Y₂ s)) (Ioc a b))
    (hZ₁ : IntegrableOn (fun s => F s (Y₂ s - d) (deriv Y₂ s)) (Ioc a b))
    (hZ₂ : IntegrableOn (fun s => F s (Y₁ s + d) (deriv Y₁ s)) (Ioc a b))
    (hsq : IntegrableOn (fun s => (deriv Y₂ s - deriv Y₁ s) ^ 2) (Ioc a b))
    (hgrow₁ : μ * ∫ s in Ioc a b, (deriv Y₂ s - deriv Y₁ s) ^ 2 ≤
      (∫ s in Ioc a b, F s (Y₂ s - d) (deriv Y₂ s)) - ∫ s in Ioc a b, F s (Y₁ s) (deriv Y₁ s))
    (hgrow₂ : μ * ∫ s in Ioc a b, (deriv Y₂ s - deriv Y₁ s) ^ 2 ≤
      (∫ s in Ioc a b, F s (Y₁ s + d) (deriv Y₁ s)) - ∫ s in Ioc a b, F s (Y₂ s) (deriv Y₂ s)) :
    ∫ s in Ioc a b, |deriv Y₂ s - deriv Y₁ s| ≤ K₀ / (2 * μ) * d * (b - a) := by
  set g' : ℝ → ℝ := fun s => deriv Y₂ s - deriv Y₁ s with hg'
  have hmeas : Measurable g' := (measurable_deriv Y₂).sub (measurable_deriv Y₁)
  have hfin : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) :=
    integrableOn_const (by simp)
  have habs : IntegrableOn (fun s => |g' s|) (Ioc a b) := by
    refine Integrable.mono' (hfin.add hsq)
      (continuous_abs.measurable.comp hmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|g' s| - 1), sq_abs (g' s), abs_nonneg (g' s)]
  set I₁ := ∫ s in Ioc a b, |g' s| with hI₁
  set I₂ := ∫ s in Ioc a b, (g' s) ^ 2 with hI₂
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioc fun s _ => abs_nonneg _
  have hI₂0 : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioc fun s _ => sq_nonneg _
  -- upper bound on the summed increase
  have hA : IntegrableOn (fun s => F s (Y₂ s - d) (deriv Y₂ s) - F s (Y₁ s) (deriv Y₁ s))
      (Ioc a b) := hZ₁.sub h₁
  have hB : IntegrableOn (fun s => F s (Y₁ s + d) (deriv Y₁ s) - F s (Y₂ s) (deriv Y₂ s))
      (Ioc a b) := hZ₂.sub h₂
  have hAB : IntegrableOn (fun s => (F s (Y₂ s - d) (deriv Y₂ s) - F s (Y₁ s) (deriv Y₁ s)) +
      (F s (Y₁ s + d) (deriv Y₁ s) - F s (Y₂ s) (deriv Y₂ s))) (Ioc a b) := hA.add hB
  have hsum : ∫ s in Ioc a b, ((F s (Y₂ s - d) (deriv Y₂ s) - F s (Y₁ s) (deriv Y₁ s)) +
      (F s (Y₁ s + d) (deriv Y₁ s) - F s (Y₂ s) (deriv Y₂ s))) =
      ((∫ s in Ioc a b, F s (Y₂ s - d) (deriv Y₂ s)) -
        ∫ s in Ioc a b, F s (Y₁ s) (deriv Y₁ s)) +
      ((∫ s in Ioc a b, F s (Y₁ s + d) (deriv Y₁ s)) -
        ∫ s in Ioc a b, F s (Y₂ s) (deriv Y₂ s)) := by
    rw [integral_add hA hB, integral_sub hZ₁ h₁, integral_sub hZ₂ h₂]
  have hKabs : IntegrableOn (fun s => K₀ * d * |g' s|) (Ioc a b) := habs.const_mul _
  have hupper : ((∫ s in Ioc a b, F s (Y₂ s - d) (deriv Y₂ s)) -
        ∫ s in Ioc a b, F s (Y₁ s) (deriv Y₁ s)) +
      ((∫ s in Ioc a b, F s (Y₁ s + d) (deriv Y₁ s)) -
        ∫ s in Ioc a b, F s (Y₂ s) (deriv Y₂ s)) ≤ K₀ * d * I₁ := by
    rw [← hsum, hI₁, ← integral_const_mul]
    exact setIntegral_mono_ae_restrict hAB hKabs hpoint
  have hkey : 2 * μ * I₂ ≤ K₀ * d * I₁ := by linarith
  -- AM-GM under the integral
  have hamgm : ∀ t : ℝ, 0 < t → I₁ ≤ t / 2 * (b - a) + I₂ / (2 * t) := by
    intro t ht
    have hct : IntegrableOn (fun _ : ℝ => t / 2) (Ioc a b) := integrableOn_const (by simp)
    have hdiv : IntegrableOn (fun s => (g' s) ^ 2 / (2 * t)) (Ioc a b) := hsq.div_const _
    have hboth : IntegrableOn (fun s => t / 2 + (g' s) ^ 2 / (2 * t)) (Ioc a b) := hct.add hdiv
    have hle : I₁ ≤ ∫ s in Ioc a b, (t / 2 + (g' s) ^ 2 / (2 * t)) := by
      refine setIntegral_mono_on habs hboth measurableSet_Ioc fun s _ => ?_
      have h1 : 0 ≤ (|g' s| - t) ^ 2 := sq_nonneg _
      have h2 : |g' s| ^ 2 = (g' s) ^ 2 := sq_abs _
      rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    have hv₁ : ∫ s in Ioc a b, (g' s) ^ 2 / (2 * t) = I₂ / (2 * t) := by
      rw [hI₂]
      exact integral_div _ _
    have hv₂ : ∫ _s in Ioc a b, t / 2 = t / 2 * (b - a) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm]
    have hval : ∫ s in Ioc a b, (t / 2 + (g' s) ^ 2 / (2 * t)) =
        t / 2 * (b - a) + I₂ / (2 * t) := by
      rw [integral_add hct hdiv, hv₁, hv₂]
    linarith
  set c := K₀ / (2 * μ) * d with hc
  have hc0 : 0 ≤ c := mul_nonneg (div_nonneg hK (by positivity)) hd
  have hI₂c : I₂ ≤ c * I₁ := by
    rw [hc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hgoal : I₁ ≤ c * (b - a) := by
    rcases hc0.eq_or_lt with hzero | hpos
    · have hI₂z : I₂ = 0 := le_antisymm (by rw [← hzero, zero_mul] at hI₂c; exact hI₂c) hI₂0
      rw [← hzero, zero_mul]
      by_contra hlt
      rw [not_le] at hlt
      have := hamgm (I₁ / (b - a + 1)) (div_pos hlt (by linarith [sub_nonneg.2 hab]))
      rw [hI₂z, zero_div, add_zero] at this
      have hba : 0 ≤ b - a := sub_nonneg.2 hab
      have h3 : I₁ / (b - a + 1) / 2 * (b - a) ≤ I₁ / 2 := by
        rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · have := hamgm c hpos
      have h3 : I₂ / (2 * c) ≤ I₁ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  calc ∫ s in Ioc a b, |deriv Y₂ s - deriv Y₁ s| = I₁ := rfl
    _ ≤ c * (b - a) := hgoal
    _ = K₀ / (2 * μ) * d * (b - a) := rfl

/-- **Exchange from convexity in the height.** The pointwise premise of `exchange` discharged
by `exchange_pointwise`: on `(a, b]` the density `F s y w` is convex in `y` on `D s` for slopes
in `S`, its `y`-increments are `K₀`-Lipschitz in `w` on `S`, both graphs take values in `D s`
with slopes in `S` almost everywhere, and `Y₁ + d ≤ Y₂`. Integrability and quadratic growth
stay hypotheses. -/
theorem exchange_of_convex {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {S : Set ℝ} {K₀ μ d a b : ℝ}
    {Y₁ Y₂ : ℝ → ℝ} (hab : a ≤ b) (hμ : 0 < μ) (hK : 0 ≤ K₀) (hd : 0 ≤ d)
    (hcvx : ∀ s ∈ Ioc a b, ∀ w ∈ S, ConvexOn ℝ (D s) fun y => F s y w)
    (hmix : ∀ s ∈ Ioc a b, ∀ y δ, ∀ w ∈ S, ∀ z ∈ S, y ∈ D s → y + δ ∈ D s → 0 ≤ δ →
      (F s (y + δ) w - F s y w) - (F s (y + δ) z - F s y z) ≤ K₀ * δ * |w - z|)
    (hgap : ∀ s ∈ Ioc a b, Y₁ s + d ≤ Y₂ s)
    (hD₁ : ∀ s ∈ Ioc a b, Y₁ s ∈ D s) (hD₂ : ∀ s ∈ Ioc a b, Y₂ s ∈ D s)
    (hslope : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv Y₁ s ∈ S ∧ deriv Y₂ s ∈ S)
    (h₁ : IntegrableOn (fun s => F s (Y₁ s) (deriv Y₁ s)) (Ioc a b))
    (h₂ : IntegrableOn (fun s => F s (Y₂ s) (deriv Y₂ s)) (Ioc a b))
    (hZ₁ : IntegrableOn (fun s => F s (Y₂ s - d) (deriv Y₂ s)) (Ioc a b))
    (hZ₂ : IntegrableOn (fun s => F s (Y₁ s + d) (deriv Y₁ s)) (Ioc a b))
    (hsq : IntegrableOn (fun s => (deriv Y₂ s - deriv Y₁ s) ^ 2) (Ioc a b))
    (hgrow₁ : μ * ∫ s in Ioc a b, (deriv Y₂ s - deriv Y₁ s) ^ 2 ≤
      (∫ s in Ioc a b, F s (Y₂ s - d) (deriv Y₂ s)) - ∫ s in Ioc a b, F s (Y₁ s) (deriv Y₁ s))
    (hgrow₂ : μ * ∫ s in Ioc a b, (deriv Y₂ s - deriv Y₁ s) ^ 2 ≤
      (∫ s in Ioc a b, F s (Y₁ s + d) (deriv Y₁ s)) - ∫ s in Ioc a b, F s (Y₂ s) (deriv Y₂ s)) :
    ∫ s in Ioc a b, |deriv Y₂ s - deriv Y₁ s| ≤ K₀ / (2 * μ) * d * (b - a) := by
  refine exchange hab hμ hK hd ?_ h₁ h₂ hZ₁ hZ₂ hsq hgrow₁ hgrow₂
  filter_upwards [hslope, ae_restrict_mem measurableSet_Ioc] with s hw hs
  have := exchange_pointwise (F := F s) (hcvx s hs) (hmix s hs) hd (hgap s hs) (hD₁ s hs)
    (hD₂ s hs) hw.1 hw.2
  rwa [abs_sub_comm] at this

/-- The toy density of the report's exchange test, `((1 + w) y² + (1 + y) w²) / 2` on
`0 ≤ y ≤ 1` with slopes in `[0, 1]`, meets the two hypotheses of `exchange_pointwise` with
`K₀ = 2`. -/
theorem toy_density :
    (∀ w ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1)
      fun y => ((1 + w) * y ^ 2 + (1 + y) * w ^ 2) / 2) ∧
    ∀ y δ : ℝ, ∀ w ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, y ∈ Icc (0 : ℝ) 1 →
      y + δ ∈ Icc (0 : ℝ) 1 → 0 ≤ δ →
      (((1 + w) * (y + δ) ^ 2 + (1 + (y + δ)) * w ^ 2) / 2 -
          ((1 + w) * y ^ 2 + (1 + y) * w ^ 2) / 2) -
        (((1 + z) * (y + δ) ^ 2 + (1 + (y + δ)) * z ^ 2) / 2 -
          ((1 + z) * y ^ 2 + (1 + y) * z ^ 2) / 2) ≤ 2 * δ * |w - z| := by
  refine ⟨fun w hw => ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩,
    fun y δ w hw z hz hy hyδ hδ => ?_⟩
  · have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg (by linarith [hw.1] : 0 ≤ 1 + w)
      (sq_nonneg (x - y)))]
  · have key : (((1 + w) * (y + δ) ^ 2 + (1 + (y + δ)) * w ^ 2) / 2 -
          ((1 + w) * y ^ 2 + (1 + y) * w ^ 2) / 2) -
        (((1 + z) * (y + δ) ^ 2 + (1 + (y + δ)) * z ^ 2) / 2 -
          ((1 + z) * y ^ 2 + (1 + y) * z ^ 2) / 2) =
        δ * (w - z) * ((2 * y + δ + w + z) / 2) := by ring
    rw [key]
    have h1 : 0 ≤ (2 * y + δ + w + z) / 2 := by linarith [hy.1, hw.1, hz.1]
    have h2 : (2 * y + δ + w + z) / 2 ≤ 2 := by linarith [hy.2, hyδ.2, hw.2, hz.2]
    have h3 : w - z ≤ |w - z| := le_abs_self _
    have h4 : 0 ≤ |w - z| := abs_nonneg _
    have h5 : δ * (w - z) * ((2 * y + δ + w + z) / 2) ≤ δ * |w - z| * 2 := by
      have := mul_le_mul_of_nonneg_left h3 hδ
      nlinarith [mul_nonneg hδ h4]
    linarith

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
