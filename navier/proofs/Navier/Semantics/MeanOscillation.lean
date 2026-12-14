import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Average

/-!
# Mean oscillation of order `3/2` and Lipschitz representatives

Let `α < β`, `h₀ > 0`, `C ≥ 0`, let `g` be square integrable on `[α, β]` and suppose that on
every subinterval `I ⊆ [α, β]` of length `0 < h ≤ h₀` the squared deviation from the mean is at
most `C² h³`. Then `g` agrees almost everywhere on `[α, β]` with a function of Lipschitz constant
`2 √3 C`, and `2 √3` is the least constant: `g(t) = t` has `C = 1 / (2 √3)`.

Proof. The parabolic average `P_h g (x) = ∫ g(t) (h²/4 - (t - x)²)` over `[x - h/2, x + h/2]`
is differentiable in `x` with derivative twice the first moment `∫ g(t) (t - x)` when the window
lies inside `(α, β)`. The moment only sees `g` minus its mean, so Cauchy and Schwarz bound it by
`C h³ / (2 √3)`. Hence `6 P_h g / h³` is `2 √3 C`-Lipschitz on windows inside `(α, β)` for every
small `h`, and it tends to `g` at every interior Lebesgue point. The report's nested halving
argument gives the constant `4 √2`; it is not formalized here, and `lipschitz_of_oscillation_report`
derives the `4 √2` bound from `2 √3 ≤ 4 √2`.

The pair version measures oscillation with the Euclidean norm and concludes a Euclidean
Lipschitz bound with the same constant on `[α, β]`. It also accepts a constant that only holds in
the limit of small intervals.
-/

namespace Navier.Semantics.MeanOscillation

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ## Cauchy and Schwarz on an interval -/

theorem intervalIntegrable_mul {F G : ℝ → ℝ} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hF2 : IntervalIntegrable (fun t => F t ^ 2) volume a b)
    (hG2 : IntervalIntegrable (fun t => G t ^ 2) volume a b) :
    IntervalIntegrable (fun t => F t * G t) volume a b := by
  refine ((hF2.add hG2).div_const 2).mono_fun' ?_ (ae_of_all _ fun t => ?_)
  · rw [intervalIntegrable_iff] at hF hG
    exact hF.aestronglyMeasurable.mul hG.aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (F t), sq_abs (G t), sq_nonneg (|F t| - |G t|)]

/-- `(∫ F G)² ≤ (∫ F²) (∫ G²)`. -/
theorem sq_integral_mul_le {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hF2 : IntervalIntegrable (fun t => F t ^ 2) volume a b)
    (hG2 : IntervalIntegrable (fun t => G t ^ 2) volume a b) :
    (∫ t in a..b, F t * G t) ^ 2 ≤ (∫ t in a..b, F t ^ 2) * ∫ t in a..b, G t ^ 2 := by
  have hFG := intervalIntegrable_mul hF hG hF2 hG2
  have key : ∀ x : ℝ, 0 ≤ (∫ t in a..b, F t ^ 2) * (x * x) +
      (-2 * ∫ t in a..b, F t * G t) * x + ∫ t in a..b, G t ^ 2 := by
    intro x
    have e : (fun t => (x * F t - G t) ^ 2) =
        fun t => (x * x) * F t ^ 2 + (-2 * x) * (F t * G t) + G t ^ 2 := by
      funext t
      ring
    have nonneg : 0 ≤ ∫ t in a..b, (x * F t - G t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    rw [e, intervalIntegral.integral_add ((hF2.const_mul _).add (hFG.const_mul _)) hG2,
      intervalIntegral.integral_add (hF2.const_mul _) (hFG.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at nonneg
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-! ## Oscillation -/

/-- Mean of `g` on `[s, s + h]`. -/
def mean (g : ℝ → ℝ) (s h : ℝ) : ℝ := (∫ u in s..s + h, g u) / h

/-- Squared `L²` deviation of `g` from its mean on `[s, s + h]`. -/
def osc (g : ℝ → ℝ) (s h : ℝ) : ℝ := ∫ t in s..s + h, (g t - mean g s h) ^ 2

/-- On every subinterval `[s, s + h] ⊆ [α, β]` with `0 < h ≤ h₀`, `osc ≤ C² h³`. -/
def Oscillation (g : ℝ → ℝ) (α β h₀ C : ℝ) : Prop :=
  ∀ s h, 0 < h → h ≤ h₀ → α ≤ s → s + h ≤ β → osc g s h ≤ C ^ 2 * h ^ 3

/-- Square integrability of `g` on `[α, β]`, with `g` integrable there. -/
structure SquareIntegrable (g : ℝ → ℝ) (α β : ℝ) : Prop where
  int : IntervalIntegrable g volume α β
  sq : IntervalIntegrable (fun t => g t ^ 2) volume α β

theorem SquareIntegrable.mono {g : ℝ → ℝ} {α β c d : ℝ} (hg : SquareIntegrable g α β)
    (h : uIcc c d ⊆ uIcc α β) : SquareIntegrable g c d :=
  ⟨hg.int.mono_set h, hg.sq.mono_set h⟩

/-- The first moment `∫ g(t) (t - x)` over `[x - h/2, x + h/2]`. -/
def moment (g : ℝ → ℝ) (h x : ℝ) : ℝ := ∫ t in (x - h / 2)..(x + h / 2), g t * (t - x)

private theorem integral_sub_center (h x : ℝ) :
    ∫ t in (x - h / 2)..(x + h / 2), (t - x) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t) x]
  simp only [integral_id]
  ring

private theorem integral_sq_sub_center (h x : ℝ) :
    ∫ t in (x - h / 2)..(x + h / 2), (t - x) ^ 2 = h ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ 2) x]
  simp only [integral_pow]
  ring

/-- `|∫ g(t) (t - m)| ≤ C h³ / (2 √3)` on an admissible interval centred at `m`. -/
theorem abs_moment_le {g : ℝ → ℝ} {α β h₀ C : ℝ} (hg : SquareIntegrable g α β) (hC : 0 ≤ C)
    (hosc : Oscillation g α β h₀ C) {h m : ℝ} (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hα : α ≤ m - h / 2) (hβ : m + h / 2 ≤ β) :
    |moment g h m| ≤ C * h ^ 3 / (2 * Real.sqrt 3) := by
  have hs : m - h / 2 + h = m + h / 2 := by ring
  have sub : uIcc (m - h / 2) (m + h / 2) ⊆ uIcc α β := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hα hβ
  have hg' := hg.mono sub
  set μ := mean g (m - h / 2) h
  have lin : IntervalIntegrable (fun t => t - m) volume (m - h / 2) (m + h / 2) :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have lin2 : IntervalIntegrable (fun t => (t - m) ^ 2) volume (m - h / 2) (m + h / 2) :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
  have dev : IntervalIntegrable (fun t => g t - μ) volume (m - h / 2) (m + h / 2) :=
    hg'.int.sub intervalIntegrable_const
  have dev2 : IntervalIntegrable (fun t => (g t - μ) ^ 2) volume (m - h / 2) (m + h / 2) := by
    have e : (fun t => (g t - μ) ^ 2) = fun t => g t ^ 2 - 2 * μ * g t + μ ^ 2 := by
      funext t
      ring
    rw [e]
    exact (hg'.sq.sub (hg'.int.const_mul _)).add intervalIntegrable_const
  have shift : moment g h m = ∫ t in (m - h / 2)..(m + h / 2), (g t - μ) * (t - m) := by
    have e : (fun t => (g t - μ) * (t - m)) = fun t => g t * (t - m) - μ * (t - m) := by
      funext t
      ring
    rw [e, intervalIntegral.integral_sub (intervalIntegrable_mul hg'.int lin hg'.sq lin2)
      (lin.const_mul _), intervalIntegral.integral_const_mul, integral_sub_center, mul_zero,
      sub_zero]
    rfl
  have cs := sq_integral_mul_le (by linarith) dev lin dev2 lin2
  rw [← shift, integral_sq_sub_center] at cs
  have hosc' : ∫ t in (m - h / 2)..(m + h / 2), (g t - μ) ^ 2 ≤ C ^ 2 * h ^ 3 := by
    have := hosc (m - h / 2) h hh hh₀ hα (by linarith)
    rwa [osc, hs] at this
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have bound : moment g h m ^ 2 ≤ (C * h ^ 3 / (2 * Real.sqrt 3)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, s3]
    have h3 : 0 ≤ h ^ 3 / 12 := by positivity
    calc moment g h m ^ 2 ≤ C ^ 2 * h ^ 3 * (h ^ 3 / 12) := cs.trans (by gcongr)
      _ = C ^ 2 * (h ^ 3) ^ 2 / (2 ^ 2 * 3) := by ring
  exact abs_le_of_sq_le_sq bound (by positivity)

/-! ## The parabolic average -/

/-- The parabolic kernel of width `h`, extended by zero. -/
def kernel (h u : ℝ) : ℝ := max 0 (h ^ 2 / 4 - u ^ 2)

theorem kernel_continuous (h : ℝ) : Continuous (kernel h) :=
  continuous_const.max (continuous_const.sub (continuous_pow 2))

private theorem abs_le_half {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ h ^ 2 / 4 - u ^ 2) :
    |u| ≤ h / 2 := by
  rw [← sq_le_sq₀ (abs_nonneg u) (by linarith), sq_abs]
  linarith

private theorem kernel_sub_le {h : ℝ} (hh : 0 ≤ h) (u v : ℝ) :
    kernel h u - kernel h v ≤ h * |u - v| := by
  unfold kernel
  rcases le_total (h ^ 2 / 4 - u ^ 2) 0 with hu | hu
  · rw [max_eq_left hu]
    have := le_max_left 0 (h ^ 2 / 4 - v ^ 2)
    nlinarith [abs_nonneg (u - v)]
  · rw [max_eq_right hu]
    have au := abs_le_half hh hu
    have tri := abs_sub_abs_le_abs_sub v u
    rw [abs_sub_comm v u] at tri
    rcases le_total (h ^ 2 / 4 - v ^ 2) 0 with hv | hv
    · rw [max_eq_left hv]
      have av : h / 2 ≤ |v| := by
        by_contra hlt
        push Not at hlt
        have : |v| ^ 2 < (h / 2) ^ 2 := by
          exact pow_lt_pow_left₀ hlt (abs_nonneg v) two_ne_zero
        rw [sq_abs] at this
        linarith
      have e : h ^ 2 / 4 - u ^ 2 = (h / 2 - |u|) * (h / 2 + |u|) := by
        rw [← sq_abs u]
        ring
      rw [e, sub_zero]
      have : h / 2 + |u| ≤ h := by linarith
      nlinarith [abs_nonneg u]
    · rw [max_eq_right hv]
      have av := abs_le_half hh hv
      have e : h ^ 2 / 4 - u ^ 2 - (h ^ 2 / 4 - v ^ 2) = (v - u) * (v + u) := by ring
      rw [e]
      have : |v + u| ≤ h := (abs_add_le v u).trans (by linarith)
      calc (v - u) * (v + u) ≤ |(v - u) * (v + u)| := le_abs_self _
        _ = |v - u| * |v + u| := abs_mul _ _
        _ ≤ |v - u| * h := by gcongr
        _ = h * |u - v| := by rw [abs_sub_comm]; ring

theorem abs_kernel_sub_le {h : ℝ} (hh : 0 ≤ h) (u v : ℝ) :
    |kernel h u - kernel h v| ≤ h * |u - v| := by
  rw [abs_le]
  constructor
  · have := kernel_sub_le hh v u
    rw [abs_sub_comm] at this
    linarith
  · exact kernel_sub_le hh u v

theorem kernel_of_mem {h u : ℝ} (hu : u ^ 2 ≤ h ^ 2 / 4) : kernel h u = h ^ 2 / 4 - u ^ 2 :=
  max_eq_right (by linarith)

theorem kernel_of_not_mem {h u : ℝ} (hu : h ^ 2 / 4 ≤ u ^ 2) : kernel h u = 0 :=
  max_eq_left (by linarith)

/-- `P_h g (x) = ∫ g(t) (h²/4 - (t - x)²)` over `[x - h/2, x + h/2]`. -/
def parabolic (g : ℝ → ℝ) (h x : ℝ) : ℝ :=
  ∫ t in (x - h / 2)..(x + h / 2), g t * (h ^ 2 / 4 - (t - x) ^ 2)

private theorem sq_le_of_mem {h x t : ℝ} (ht : t ∈ Icc (x - h / 2) (x + h / 2)) :
    (t - x) ^ 2 ≤ h ^ 2 / 4 := by
  have : |t - x| ≤ h / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs] at this
  linarith

private theorem sq_ge_of_le {h x t : ℝ} (hh : 0 ≤ h) (ht : t ≤ x - h / 2) :
    h ^ 2 / 4 ≤ (t - x) ^ 2 := by
  nlinarith

private theorem sq_ge_of_ge {h x t : ℝ} (hh : 0 ≤ h) (ht : x + h / 2 ≤ t) :
    h ^ 2 / 4 ≤ (t - x) ^ 2 := by
  nlinarith

/-- With fixed bounds containing the window, the parabolic average is a kernel integral. -/
theorem parabolic_eq_kernel {g : ℝ → ℝ} {α β h x : ℝ} (hg : IntervalIntegrable g volume α β)
    (hh : 0 ≤ h) (hα : α ≤ x - h / 2) (hβ : x + h / 2 ≤ β) :
    parabolic g h x = ∫ t in α..β, g t * kernel h (t - x) := by
  have kc : Continuous fun t => kernel h (t - x) :=
    (kernel_continuous h).comp (continuous_id.sub continuous_const)
  have piece (c d : ℝ) (hc : α ≤ c) (hd : d ≤ β) (hcd : c ≤ d) :
      IntervalIntegrable (fun t => g t * kernel h (t - x)) volume c d := by
    refine (hg.mono_set ?_).mul_continuousOn kc.continuousOn
    rw [uIcc_of_le hcd, uIcc_of_le (hc.trans (hcd.trans hd))]
    exact Icc_subset_Icc hc hd
  have hxh : x - h / 2 ≤ x + h / 2 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (piece α (x - h / 2) le_rfl
      (hxh.trans hβ) hα) (piece (x - h / 2) β hα le_rfl (hxh.trans hβ)),
    ← intervalIntegral.integral_add_adjacent_intervals (piece (x - h / 2) (x + h / 2) hα hβ hxh)
      (piece (x + h / 2) β (hα.trans hxh) le_rfl hβ)]
  have left : ∫ t in α..(x - h / 2), g t * kernel h (t - x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hα] at ht
      simp only
      rw [kernel_of_not_mem (sq_ge_of_le hh ht.2), mul_zero]
  have right : ∫ t in (x + h / 2)..β, g t * kernel h (t - x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hβ] at ht
      simp only
      rw [kernel_of_not_mem (sq_ge_of_ge hh ht.1), mul_zero]
  rw [left, right, zero_add, add_zero, parabolic]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hxh] at ht
  rw [kernel_of_mem (sq_le_of_mem ht)]

/-- `P_h g` is differentiable with derivative `2 ∫ g(t) (t - x)`, the first moment. -/
theorem parabolic_hasDerivAt {g : ℝ → ℝ} {α β h x₀ : ℝ} (hg : IntervalIntegrable g volume α β)
    (hh : 0 < h) (hα : α < x₀ - h / 2) (hβ : x₀ + h / 2 < β) :
    HasDerivAt (parabolic g h) (2 * moment g h x₀) x₀ := by
  set ε := min (x₀ - h / 2 - α) (β - (x₀ + h / 2)) with hε
  have εpos : 0 < ε := lt_min (by linarith) (by linarith)
  have inBall {x : ℝ} (hx : x ∈ Metric.ball x₀ ε) : α ≤ x - h / 2 ∧ x + h / 2 ≤ β := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have e1 := min_le_left (x₀ - h / 2 - α) (β - (x₀ + h / 2))
    have e2 := min_le_right (x₀ - h / 2 - α) (β - (x₀ + h / 2))
    constructor <;> linarith [hx.1, hx.2]
  set F : ℝ → ℝ → ℝ := fun x t => g t * kernel h (t - x)
  set F' : ℝ → ℝ := fun t =>
    g t * (Ioo (x₀ - h / 2) (x₀ + h / 2)).indicator (fun t => 2 * (t - x₀)) t
  have gm : AEStronglyMeasurable g (volume.restrict (Ι α β)) := by
    rw [intervalIntegrable_iff] at hg
    exact hg.aestronglyMeasurable
  have kc (x : ℝ) : Continuous fun t => kernel h (t - x) :=
    (kernel_continuous h).comp (continuous_id.sub continuous_const)
  have meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι α β)) :=
    Eventually.of_forall fun x => gm.mul (kc x).aestronglyMeasurable
  have int0 : IntervalIntegrable (F x₀) volume α β := hg.mul_continuousOn (kc x₀).continuousOn
  have meas' : AEStronglyMeasurable F' (volume.restrict (Ι α β)) := by
    refine gm.mul (Measurable.aestronglyMeasurable ?_)
    exact (measurable_const.mul (measurable_id.sub measurable_const)).indicator measurableSet_Ioo
  have lip : ∀ᵐ t ∂volume, t ∈ Ι α β →
      LipschitzOnWith (Real.nnabs (|g t| * h)) (fun x => F x t) (Metric.ball x₀ ε) := by
    refine ae_of_all _ fun t _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hh.le)]
    show |g t * kernel h (t - x) - g t * kernel h (t - y)| ≤ |g t| * h * |x - y|
    rw [← mul_sub, abs_mul]
    have := abs_kernel_sub_le hh.le (t - x) (t - y)
    rw [show t - x - (t - y) = y - x by ring, abs_sub_comm y x] at this
    calc |g t| * |kernel h (t - x) - kernel h (t - y)| ≤ |g t| * (h * |x - y|) := by gcongr
      _ = |g t| * h * |x - y| := by ring
  have bound : IntervalIntegrable (fun t => |g t| * h) volume α β := hg.abs.mul_const h
  have diff : ∀ᵐ t ∂volume, t ∈ Ι α β → HasDerivAt (fun x => F x t) (F' t) x₀ := by
    filter_upwards [(volume : Measure ℝ).ae_ne (x₀ - h / 2),
      (volume : Measure ℝ).ae_ne (x₀ + h / 2)] with t h1 h2 _
    show HasDerivAt (fun x => g t * kernel h (t - x))
      (g t * (Ioo (x₀ - h / 2) (x₀ + h / 2)).indicator (fun t => 2 * (t - x₀)) t) x₀
    by_cases ht : t ∈ Ioo (x₀ - h / 2) (x₀ + h / 2)
    · rw [indicator_of_mem ht]
      have near : (fun x => g t * kernel h (t - x)) =ᶠ[𝓝 x₀]
          fun x => g t * (h ^ 2 / 4 - (t - x) ^ 2) := by
        have : ∀ᶠ x in 𝓝 x₀, x ∈ Ioo (t - h / 2) (t + h / 2) :=
          Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1])
        filter_upwards [this] with x hx
        rw [kernel_of_mem (sq_le_of_mem ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ near
      have : HasDerivAt (fun x => h ^ 2 / 4 - (t - x) ^ 2) (2 * (t - x₀)) x₀ := by
        have e : (fun x : ℝ => h ^ 2 / 4 - (t - x) ^ 2) =
            fun x => (h ^ 2 / 4 - t ^ 2) + 2 * t * x - x ^ 2 := by
          funext x
          ring
        rw [e]
        refine ((((hasDerivAt_id x₀).const_mul (2 * t)).const_add (h ^ 2 / 4 - t ^ 2)).sub
          (hasDerivAt_pow 2 x₀)).congr_deriv ?_
        norm_num
        ring
      exact this.const_mul (g t)
    · rw [indicator_of_notMem ht, mul_zero]
      have out : t < x₀ - h / 2 ∨ x₀ + h / 2 < t := by
        simp only [mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with ht | ht
        · exact Or.inl (lt_of_le_of_ne ht h1)
        · exact Or.inr (lt_of_le_of_ne ht (Ne.symm h2))
      have near : (fun x => g t * kernel h (t - x)) =ᶠ[𝓝 x₀] fun _ => 0 := by
        rcases out with ht | ht
        · have : ∀ᶠ x in 𝓝 x₀, t + h / 2 < x := lt_mem_nhds (by linarith)
          filter_upwards [this] with x hx
          rw [kernel_of_not_mem (sq_ge_of_le hh.le (by linarith)), mul_zero]
        · have : ∀ᶠ x in 𝓝 x₀, x < t - h / 2 := gt_mem_nhds (by linarith)
          filter_upwards [this] with x hx
          rw [kernel_of_not_mem (sq_ge_of_ge hh.le (by linarith)), mul_zero]
      exact (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq near
  obtain ⟨-, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds x₀ εpos) meas int0 meas' lip bound diff
  have value : ∫ t in α..β, F' t = 2 * moment g h x₀ := by
    have hxh : x₀ - h / 2 ≤ x₀ + h / 2 := by linarith
    have piece (c d : ℝ) (hc : α ≤ c) (hd : d ≤ β) (hcd : c ≤ d) :
        IntervalIntegrable F' volume c d := by
      have sub : uIcc c d ⊆ uIcc α β := by
        rw [uIcc_of_le hcd, uIcc_of_le (hc.trans (hcd.trans hd))]
        exact Icc_subset_Icc hc hd
      have gi := hg.mono_set sub
      refine (gi.abs.mul_const h).mono_fun' ?_ (ae_of_all _ fun t => ?_)
      · have gm' : AEStronglyMeasurable g (volume.restrict (Ι c d)) := by
          rw [intervalIntegrable_iff] at gi
          exact gi.aestronglyMeasurable
        exact gm'.mul ((measurable_const.mul (measurable_id.sub measurable_const)).indicator
          measurableSet_Ioo).aestronglyMeasurable
      · show ‖g t * (Ioo (x₀ - h / 2) (x₀ + h / 2)).indicator (fun t => 2 * (t - x₀)) t‖ ≤
          |g t| * h
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases ht : t ∈ Ioo (x₀ - h / 2) (x₀ + h / 2)
        · rw [indicator_of_mem ht, abs_mul, abs_of_pos two_pos]
          have : |t - x₀| ≤ h / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          linarith
        · rw [indicator_of_notMem ht, abs_zero]
          exact hh.le
    have hα' : α ≤ x₀ - h / 2 := hα.le
    have hβ' : x₀ + h / 2 ≤ β := hβ.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (piece α (x₀ - h / 2) le_rfl
        (hxh.trans hβ') hα') (piece (x₀ - h / 2) β hα' le_rfl (hxh.trans hβ')),
      ← intervalIntegral.integral_add_adjacent_intervals (piece (x₀ - h / 2) (x₀ + h / 2) hα'
        hβ' hxh) (piece (x₀ + h / 2) β (hα'.trans hxh) le_rfl hβ')]
    have left : ∫ t in α..(x₀ - h / 2), F' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hα'] at ht
        simp only [F']
        rw [indicator_of_notMem (fun h' => by linarith [h'.1, ht.2]), mul_zero]
    have right : ∫ t in (x₀ + h / 2)..β, F' t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hβ'] at ht
        simp only [F']
        rw [indicator_of_notMem (fun h' => by linarith [h'.2, ht.1]), mul_zero]
    rw [left, right, zero_add, add_zero, moment, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hxh fun t ht => ?_
    simp only [F']
    rw [indicator_of_mem ht]
    ring
  rw [value] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ εpos] with x hx
  obtain ⟨h1, h2⟩ := inBall hx
  exact parabolic_eq_kernel hg hh.le h1 h2

/-- `|P_h g (b) - P_h g (a)| ≤ (C h³ / √3) (b - a)` when the windows stay inside `(α, β)`. -/
theorem parabolic_sub_le {g : ℝ → ℝ} {α β h₀ C : ℝ} (hg : SquareIntegrable g α β) (hC : 0 ≤ C)
    (hosc : Oscillation g α β h₀ C) {h a b : ℝ} (hh : 0 < h) (hh₀ : h ≤ h₀) (hab : a ≤ b)
    (hα : α < a - h / 2) (hβ : b + h / 2 < β) :
    |parabolic g h b - parabolic g h a| ≤ C * h ^ 3 / Real.sqrt 3 * (b - a) := by
  have deriv : ∀ x ∈ Icc a b, HasDerivWithinAt (parabolic g h) (2 * moment g h x) (Icc a b) x :=
    fun x hx => (parabolic_hasDerivAt (x₀ := x) hg.int hh (by linarith [hx.1]) (by linarith [hx.2]))
      |>.hasDerivWithinAt
  have bound : ∀ x ∈ Icc a b, ‖2 * moment g h x‖ ≤ C * h ^ 3 / Real.sqrt 3 := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have := abs_moment_le (m := x) hg hC hosc hh hh₀ (by linarith [hx.1]) (by linarith [hx.2])
    have s3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    calc 2 * |moment g h x| ≤ 2 * (C * h ^ 3 / (2 * Real.sqrt 3)) := by gcongr
      _ = C * h ^ 3 / Real.sqrt 3 := by field_simp
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound (convex_Icc a b)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this

/-! ## Lebesgue points -/

/-- `g` is integrable near `x` and averages of `|g - g x|` over closed balls about `x` tend to
zero. Integrability is part of the predicate: without it the averages are zero by convention. -/
def LebesguePoint (g : ℝ → ℝ) (x : ℝ) : Prop :=
  (∃ δ > 0, IntegrableOn g (Metric.closedBall x δ)) ∧
    Tendsto (fun δ => ⨍ y in Metric.closedBall x δ, |g y - g x|) (𝓝[>] 0) (𝓝 0)

/-- Normalized parabolic averages tend to the value. The averages are genuine wherever `g` is
integrable, which every use here assumes on a neighbourhood. -/
def ParabolicPoint (g : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h => 6 / h ^ 3 * parabolic g h x) (𝓝[>] 0) (𝓝 (g x))

/-- Almost every interior point is a Lebesgue point. -/
theorem ae_lebesguePoint {g : ℝ → ℝ} {α β : ℝ} (hg : IntegrableOn g (Icc α β)) :
    ∀ᵐ x ∂volume, x ∈ Ioo α β → LebesguePoint g x := by
  set g' := (Icc α β).indicator g
  have loc : LocallyIntegrable g' volume :=
    ((integrable_indicator_iff measurableSet_Icc).2 hg).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume loc 1] with x hx
    hxI
  have lim := hx (fun _ => x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun δ hδ => by
      rw [one_mul, id]
      exact Metric.mem_closedBall_self (le_of_lt hδ))
  have δpos : 0 < min (x - α) (β - x) := lt_min (by linarith [hxI.1]) (by linarith [hxI.2])
  refine ⟨⟨min (x - α) (β - x), δpos, hg.mono_set fun y hy => ?_⟩, lim.congr' ?_⟩
  · rw [Real.closedBall_eq_Icc] at hy
    exact ⟨by linarith [hy.1, min_le_left (x - α) (β - x)],
      by linarith [hy.2, min_le_right (x - α) (β - x)]⟩
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min (x - α) (β - x) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by linarith [hxI.1]) (by linarith [hxI.2])))
  filter_upwards [small] with δ hδ
  refine setAverage_congr_fun measurableSet_closedBall (ae_of_all _ fun y hy => ?_)
  rw [Real.closedBall_eq_Icc, id] at hy
  have hm : y ∈ Icc α β := ⟨by linarith [hy.1, min_le_left (x - α) (β - x)],
    by linarith [hy.2, min_le_right (x - α) (β - x)]⟩
  simp only [g', indicator_of_mem hm, indicator_of_mem (Ioo_subset_Icc_self hxI),
    Real.norm_eq_abs]

private theorem integral_kernel (h x : ℝ) :
    ∫ t in (x - h / 2)..(x + h / 2), (h ^ 2 / 4 - (t - x) ^ 2) = h ^ 3 / 6 := by
  have hc : Continuous fun t : ℝ => (t - x) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_sub (f := fun _ => h ^ 2 / 4) (g := fun t => (t - x) ^ 2)
      intervalIntegrable_const (hc.intervalIntegrable _ _),
    integral_sq_sub_center, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- At a Lebesgue point in the interior, `6 P_h g / h³ → g`. -/
theorem parabolicPoint_of_lebesguePoint {g : ℝ → ℝ} {α β x : ℝ}
    (hg : IntervalIntegrable g volume α β) (hx : x ∈ Ioo α β) (hL : LebesguePoint g x) :
    ParabolicPoint g x := by
  have half : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun h hh => by
        simp only [mem_Ioi] at hh ⊢
        linarith
  have lim : Tendsto (fun h : ℝ => 3 / 2 * ⨍ y in Metric.closedBall x (h / 2), |g y - g x|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hL.2.comp half).const_mul (3 / 2)
  rw [ParabolicPoint, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 2 * min (x - α) (β - x) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by
      have := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
      linarith))
  filter_upwards [small, self_mem_nhdsWithin] with h hsmall hpos
  simp only [mem_Ioi] at hpos
  have m1 := min_le_left (x - α) (β - x)
  have m2 := min_le_right (x - α) (β - x)
  have hα : α ≤ x - h / 2 := by linarith
  have hβ : x + h / 2 ≤ β := by linarith
  have hxh : x - h / 2 ≤ x + h / 2 := by linarith
  have sub : uIcc (x - h / 2) (x + h / 2) ⊆ uIcc α β := by
    rw [uIcc_of_le hxh, uIcc_of_le (hα.trans (hxh.trans hβ))]
    exact Icc_subset_Icc hα hβ
  have gi : IntervalIntegrable g volume (x - h / 2) (x + h / 2) := hg.mono_set sub
  have q : Continuous fun t : ℝ => h ^ 2 / 4 - (t - x) ^ 2 :=
    continuous_const.sub ((continuous_id.sub continuous_const).pow 2)
  have gq := gi.mul_continuousOn q.continuousOn
  have constq : IntervalIntegrable (fun t => g x * (h ^ 2 / 4 - (t - x) ^ 2)) volume
      (x - h / 2) (x + h / 2) := q.intervalIntegrable _ _ |>.const_mul _
  have diff : 6 / h ^ 3 * parabolic g h x - g x =
      6 / h ^ 3 * ∫ t in (x - h / 2)..(x + h / 2), (g t - g x) * (h ^ 2 / 4 - (t - x) ^ 2) := by
    have e : (fun t => (g t - g x) * (h ^ 2 / 4 - (t - x) ^ 2)) =
        fun t => g t * (h ^ 2 / 4 - (t - x) ^ 2) - g x * (h ^ 2 / 4 - (t - x) ^ 2) := by
      funext t
      ring
    rw [e, intervalIntegral.integral_sub gq constq, intervalIntegral.integral_const_mul,
      integral_kernel, parabolic]
    field_simp
  have absint : IntervalIntegrable (fun t => |g t - g x|) volume (x - h / 2) (x + h / 2) :=
    (gi.sub intervalIntegrable_const).abs
  have est : |∫ t in (x - h / 2)..(x + h / 2), (g t - g x) * (h ^ 2 / 4 - (t - x) ^ 2)| ≤
      ∫ t in (x - h / 2)..(x + h / 2), h ^ 2 / 4 * |g t - g x| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hxh (ae_of_all _ fun t ht => ?_)
      (absint.const_mul _)
    have ht' : t ∈ Icc (x - h / 2) (x + h / 2) := Ioc_subset_Icc_self ht
    have k0 : 0 ≤ h ^ 2 / 4 - (t - x) ^ 2 := by linarith [sq_le_of_mem ht']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg k0]
    have : h ^ 2 / 4 - (t - x) ^ 2 ≤ h ^ 2 / 4 := by linarith [sq_nonneg (t - x)]
    nlinarith [abs_nonneg (g t - g x)]
  have avg : ⨍ y in Metric.closedBall x (h / 2), |g y - g x| =
      (∫ t in (x - h / 2)..(x + h / 2), |g t - g x|) / h := by
    rw [setAverage_eq, Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hxh, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show x + h / 2 - (x - h / 2) = h by ring,
      inv_mul_eq_div]
  rw [Real.norm_eq_abs, diff, abs_mul, abs_of_pos (by positivity), avg]
  rw [intervalIntegral.integral_const_mul] at est
  calc 6 / h ^ 3 * |∫ t in (x - h / 2)..(x + h / 2), (g t - g x) * (h ^ 2 / 4 - (t - x) ^ 2)|
      ≤ 6 / h ^ 3 * (h ^ 2 / 4 * ∫ t in (x - h / 2)..(x + h / 2), |g t - g x|) := by gcongr
    _ = 3 / 2 * ((∫ t in (x - h / 2)..(x + h / 2), |g t - g x|) / h) := by
      field_simp
      ring

/-- Almost every interior point is a parabolic point. -/
theorem ae_parabolicPoint {g : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hg : IntervalIntegrable g volume α β) :
    ∀ᵐ x ∂volume, x ∈ Ioo α β → ParabolicPoint g x := by
  have hg' : IntegrableOn g (Icc α β) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ] at hg
    exact hg
  filter_upwards [ae_lebesguePoint hg'] with x hx hxI
  exact parabolicPoint_of_lebesguePoint hg hxI (hx hxI)

/-- Parabolic points are stable under linear combinations. -/
theorem ParabolicPoint.combine {g₁ g₂ : ℝ → ℝ} {α β x : ℝ} (c₁ c₂ : ℝ)
    (h₁ : IntervalIntegrable g₁ volume α β) (h₂ : IntervalIntegrable g₂ volume α β)
    (hx : x ∈ Ioo α β) (p₁ : ParabolicPoint g₁ x) (p₂ : ParabolicPoint g₂ x) :
    ParabolicPoint (fun t => c₁ * g₁ t + c₂ * g₂ t) x := by
  have lim := (p₁.const_mul c₁).add (p₂.const_mul c₂)
  refine lim.congr' ?_
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 2 * min (x - α) (β - x) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by
      have := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
      linarith))
  filter_upwards [small, self_mem_nhdsWithin] with h hsmall hpos
  simp only [mem_Ioi] at hpos
  have m1 := min_le_left (x - α) (β - x)
  have m2 := min_le_right (x - α) (β - x)
  have hα : α ≤ x - h / 2 := by linarith
  have hβ : x + h / 2 ≤ β := by linarith
  have hxh : x - h / 2 ≤ x + h / 2 := by linarith
  have sub : uIcc (x - h / 2) (x + h / 2) ⊆ uIcc α β := by
    rw [uIcc_of_le hxh, uIcc_of_le (hα.trans (hxh.trans hβ))]
    exact Icc_subset_Icc hα hβ
  have q : ContinuousOn (fun t : ℝ => h ^ 2 / 4 - (t - x) ^ 2) (uIcc (x - h / 2) (x + h / 2)) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have i₁ := ((h₁.mono_set sub).mul_continuousOn q).const_mul c₁
  have i₂ := ((h₂.mono_set sub).mul_continuousOn q).const_mul c₂
  have lin : parabolic (fun t => c₁ * g₁ t + c₂ * g₂ t) h x =
      c₁ * parabolic g₁ h x + c₂ * parabolic g₂ h x := by
    simp only [parabolic]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i₁ i₂]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [lin]
  ring

/-! ## Lipschitz bound at parabolic points -/

/-- At two interior parabolic points, `|g b - g a| ≤ 2 √3 C (b - a)`. -/
theorem abs_sub_le_of_parabolicPoint {g : ℝ → ℝ} {α β h₀ C : ℝ} (hg : SquareIntegrable g α β)
    (hC : 0 ≤ C) (hh₀ : 0 < h₀) (hosc : Oscillation g α β h₀ C) {a b : ℝ}
    (ha : a ∈ Ioo α β) (hb : b ∈ Ioo α β) (hab : a ≤ b) (pa : ParabolicPoint g a)
    (pb : ParabolicPoint g b) : |g b - g a| ≤ 2 * Real.sqrt 3 * C * (b - a) := by
  have lim := (pb.sub pa).abs
  refine le_of_tendsto lim ?_
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min h₀ (2 * min (a - α) (β - b)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hh₀ (by
      have := lt_min (sub_pos.2 ha.1) (sub_pos.2 hb.2)
      linarith)))
  filter_upwards [small, self_mem_nhdsWithin] with h hsmall hpos
  simp only [mem_Ioi] at hpos
  have m0 := min_le_left h₀ (2 * min (a - α) (β - b))
  have m0' := min_le_right h₀ (2 * min (a - α) (β - b))
  have m1 := min_le_left (a - α) (β - b)
  have m2 := min_le_right (a - α) (β - b)
  have est := parabolic_sub_le hg hC hosc hpos (by linarith) hab (by linarith) (by linarith)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc 6 / h ^ 3 * |parabolic g h b - parabolic g h a|
      ≤ 6 / h ^ 3 * (C * h ^ 3 / Real.sqrt 3 * (b - a)) := by gcongr
    _ = 2 * Real.sqrt 3 * C * (b - a) := by
      field_simp
      linear_combination (-2 * C * (b - a)) * s3

/-! ## Extension from a set of full measure -/

/-- A conull subset of a nondegenerate interval is dense in it. -/
theorem subset_closure_of_ae {D : Set ℝ} {α β : ℝ} (hαβ : α < β)
    (hD : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ D) : Icc α β ⊆ closure D := by
  intro s hs
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hno
  push Not at hno
  rw [ae_restrict_iff' measurableSet_Icc] at hD
  have null : volume {t : ℝ | ¬ (t ∈ Icc α β → t ∈ D)} = 0 := by
    rw [← ae_iff]
    exact hD
  set l := max α (s - ε)
  set u := min β (s + ε)
  have hlu : l < u := by
    simp only [l, u, max_lt_iff, lt_min_iff]
    exact ⟨⟨hαβ, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
  have sub : Ioo l u ⊆ {t : ℝ | ¬ (t ∈ Icc α β → t ∈ D)} := by
    intro t ht
    simp only [mem_setOf_eq, Classical.not_imp]
    refine ⟨⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩, fun htD => ?_⟩
    have h1 : s - ε < t := (le_max_right _ _).trans_lt ht.1
    have h2 : t < s + ε := ht.2.trans_le (min_le_right _ _)
    have := hno t htD
    rw [Real.dist_eq, abs_sub_comm] at this
    have : |t - s| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have := measure_mono_null sub null
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Squared Euclidean norm on pairs. -/
def sqNorm (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- A pair-valued function that is Euclidean `K`-Lipschitz on a conull subset of `[α, β]`
agrees there with a function that is Euclidean `K`-Lipschitz on all of `[α, β]`. -/
theorem exists_pair_extension {g : ℝ → ℝ × ℝ} {D : Set ℝ} {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) (hD : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ D)
    (hlip : ∀ s ∈ D, ∀ t ∈ D, sqNorm (g s - g t) ≤ K ^ 2 * (s - t) ^ 2) :
    ∃ u : ℝ → ℝ × ℝ, (∀ s ∈ Icc α β, ∀ t ∈ Icc α β, sqNorm (u s - u t) ≤ K ^ 2 * (s - t) ^ 2) ∧
      ∀ t ∈ D, u t = g t := by
  set K' : NNReal := ⟨K, hK⟩
  have c₁ : LipschitzOnWith K' (fun t => (g t).1) D := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have := hlip s hs t ht
    simp only [sqNorm, Prod.fst_sub, Prod.snd_sub] at this
    rw [Real.dist_eq, Real.dist_eq, show (K' : ℝ) = K from rfl]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hK (abs_nonneg _))
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg ((g s).2 - (g t).2)]
  have c₂ : LipschitzOnWith K' (fun t => (g t).2) D := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have := hlip s hs t ht
    simp only [sqNorm, Prod.fst_sub, Prod.snd_sub] at this
    rw [Real.dist_eq, Real.dist_eq, show (K' : ℝ) = K from rfl]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hK (abs_nonneg _))
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg ((g s).1 - (g t).1)]
  obtain ⟨u₁, l₁, e₁⟩ := c₁.extend_real
  obtain ⟨u₂, l₂, e₂⟩ := c₂.extend_real
  set u : ℝ → ℝ × ℝ := fun t => (u₁ t, u₂ t)
  have onD : ∀ t ∈ D, u t = g t := fun t ht => Prod.ext (e₁ ht).symm (e₂ ht).symm
  refine ⟨u, ?_, onD⟩
  have closed : IsClosed {p : ℝ × ℝ | sqNorm (u p.1 - u p.2) ≤ K ^ 2 * (p.1 - p.2) ^ 2} := by
    refine isClosed_le ?_ ?_
    · simp only [sqNorm, u, Prod.fst_sub, Prod.snd_sub]
      exact ((l₁.continuous.comp continuous_fst).sub (l₁.continuous.comp continuous_snd)).pow 2
        |>.add (((l₂.continuous.comp continuous_fst).sub
          (l₂.continuous.comp continuous_snd)).pow 2)
    · exact continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2)
  have sub : D ×ˢ D ⊆ {p : ℝ × ℝ | sqNorm (u p.1 - u p.2) ≤ K ^ 2 * (p.1 - p.2) ^ 2} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [mem_setOf_eq, onD s hs, onD t ht]
    exact hlip s hs t ht
  have cl := closure_minimal sub closed
  rw [closure_prod_eq] at cl
  intro s hs t ht
  exact cl (show (s, t) ∈ closure D ×ˢ closure D from
    ⟨subset_closure_of_ae hαβ hD hs, subset_closure_of_ae hαβ hD ht⟩)

/-! ## Headline theorems -/

/-- **R3, scalar.** Let `α < β`, `0 < h₀` and `0 ≤ C`. If `g` is square integrable on `[α, β]`
and on every subinterval `[s, s + h] ⊆ [α, β]` with `0 < h ≤ h₀` its squared deviation from the
mean is at most `C² h³`, then `g` agrees almost everywhere on `[α, β]` with a `2 √3 C`-Lipschitz
function. -/
theorem lipschitz_of_oscillation {g : ℝ → ℝ} {α β h₀ C : ℝ} (hαβ : α < β)
    (hg : IntervalIntegrable g volume α β)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume α β) (hC : 0 ≤ C) (hh₀ : 0 < h₀)
    (hosc : ∀ s h, 0 < h → h ≤ h₀ → α ≤ s → s + h ≤ β →
      ∫ t in s..s + h, (g t - (∫ u in s..s + h, g u) / h) ^ 2 ≤ C ^ 2 * h ^ 3) :
    ∃ u : ℝ → ℝ, (∀ s t, |u s - u t| ≤ 2 * Real.sqrt 3 * C * |s - t|) ∧
      ∀ᵐ t ∂volume.restrict (Icc α β), g t = u t := by
  have sq : SquareIntegrable g α β := ⟨hg, hg2⟩
  have osc' : Oscillation g α β h₀ C := hosc
  set K := 2 * Real.sqrt 3 * C
  have hK : 0 ≤ K := by positivity
  set D := {x ∈ Ioo α β | ParabolicPoint g x}
  have hD : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ D := by
    have endpoints : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ Ioo α β := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(volume : Measure ℝ).ae_ne α, (volume : Measure ℝ).ae_ne β] with t h1 h2 ht
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
    filter_upwards [endpoints, ae_restrict_of_ae (ae_parabolicPoint hαβ.le hg)] with t h1 h2
    exact ⟨h1, h2 h1⟩
  have lipD : LipschitzOnWith ⟨K, hK⟩ g D := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    show |g s - g t| ≤ K * |s - t|
    rcases le_total t s with hts | hst
    · have := abs_sub_le_of_parabolicPoint sq hC hh₀ osc' ht.1 hs.1 hts ht.2 hs.2
      rwa [abs_of_nonneg (sub_nonneg.2 hts)]
    · have := abs_sub_le_of_parabolicPoint sq hC hh₀ osc' hs.1 ht.1 hst hs.2 ht.2
      rw [abs_sub_comm (g s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 hst)]
      exact this
  obtain ⟨u, hu, eq⟩ := lipD.extend_real
  refine ⟨u, fun s t => ?_, hD.mono fun t ht => eq ht⟩
  have := hu.dist_le_mul s t
  rwa [Real.dist_eq, Real.dist_eq] at this

/-- Pair oscillation: the two component oscillations together are at most `C² h³`. -/
def PairOscillation (g : ℝ → ℝ × ℝ) (α β h₀ C : ℝ) : Prop :=
  ∀ s h, 0 < h → h ≤ h₀ → α ≤ s → s + h ≤ β →
    osc (fun t => (g t).1) s h + osc (fun t => (g t).2) s h ≤ C ^ 2 * h ^ 3

private theorem osc_combine {g₁ g₂ : ℝ → ℝ} {s h : ℝ} (hh : 0 < h) (d₁ d₂ : ℝ)
    (h₁ : SquareIntegrable g₁ s (s + h)) (h₂ : SquareIntegrable g₂ s (s + h)) :
    osc (fun t => d₁ * g₁ t + d₂ * g₂ t) s h ≤ (d₁ ^ 2 + d₂ ^ 2) * (osc g₁ s h + osc g₂ s h) := by
  have mean_eq :
      mean (fun t => d₁ * g₁ t + d₂ * g₂ t) s h = d₁ * mean g₁ s h + d₂ * mean g₂ s h := by
    simp only [mean]
    rw [intervalIntegral.integral_add (h₁.int.const_mul _) (h₂.int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have dev (g : ℝ → ℝ) (hg : SquareIntegrable g s (s + h)) (c : ℝ) :
      IntervalIntegrable (fun t => (g t - c) ^ 2) volume s (s + h) := by
    have e : (fun t => (g t - c) ^ 2) = fun t => g t ^ 2 - 2 * c * g t + c ^ 2 := by
      funext t
      ring
    rw [e]
    exact (hg.sq.sub (hg.int.const_mul _)).add intervalIntegrable_const
  have di₁ := dev g₁ h₁ (mean g₁ s h)
  have di₂ := dev g₂ h₂ (mean g₂ s h)
  simp only [osc]
  rw [mean_eq, ← intervalIntegral.integral_add di₁ di₂, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ((di₁.add di₂).const_mul _)
    fun t _ => ?_
  · have e : (fun t => (d₁ * g₁ t + d₂ * g₂ t - (d₁ * mean g₁ s h + d₂ * mean g₂ s h)) ^ 2) =
        fun t => (d₁ * (g₁ t - mean g₁ s h) + d₂ * (g₂ t - mean g₂ s h)) ^ 2 := by
      funext t
      ring
    rw [e]
    have i₁ := di₁.const_mul (2 * d₁ ^ 2)
    have i₂ := di₂.const_mul (2 * d₂ ^ 2)
    refine ((i₁.add i₂)).mono_fun ?_ (ae_of_all _ fun t => ?_)
    · have m₁ : AEStronglyMeasurable g₁ (volume.restrict (Ι s (s + h))) := by
        have := h₁.int
        rw [intervalIntegrable_iff] at this
        exact this.aestronglyMeasurable
      have m₂ : AEStronglyMeasurable g₂ (volume.restrict (Ι s (s + h))) := by
        have := h₂.int
        rw [intervalIntegrable_iff] at this
        exact this.aestronglyMeasurable
      exact (((m₁.sub aestronglyMeasurable_const).const_mul d₁).add
        ((m₂.sub aestronglyMeasurable_const).const_mul d₂)).pow 2
    · simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (d₁ * (g₁ t - mean g₁ s h) - d₂ * (g₂ t - mean g₂ s h))]
  · nlinarith [sq_nonneg (d₁ * (g₂ t - mean g₂ s h) - d₂ * (g₁ t - mean g₁ s h))]

/-- Core of the pair version: a Euclidean bound at interior parabolic points of both
components. -/
theorem pair_sub_le {g : ℝ → ℝ × ℝ} {α β h₀ C : ℝ}
    (h₁ : SquareIntegrable (fun t => (g t).1) α β) (h₂ : SquareIntegrable (fun t => (g t).2) α β)
    (hC : 0 ≤ C) (hh₀ : 0 < h₀) (hosc : PairOscillation g α β h₀ C) {a b : ℝ}
    (ha : a ∈ Ioo α β) (hb : b ∈ Ioo α β) (hab : a ≤ b)
    (pa₁ : ParabolicPoint (fun t => (g t).1) a) (pa₂ : ParabolicPoint (fun t => (g t).2) a)
    (pb₁ : ParabolicPoint (fun t => (g t).1) b) (pb₂ : ParabolicPoint (fun t => (g t).2) b) :
    sqNorm (g b - g a) ≤ (2 * Real.sqrt 3 * C) ^ 2 * (b - a) ^ 2 := by
  set d := g b - g a
  set n := Real.sqrt (sqNorm d)
  have hn : n ^ 2 = sqNorm d := Real.sq_sqrt (by simp only [sqNorm]; positivity)
  set φ : ℝ → ℝ := fun t => d.1 * (g t).1 + d.2 * (g t).2
  have φsq : SquareIntegrable φ α β := by
    refine ⟨(h₁.int.const_mul _).add (h₂.int.const_mul _), ?_⟩
    have e : (fun t => φ t ^ 2) = fun t => d.1 ^ 2 * (g t).1 ^ 2 +
        2 * (d.1 * d.2) * ((g t).1 * (g t).2) + d.2 ^ 2 * (g t).2 ^ 2 := by
      funext t
      simp only [φ]
      ring
    rw [e]
    exact ((h₁.sq.const_mul _).add ((intervalIntegrable_mul h₁.int h₂.int h₁.sq h₂.sq).const_mul
      _)).add (h₂.sq.const_mul _)
  have φosc : Oscillation φ α β h₀ (n * C) := by
    intro s h hh hh₀' hα hβ
    have sub : uIcc s (s + h) ⊆ uIcc α β := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc hα hβ
    have := osc_combine hh d.1 d.2 (h₁.mono sub) (h₂.mono sub)
    have pair := hosc s h hh hh₀' hα hβ
    calc osc φ s h ≤ (d.1 ^ 2 + d.2 ^ 2) * (osc (fun t => (g t).1) s h +
          osc (fun t => (g t).2) s h) := this
      _ ≤ (d.1 ^ 2 + d.2 ^ 2) * (C ^ 2 * h ^ 3) := by gcongr
      _ = (n * C) ^ 2 * h ^ 3 := by rw [mul_pow, hn]; simp only [sqNorm]; ring
  have pa := ParabolicPoint.combine d.1 d.2 h₁.int h₂.int ha pa₁ pa₂
  have pb := ParabolicPoint.combine d.1 d.2 h₁.int h₂.int hb pb₁ pb₂
  have core := abs_sub_le_of_parabolicPoint φsq (by positivity) hh₀ φosc ha hb hab pa pb
  have val : φ b - φ a = sqNorm d := by
    simp only [φ, sqNorm, d, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [val, abs_of_nonneg (by simp only [sqNorm]; positivity), ← hn] at core
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · have : 0 ≤ (2 * Real.sqrt 3 * C) ^ 2 * (b - a) ^ 2 := by positivity
    rw [← hn, ← h0]
    simpa using this
  · have : n ≤ 2 * Real.sqrt 3 * C * (b - a) := by
      have : n * n ≤ n * (2 * Real.sqrt 3 * C * (b - a)) := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    rw [← hn]
    have : 0 ≤ 2 * Real.sqrt 3 * C * (b - a) := hn0.trans this
    nlinarith

/-- **R3, pairs.** Let `α < β`, `0 ≤ C`, and both components of `g` be square integrable on
`[α, β]`. Suppose that for every `C' > C` there is a scale `h₀ > 0` such that on every subinterval
`[s, s + h] ⊆ [α, β]` with `0 < h ≤ h₀` the summed squared deviations of the components from
their means are at most `C'² h³`. Then `g` agrees almost everywhere on `[α, β]` with a function
that is Euclidean `2 √3 C`-Lipschitz on `[α, β]`. -/
theorem pair_lipschitz_of_oscillation {g : ℝ → ℝ × ℝ} {α β C : ℝ} (hαβ : α < β)
    (h₁ : IntervalIntegrable (fun t => (g t).1) volume α β)
    (h₂ : IntervalIntegrable (fun t => (g t).2) volume α β)
    (h₁₂ : IntervalIntegrable (fun t => (g t).1 ^ 2) volume α β)
    (h₂₂ : IntervalIntegrable (fun t => (g t).2 ^ 2) volume α β) (hC : 0 ≤ C)
    (hosc : ∀ C' > C, ∃ h₀ > 0, ∀ s h, 0 < h → h ≤ h₀ → α ≤ s → s + h ≤ β →
      (∫ t in s..s + h, ((g t).1 - (∫ u in s..s + h, (g u).1) / h) ^ 2) +
        (∫ t in s..s + h, ((g t).2 - (∫ u in s..s + h, (g u).2) / h) ^ 2) ≤ C' ^ 2 * h ^ 3) :
    ∃ u : ℝ → ℝ × ℝ, (∀ s ∈ Icc α β, ∀ t ∈ Icc α β,
        (u s - u t).1 ^ 2 + (u s - u t).2 ^ 2 ≤ (2 * Real.sqrt 3 * C) ^ 2 * (s - t) ^ 2) ∧
      ∀ᵐ t ∂volume.restrict (Icc α β), g t = u t := by
  set K := 2 * Real.sqrt 3 * C
  have hK : 0 ≤ K := by positivity
  set D := {x ∈ Ioo α β | ParabolicPoint (fun t => (g t).1) x ∧
    ParabolicPoint (fun t => (g t).2) x}
  have hD : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ D := by
    have endpoints : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ Ioo α β := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(volume : Measure ℝ).ae_ne α, (volume : Measure ℝ).ae_ne β] with t a1 a2 ht
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm a1), lt_of_le_of_ne ht.2 a2⟩
    filter_upwards [endpoints, ae_restrict_of_ae (ae_parabolicPoint hαβ.le h₁),
      ae_restrict_of_ae (ae_parabolicPoint hαβ.le h₂)] with t e p q
    exact ⟨e, p e, q e⟩
  have sq₁ : SquareIntegrable (fun t => (g t).1) α β := ⟨h₁, h₁₂⟩
  have sq₂ : SquareIntegrable (fun t => (g t).2) α β := ⟨h₂, h₂₂⟩
  have lip : ∀ s ∈ D, ∀ t ∈ D, sqNorm (g s - g t) ≤ K ^ 2 * (s - t) ^ 2 := by
    have one {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
        sqNorm (g b - g a) ≤ K ^ 2 * (b - a) ^ 2 := by
      refine le_of_forall_gt_imp_ge_of_dense fun X hX => ?_
      by_contra hlt
      push Not at hlt
      -- `hlt : X < sqNorm (g b - g a)`, impossible for `C'` close to `C`.
      have hba : 0 < (b - a) ^ 2 ∨ b = a := by
        rcases hab.lt_or_eq with h | h
        · exact Or.inl (by positivity)
        · exact Or.inr h.symm
      rcases hba with hba | hba
      · obtain ⟨C', hC', small⟩ : ∃ C' > C, (2 * Real.sqrt 3 * C') ^ 2 * (b - a) ^ 2 < X := by
          have cont : Continuous fun c : ℝ => (2 * Real.sqrt 3 * c) ^ 2 * (b - a) ^ 2 := by
            fun_prop
          have ev := (cont.tendsto C).eventually (gt_mem_nhds hX)
          obtain ⟨c, hcC, hc⟩ := ev.exists_gt
          exact ⟨c, hcC, hc⟩
        obtain ⟨h₀, hh₀, hosc'⟩ := hosc C' hC'
        have := pair_sub_le sq₁ sq₂ (hC.trans hC'.le) hh₀ hosc' ha.1 hb.1 hab ha.2.1 ha.2.2
          hb.2.1 hb.2.2
        linarith
      · subst hba
        simp only [sub_self, sqNorm, Prod.fst_zero, Prod.snd_zero] at hlt
        norm_num at hlt hX
        linarith
    intro s hs t ht
    rcases le_total t s with hts | hst
    · exact one ht hs hts
    · have := one hs ht hst
      have e1 : sqNorm (g s - g t) = sqNorm (g t - g s) := by
        simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [e1]
      nlinarith [this]
  obtain ⟨u, hu, eq⟩ := exists_pair_extension hαβ hK hD lip
  exact ⟨u, fun s hs t ht => hu s hs t ht, hD.mono fun t ht => (eq t ht).symm⟩

/-! ## Sharpness of the constant -/

/-- The identity has oscillation constant exactly `1 / (2 √3)` on every interval. -/
theorem id_oscillation (s h : ℝ) (hh : 0 < h) :
    ∫ t in s..s + h, (t - (∫ u in s..s + h, u) / h) ^ 2 = (1 / (2 * Real.sqrt 3)) ^ 2 * h ^ 3 := by
  have hmean : (∫ u in s..s + h, u) / h = (s + h / 2) := by
    rw [integral_id]
    field_simp
    ring
  rw [hmean]
  have := integral_sq_sub_center h (s + h / 2)
  rw [show s + h / 2 - h / 2 = s by ring, show s + h / 2 + h / 2 = s + h by ring] at this
  rw [this, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- **R3, sharpness.** No constant below `2 √3` works: the identity on `[0, 1]` satisfies the
hypothesis with `C = 1 / (2 √3)` at every scale, and a function agreeing with it almost
everywhere on `[0, 1]` cannot be `K C`-Lipschitz for `K < 2 √3`. -/
theorem constant_sharp {K : ℝ} (hK : K < 2 * Real.sqrt 3) :
    (∀ s h, 0 < h → ∫ t in s..s + h, (t - (∫ u in s..s + h, u) / h) ^ 2 =
      (1 / (2 * Real.sqrt 3)) ^ 2 * h ^ 3) ∧
    ¬ ∃ u : ℝ → ℝ, (∀ s t, |u s - u t| ≤ K * (1 / (2 * Real.sqrt 3)) * |s - t|) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t = u t := by
  refine ⟨fun s h hh => id_oscillation s h hh, ?_⟩
  rintro ⟨u, hu, eq⟩
  have s3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hk : K * (1 / (2 * Real.sqrt 3)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact hK
  have dense := subset_closure_of_ae (D := {t | t = u t}) zero_lt_one eq
  -- Two distinct points of agreement contradict the Lipschitz bound.
  have h0 : (0 : ℝ) ∈ closure {t | t = u t} := dense ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ closure {t | t = u t} := dense ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, hp, dp⟩ := Metric.mem_closure_iff.1 h0 (1 / 3) (by norm_num)
  obtain ⟨q, hq, dq⟩ := Metric.mem_closure_iff.1 h1 (1 / 3) (by norm_num)
  rw [Real.dist_eq, abs_lt] at dp dq
  have := hu q p
  rw [← hp, ← hq] at this
  have hpq : 0 < |q - p| := abs_pos.2 (by intro h; linarith [dp.1, dp.2, dq.1, dq.2])
  nlinarith [abs_nonneg (q - p)]

/-- The report's constant `4 √2` also works; it is at least the sharp `2 √3`. -/
theorem lipschitz_of_oscillation_report {g : ℝ → ℝ} {α β h₀ C : ℝ} (hαβ : α < β)
    (hg : IntervalIntegrable g volume α β)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume α β) (hC : 0 ≤ C) (hh₀ : 0 < h₀)
    (hosc : ∀ s h, 0 < h → h ≤ h₀ → α ≤ s → s + h ≤ β →
      ∫ t in s..s + h, (g t - (∫ u in s..s + h, g u) / h) ^ 2 ≤ C ^ 2 * h ^ 3) :
    ∃ u : ℝ → ℝ, (∀ s t, |u s - u t| ≤ 4 * Real.sqrt 2 * C * |s - t|) ∧
      ∀ᵐ t ∂volume.restrict (Icc α β), g t = u t := by
  obtain ⟨u, hu, eq⟩ := lipschitz_of_oscillation hαβ hg hg2 hC hh₀ hosc
  have le : 2 * Real.sqrt 3 ≤ 4 * Real.sqrt 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, h3, h2]
    norm_num
  refine ⟨u, fun s t => (hu s t).trans ?_, eq⟩
  gcongr

end

end Navier.Semantics.MeanOscillation

/-- info: 'Navier.Semantics.MeanOscillation.lipschitz_of_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MeanOscillation.lipschitz_of_oscillation

/-- info: 'Navier.Semantics.MeanOscillation.pair_lipschitz_of_oscillation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MeanOscillation.pair_lipschitz_of_oscillation

/-- info: 'Navier.Semantics.MeanOscillation.constant_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MeanOscillation.constant_sharp

/-- info: 'Navier.Semantics.MeanOscillation.lipschitz_of_oscillation_report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MeanOscillation.lipschitz_of_oscillation_report
