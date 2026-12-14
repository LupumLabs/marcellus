import Max.Remeshing.RemeshingQuadraticEnvelope
import Max.Remeshing.RemeshingQuadraticEnvelopeWord
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Signed pullback rows from convex operator equalities

The state variance is the PSD slack. The same multiplier is used in every
piece, so the signed part cancels linearly.
-/

namespace Max.ImplicitEulerPullbackHull

open RemeshingQuadraticEnvelope
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

variable {H P L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def payoff (g x : H) (lam : ℝ) : ℝ := ‖x‖ ^ 2 + 2 * lam * ⟪g, x⟫_ℝ

variable [Fintype P]

/-- The slack of a convex pullback row is a sum of squared state differences. -/
theorem payoff_variance (T : P → Module.End ℝ H) (w : P → ℝ) (hw : ∑ j, w j = 1)
    (g x : H) (lam : ℝ) :
    (∑ j, w j * payoff g (T j x) lam) =
      payoff g ((∑ j, w j • T j) x) lam +
        ∑ j, w j * ‖T j x - (∑ i, w i • T i) x‖ ^ 2 := by
  let z := (∑ j, w j • T j) x
  change _ = payoff g z lam + ∑ j, w j * ‖T j x - z‖ ^ 2
  have hz : (∑ j, w j • T j x) = z := by simp [z, LinearMap.sum_apply]
  have hcross : (∑ j, w j * ⟪T j x, z⟫_ℝ) = ‖z‖ ^ 2 := by
    simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] using
      congrArg (fun v => ⟪v, z⟫_ℝ) hz
  have hread : (∑ j, w j * ⟪g, T j x⟫_ℝ) = ⟪g, z⟫_ℝ := by
    simpa only [inner_sum, real_inner_smul_right] using congrArg (fun v => ⟪g, v⟫_ℝ) hz
  have hvar : (∑ j, w j * ‖T j x - z‖ ^ 2) = (∑ j, w j * ‖T j x‖ ^ 2) - ‖z‖ ^ 2 := by
    calc
      _ = ∑ j, (w j * ‖T j x‖ ^ 2 - 2 * (w j * ⟪T j x, z⟫_ℝ) + w j * ‖z‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
          ← Finset.sum_mul, hw]
        ring
  calc
    _ = (∑ j, w j * ‖T j x‖ ^ 2) + (2 * lam) * ∑ j, w j * ⟪g, T j x⟫_ℝ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [payoff]
      ring
    _ = _ := by rw [hread, hvar, payoff]; ring

/-- An exact successor equality provides a convex row for every multiplier. -/
noncomputable def pullbackRow (T : P → Module.End ℝ H) (g : H) (U : Module.End ℝ H)
    (w : P → ℝ) (hn : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) (hU : U = ∑ j, w j • T j) :
    ConvexRow (fun j (y : H × ℝ) => payoff g (T j y.1) y.2) (fun y => payoff g (U y.1) y.2) where
  weight := w
  weight_nonneg := hn
  sum_weight := hw
  slack y := ∑ j, w j * ‖T j y.1 - U y.1‖ ^ 2
  slack_nonneg y := Finset.sum_nonneg fun j _ => mul_nonneg (hn j) (sq_nonneg _)
  identity y := by rw [hU]; exact payoff_variance T w hw g y.1 y.2

/-- Right closure and an independently checked cap bound every chronological word. -/
theorem read_sq_le_of_rightClosure [Nonempty P] (T : P → Module.End ℝ H) (g : H)
    (step : L → Module.End ℝ H) (anchor : P) (hanchor : T anchor = LinearMap.id) {c : ℝ}
    (cap : ∀ j x lam, payoff g (T j x) lam ≤ payoff g x lam + c * lam ^ 2)
    (weight : L → P → P → ℝ) (hn : ∀ l j k, 0 ≤ weight l j k)
    (hw : ∀ l j, ∑ k, weight l j k = 1)
    (closed : ∀ l j, (T j).comp (step l) = ∑ k, weight l j k • T k) (w : List L) (x : H) :
    (⟪g, run (fun l y => step l y) w x⟫_ℝ - ⟪g, x⟫_ℝ) ^ 2 ≤
      c * (‖x‖ ^ 2 - ‖run (fun l y => step l y) w x‖ ^ 2) := by
  refine read_sq_le_of_word (fun l y => step l y) (fun j y lam => payoff g (T j y) lam)
    (fun y => ‖y‖ ^ 2) (fun y => ⟪g, y⟫_ℝ) ?_ ?_ ?_ w x
  · intro l j y lam
    let row := pullbackRow T g ((T j).comp (step l)) (weight l j) (hn l j) (hw l j) (closed l j)
    have bound := row.le_maxValue (y, lam)
    simpa [maxValue, Finset.le_sup'_iff, LinearMap.comp_apply] using bound
  · intro j y lam
    exact cap j y lam
  · intro y lam
    exact ⟨anchor, by simp [hanchor, payoff]⟩

/-- The forward Euler difference has a nonnegative quadratic correction. -/
theorem forward_step_payoff (g x v : H) (lam h : ℝ) :
    payoff g (x - h • v) lam - payoff g x lam =
      -2 * h * (⟪x, v⟫_ℝ + lam * ⟪g, v⟫_ℝ) + h ^ 2 * ‖v‖ ^ 2 := by
  simp only [payoff, norm_sub_sq_real, real_inner_smul_right, inner_sub_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- A shorter forward step uses the same multiplier and an identity weight. -/
theorem forward_step_payoff_le (g x v : H) (lam h : ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    payoff g (x - (θ * h) • v) lam ≤
      (1 - θ) * payoff g x lam + θ * payoff g (x - h • v) lam := by
  have slack :
      (1 - θ) * payoff g x lam + θ * payoff g (x - h • v) lam -
        payoff g (x - (θ * h) • v) lam = θ * (1 - θ) * h ^ 2 * ‖v‖ ^ 2 := by
    linear_combination θ * forward_step_payoff g x v lam h - forward_step_payoff g x v lam (θ * h)
  apply sub_nonneg.mp
  rw [slack]
  exact mul_nonneg (mul_nonneg (mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)) (sq_nonneg h)) (sq_nonneg _)

/-- At every active piece a checked positive forward step bounds the directional derivative. -/
theorem active_derivative_nonpos (T V : Module.End ℝ H) (g x : H) (lam : ℝ) {h : ℝ}
    (hh : 0 < h) (descent : payoff g (T (x - h • V x)) lam ≤ payoff g (T x) lam) :
    -2 * (⟪T x, T (V x)⟫_ℝ + lam * ⟪g, T (V x)⟫_ℝ) ≤ 0 := by
  rw [map_sub, map_smul, ← sub_nonpos, forward_step_payoff] at descent
  have hquad := mul_nonneg (sq_nonneg h) (sq_nonneg ‖T (V x)‖)
  apply nonpos_of_mul_nonpos_left _ hh
  nlinarith only [descent, hquad]

/-- info: 'Max.ImplicitEulerPullbackHull.read_sq_le_of_rightClosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_rightClosure

end Max.ImplicitEulerPullbackHull
