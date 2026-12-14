import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Chord
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Strict convexity in the slope: non-unique minimizers, and a face-touching arc

`Family.comparison` takes a family continuous in `C¹`, the tangency rule and one good member;
the meeting bounds also take agreement of the route with the family member between meetings.
For minimizing chords, uniqueness of fixed-endpoint minimizers together with optimality of
subroutes is one way to obtain that agreement, and endpoint stability gives the continuity.
Joint convexity gives the midpoint inequality and its equality case; the report gets uniqueness
from that equality case with ellipticity of `G` and a Gronwall argument, and continuity from a
separate equicontinuity estimate. Neither is proved here, and joint convexity alone gives
neither (the singular form `(v₁ + v₂)²` is jointly convex and constant on progress velocities).

Strict convexity in the slope alone does not give uniqueness. `F(s, y, w) = w² + y(1 - y)` is
polynomial and strictly convex in `w` (`F_yy = -2`, so not jointly convex). In the strip
`0 ≤ y ≤ 1` over `[0, 2π]`, with ends `y(0) = 0` and `y(2π) = 1`,
`w² + y(1 - y) ≥ 2w√(y(1 - y)) = (G ∘ y)'` with `G(u) = ∫₀ᵘ 2√(t(1 - t)) dt`, so every `C¹`
graph costs at least `G(1)`. Equality holds iff `y' = √(y(1 - y))`, which a graph meets by
waiting on a face: `y = (1 - cos(clamp(s - t₀)))/2`, `clamp u = max 0 (min π u)`, rides
`y = 0` until `t₀`, rises in time `π`, then rides `y = 1`. The choices `t₀ = 0` and `t₀ = π` give
two distinct minimizers (`not_slopeConvexUnique`).

An arc that touches a face can be met three times. `g = (1 - cos 8s)/256` lies in the strip,
has `R_g = 1 - 2g - 2g'' ≥ 1/2`, and meets the minimizer with `t₀ = π`, which rides `y = 0` on
`[0, π]`, at `π/4`, `π/2` and `3π/4` (`not_slopeConvexTwoMeetings`). The arc leaves the report's
class (interior arcs with `0 < g' < 1`). For arcs inside the open strip this example gives no
three meetings: such an arc meets the route only on the rise, where `z = y - g` obeys
`z'' + z = R_g/2`, and a Sturm argument over the rise, of length `π`, allows at most two zeros
(not mechanized). Whether a minimizing route can meet an interior strict-residual arc with
`0 < g' < 1` three times without joint convexity is not settled here.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set Filter Topology Real

/-- Strict convexity in the slope makes fixed-endpoint minimizers unique: for an integrand
strictly convex in `w` and analytic in `(s, y, w)` (`ContDiff ℝ ⊤`; the polynomial witness
refutes the smooth version too), two `C¹` graphs in the strip `0 ≤ y ≤ 1` over `[0, L]` with
the same ends, each costing no more than every such graph, coincide. -/
def SlopeConvexUnique : Prop :=
  ∀ (F : ℝ → ℝ → ℝ → ℝ) (L : ℝ),
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) →
    (∀ s y, StrictConvexOn ℝ univ (F s y)) →
    ∀ y₁ y₁' y₂ y₂' : ℝ → ℝ,
      (∀ s ∈ Icc 0 L, HasDerivAt y₁ (y₁' s) s) → ContinuousOn y₁' (Icc 0 L) →
      (∀ s ∈ Icc 0 L, y₁ s ∈ Icc 0 1) →
      (∀ s ∈ Icc 0 L, HasDerivAt y₂ (y₂' s) s) → ContinuousOn y₂' (Icc 0 L) →
      (∀ s ∈ Icc 0 L, y₂ s ∈ Icc 0 1) →
      y₁ 0 = y₂ 0 → y₁ L = y₂ L →
      (∀ y y' : ℝ → ℝ, (∀ s ∈ Icc 0 L, HasDerivAt y (y' s) s) → ContinuousOn y' (Icc 0 L) →
        (∀ s ∈ Icc 0 L, y s ∈ Icc 0 1) → y 0 = y₁ 0 → y L = y₁ L →
        (∫ s in (0)..L, F s (y₁ s) (y₁' s)) ≤ ∫ s in (0)..L, F s (y s) (y' s)) →
      (∀ y y' : ℝ → ℝ, (∀ s ∈ Icc 0 L, HasDerivAt y (y' s) s) → ContinuousOn y' (Icc 0 L) →
        (∀ s ∈ Icc 0 L, y s ∈ Icc 0 1) → y 0 = y₂ 0 → y L = y₂ L →
        (∫ s in (0)..L, F s (y₂ s) (y₂' s)) ≤ ∫ s in (0)..L, F s (y s) (y' s)) →
      ∀ s ∈ Icc 0 L, y₁ s = y₂ s

namespace SlopeConvex

/-- `w² + y(1 - y)`. -/
def F (_s y w : ℝ) : ℝ := w ^ 2 + y * (1 - y)

/-- `G(u) = ∫₀ᵘ 2√(t(1 - t)) dt`. -/
noncomputable def G (u : ℝ) : ℝ := ∫ t in (0)..u, 2 * √(t * (1 - t))

theorem G_hasDerivAt (u : ℝ) : HasDerivAt G (2 * √(u * (1 - u))) u :=
  (Continuous.integral_hasStrictDerivAt (f := fun t => 2 * √(t * (1 - t)))
    (by fun_prop) 0 u).hasDerivAt

/-- `F ≥ (G ∘ y)'` pointwise in the strip. -/
theorem F_ge {y w : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 2 * √(y * (1 - y)) * w ≤ F 0 y w := by
  have hW : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
  have := Real.sq_sqrt hW
  unfold F
  nlinarith [sq_nonneg (w - √(y * (1 - y)))]

/-- Every `C¹` graph in the strip costs at least `G(y L) - G(y 0)`. -/
theorem cost_ge {L : ℝ} (hL : 0 ≤ L) {y y' : ℝ → ℝ} (hy : ∀ s ∈ Icc 0 L, HasDerivAt y (y' s) s)
    (hy' : ContinuousOn y' (Icc 0 L)) (hs : ∀ s ∈ Icc 0 L, y s ∈ Icc 0 1) :
    G (y L) - G (y 0) ≤ ∫ s in (0)..L, F s (y s) (y' s) := by
  have hyc : ContinuousOn y (Icc 0 L) := fun s h => (hy s h).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ uIcc 0 L, HasDerivAt (fun s => G (y s)) (2 * √(y s * (1 - y s)) * y' s) s :=
    fun s h => (G_hasDerivAt (y s)).comp s (hy s (by rwa [uIcc_of_le hL] at h))
  have hi1 : IntervalIntegrable (fun s => 2 * √(y s * (1 - y s)) * y' s) MeasureTheory.volume 0 L :=
    (((by fun_prop : Continuous fun u : ℝ => 2 * √(u * (1 - u))).comp_continuousOn hyc).mul
      hy').intervalIntegrable_of_Icc hL
  have hi2 : IntervalIntegrable (fun s => F s (y s) (y' s)) MeasureTheory.volume 0 L :=
    ((hy'.pow 2).add (hyc.mul (continuousOn_const.sub hyc))).intervalIntegrable_of_Icc hL
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1]
  exact intervalIntegral.integral_mono_on hL hi1 hi2 fun s h => F_ge (hs s h)

/-- `max 0 (min π u)`. -/
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min π u)

/-- Waits on `y = 0` until `t₀`, rises in time `π`, waits on `y = 1`. -/
noncomputable def path (t₀ s : ℝ) : ℝ := (1 - cos (clamp (s - t₀))) / 2

noncomputable def path' (t₀ s : ℝ) : ℝ := sin (clamp (s - t₀)) / 2

theorem clamp_mem (u : ℝ) : clamp u ∈ Icc 0 π :=
  ⟨le_max_left _ _, max_le pi_pos.le (min_le_left _ _)⟩

theorem clamp_low {u : ℝ} (h : u ≤ 0) : clamp u = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clamp_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π) : clamp u = u := by
  rw [clamp, min_eq_right h1, max_eq_right h0]

theorem clamp_high {u : ℝ} (h : π ≤ u) : clamp u = π := by
  rw [clamp, min_eq_left h, max_eq_right pi_pos.le]

theorem path_low {t₀ x : ℝ} (h : x ≤ t₀) : path t₀ x = 0 := by
  rw [path, clamp_low (by linarith), cos_zero]; norm_num

theorem path_high {t₀ x : ℝ} (h : t₀ + π ≤ x) : path t₀ x = 1 := by
  rw [path, clamp_high (by linarith), cos_pi]; norm_num

theorem path_mid {t₀ x : ℝ} (h0 : t₀ ≤ x) (h1 : x ≤ t₀ + π) :
    path t₀ x = (1 - cos (x - t₀)) / 2 := by
  rw [path, clamp_mid (by linarith) (by linarith)]

theorem path'_low {t₀ x : ℝ} (h : x ≤ t₀) : path' t₀ x = 0 := by
  rw [path', clamp_low (by linarith), sin_zero, zero_div]

theorem path'_high {t₀ x : ℝ} (h : t₀ + π ≤ x) : path' t₀ x = 0 := by
  rw [path', clamp_high (by linarith), sin_pi, zero_div]

/-- The rise `(1 - cos(s - t₀))/2` has slope `sin(s - t₀)/2`. -/
theorem rise_hasDerivAt (t₀ s : ℝ) :
    HasDerivAt (fun s => (1 - cos (s - t₀)) / 2) (sin (s - t₀) / 2) s := by
  have := (((hasDerivAt_id' s).sub_const t₀).cos.const_sub 1).div_const 2
  simpa using this

theorem path_hasDerivAt (t₀ s : ℝ) : HasDerivAt (path t₀) (path' t₀ s) s := by
  have e0 : ∀ x, x ≤ t₀ → path t₀ x = 0 := fun x h => path_low h
  have e1 : ∀ x, t₀ + π ≤ x → path t₀ x = 1 := fun x h => path_high h
  have em : ∀ x, t₀ ≤ x → x ≤ t₀ + π → path t₀ x = (1 - cos (x - t₀)) / 2 :=
    fun x h0 h1 => path_mid h0 h1
  rcases lt_trichotomy s t₀ with h | rfl | h
  · rw [path'_low h.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds h] with x hx using e0 x hx.le)
  · rw [path'_low le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const s _ (0 : ℝ)).congr (fun x hx => e0 x hx) (e0 s le_rfl)
    · have := (rise_hasDerivAt s s).hasDerivWithinAt (s := Ici s)
      rw [sub_self, sin_zero, zero_div] at this
      refine this.congr_of_eventuallyEq ?_ (em s le_rfl (by linarith [pi_pos]))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
        (by linarith [pi_pos] : s < s + π))] with x hx hx'
      exact em x hx hx'.le
  · rcases lt_trichotomy s (t₀ + π) with h' | rfl | h'
    · have hv : path' t₀ s = sin (s - t₀) / 2 := by
        rw [path', clamp_mid (by linarith) (by linarith)]
      rw [hv]
      exact (rise_hasDerivAt t₀ s).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds h h'] with x hx using em x hx.1.le hx.2.le)
    · rw [path'_high le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
      refine HasDerivWithinAt.union ?_ ?_
      · have := (rise_hasDerivAt t₀ (t₀ + π)).hasDerivWithinAt (s := Iic (t₀ + π))
        rw [add_sub_cancel_left, sin_pi, zero_div] at this
        refine this.congr_of_eventuallyEq ?_ (em _ (by linarith [pi_pos]) le_rfl)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
          (by linarith [pi_pos] : t₀ < t₀ + π))] with x hx hx'
        exact em x (le_of_lt hx') hx
      · exact (hasDerivWithinAt_const _ _ (1 : ℝ)).congr (fun x hx => e1 x hx) (e1 _ le_rfl)
    · rw [path'_high h'.le]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds h'] with x hx using e1 x hx.le)

theorem path_mem (t₀ s : ℝ) : path t₀ s ∈ Icc 0 1 := by
  unfold path
  constructor <;> linarith [neg_one_le_cos (clamp (s - t₀)), cos_le_one (clamp (s - t₀))]

/-- Along the waiting path `y' = √(y(1 - y))`, so `F = (G ∘ y)'` pointwise. -/
theorem path_slope (t₀ s : ℝ) : path' t₀ s = √(path t₀ s * (1 - path t₀ s)) := by
  have hs : 0 ≤ sin (clamp (s - t₀)) :=
    sin_nonneg_of_nonneg_of_le_pi (clamp_mem _).1 (clamp_mem _).2
  have e : path t₀ s * (1 - path t₀ s) = (sin (clamp (s - t₀)) / 2) ^ 2 := by
    simp only [path]
    nlinarith [sin_sq_add_cos_sq (clamp (s - t₀))]
  rw [e, Real.sqrt_sq (by positivity), path']

theorem path_cost {t₀ L : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ + π ≤ L) :
    ∫ s in (0)..L, F s (path t₀ s) (path' t₀ s) = G 1 - G 0 := by
  have hd : ∀ s ∈ uIcc 0 L, HasDerivAt (fun s => G (path t₀ s))
      (2 * √(path t₀ s * (1 - path t₀ s)) * path' t₀ s) s :=
    fun s _ => (G_hasDerivAt _).comp s (path_hasDerivAt t₀ s)
  have hc : Continuous (path' t₀) := by unfold path' clamp; fun_prop
  have hcy : Continuous (path t₀) := by unfold path clamp; fun_prop
  have hi : IntervalIntegrable (fun s => 2 * √(path t₀ s * (1 - path t₀ s)) * path' t₀ s)
      MeasureTheory.volume 0 L := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ s, F s (path t₀ s) (path' t₀ s) =
      2 * √(path t₀ s * (1 - path t₀ s)) * path' t₀ s := fun s => by
    have hW : 0 ≤ path t₀ s * (1 - path t₀ s) :=
      mul_nonneg (path_mem t₀ s).1 (by linarith [(path_mem t₀ s).2])
    have h2 : path' t₀ s ^ 2 = path t₀ s * (1 - path t₀ s) := by
      rw [path_slope, Real.sq_sqrt hW]
    rw [F, ← path_slope]
    linear_combination -h2
  simp_rw [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [path_low h0, path_high h1]


/-- The waiting paths with `0 ≤ t₀ ≤ L - π` minimize among `C¹` strip graphs with their ends. -/
theorem path_le {t₀ L : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ t₀) (h1 : t₀ + π ≤ L) {y y' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc 0 L, HasDerivAt y (y' s) s) (hy' : ContinuousOn y' (Icc 0 L))
    (hs : ∀ s ∈ Icc 0 L, y s ∈ Icc 0 1) (e0 : y 0 = path t₀ 0) (eL : y L = path t₀ L) :
    (∫ s in (0)..L, F s (path t₀ s) (path' t₀ s)) ≤ ∫ s in (0)..L, F s (y s) (y' s) := by
  rw [path_cost h0 h1]
  have := cost_ge hL hy hy' hs
  rwa [e0, eL, path_low h0, path_high h1] at this

theorem F_strictConvexOn (s y : ℝ) : StrictConvexOn ℝ univ (F s y) :=
  (Even.strictConvexOn_pow (n := 2) even_two two_ne_zero).add_const (y * (1 - y))

theorem F_contDiff : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := by
  unfold F; fun_prop

theorem path'_continuousOn (t₀ L : ℝ) : ContinuousOn (path' t₀) (Icc 0 L) := by
  unfold path' clamp; fun_prop

/-- `deriv` of `ω ↦ ω² + c`. -/
theorem deriv_sq_add (c w : ℝ) : deriv (fun ω => ω ^ 2 + c) w = 2 * w := by
  have := ((hasDerivAt_pow 2 w).add_const c).deriv
  rw [this]
  push_cast
  ring

/-- The residual of `w² + y(1 - y)`: `R_g = 1 - 2g - 2g''`. -/
theorem residual_F (g g' g'' : ℝ → ℝ) (s : ℝ) :
    residual F g g' g'' s = 1 - 2 * g s - 2 * g'' s := by
  have hy : deriv (fun η => g' s ^ 2 + η * (1 - η)) (g s) = 1 - 2 * g s := by
    have h : HasDerivAt (fun η => g' s ^ 2 + η * (1 - η)) (1 - 2 * g s) (g s) :=
      ((HasDerivAt.mul (hasDerivAt_id' (g s)) ((hasDerivAt_id' (g s)).const_sub 1)).const_add
        (g' s ^ 2)).congr_deriv (by ring)
    exact h.deriv
  have hw : deriv (fun ω' => 2 * ω') (g' s) = 2 := by
    rw [((hasDerivAt_id' (g' s)).const_mul 2).deriv]
    ring
  simp only [residual, F, deriv_sq_add, deriv_const', hy, hw]
  ring

/-- The arc `(1 - cos 8s)/256`. -/
noncomputable def arc (s : ℝ) : ℝ := (1 - cos (8 * s)) / 256

theorem arc_hasDerivAt (s : ℝ) : HasDerivAt arc (sin (8 * s) / 32) s := by
  have := ((((hasDerivAt_id' s).const_mul 8).cos).const_sub 1).div_const 256
  refine this.congr_deriv ?_
  ring

theorem arc'_hasDerivAt (s : ℝ) :
    HasDerivAt (fun s => sin (8 * s) / 32) (cos (8 * s) / 4) s := by
  have := (((hasDerivAt_id' s).const_mul 8).sin).div_const 32
  refine this.congr_deriv ?_
  ring

theorem arc_mem (s : ℝ) : arc s ∈ Icc 0 1 := by
  unfold arc
  constructor <;> linarith [neg_one_le_cos (8 * s), cos_le_one (8 * s)]

theorem arc_residual (s : ℝ) :
    1 / 2 ≤ residual F arc (fun s => sin (8 * s) / 32) (fun s => cos (8 * s) / 4) s := by
  rw [residual_F]
  unfold arc
  nlinarith [cos_le_one (8 * s)]

theorem arc_zero (n : ℕ) : arc (n * π / 4) = 0 := by
  have : 8 * (n * π / 4) = (n : ℝ) * (2 * π) := by ring
  rw [arc, this, cos_nat_mul_two_pi]
  norm_num

end SlopeConvex

/-- K7, partial: strict convexity in the slope, without joint convexity, does not make
fixed-endpoint minimizers unique. -/
theorem not_slopeConvexUnique : ¬ SlopeConvexUnique := by
  intro H
  have hL : (0 : ℝ) ≤ 2 * π := by positivity
  have hd := fun t₀ s (_ : s ∈ Icc (0 : ℝ) (2 * π)) => SlopeConvex.path_hasDerivAt t₀ s
  have hm := fun t₀ s (_ : s ∈ Icc (0 : ℝ) (2 * π)) => SlopeConvex.path_mem t₀ s
  have p00 : SlopeConvex.path 0 0 = SlopeConvex.path π 0 := by
    rw [SlopeConvex.path_low le_rfl, SlopeConvex.path_low pi_pos.le]
  have pLL : SlopeConvex.path 0 (2 * π) = SlopeConvex.path π (2 * π) := by
    rw [SlopeConvex.path_high (by linarith [pi_pos]), SlopeConvex.path_high (by linarith)]
  have := H SlopeConvex.F (2 * π) SlopeConvex.F_contDiff SlopeConvex.F_strictConvexOn
    (SlopeConvex.path 0) (SlopeConvex.path' 0) (SlopeConvex.path π) (SlopeConvex.path' π)
    (hd 0) (SlopeConvex.path'_continuousOn 0 _) (hm 0) (hd π) (SlopeConvex.path'_continuousOn π _)
    (hm π) p00 pLL
    (fun y y' hy hy' hs e0 eL => SlopeConvex.path_le hL le_rfl (by linarith [pi_pos]) hy hy' hs
      e0 eL)
    (fun y y' hy hy' hs e0 eL => SlopeConvex.path_le hL pi_pos.le (by linarith) hy hy' hs
      e0 eL)
    (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
  have a1 : SlopeConvex.path 0 (π / 2) = 1 / 2 := by
    rw [SlopeConvex.path, sub_zero, SlopeConvex.clamp_mid (by positivity) (by linarith [pi_pos]),
      cos_pi_div_two]
    norm_num
  have a2 : SlopeConvex.path π (π / 2) = 0 := SlopeConvex.path_low (by linarith [pi_pos])
  rw [a1, a2] at this
  norm_num at this

/-- K7, partial: strict convexity in the slope, without joint convexity, keeps a minimizing
route to at most two meetings with a strict-residual `C²` arc in the closed strip `0 ≤ g ≤ 1`.
The report's class of comparison arcs is narrower (interior, `0 < g' < 1`). -/
def SlopeConvexTwoMeetings : Prop :=
  ∀ (F : ℝ → ℝ → ℝ → ℝ) (L : ℝ),
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) →
    (∀ s y, StrictConvexOn ℝ univ (F s y)) →
    ∀ y y' : ℝ → ℝ,
      (∀ s ∈ Icc 0 L, HasDerivAt y (y' s) s) → ContinuousOn y' (Icc 0 L) →
      (∀ s ∈ Icc 0 L, y s ∈ Icc 0 1) →
      (∀ u u' : ℝ → ℝ, (∀ s ∈ Icc 0 L, HasDerivAt u (u' s) s) → ContinuousOn u' (Icc 0 L) →
        (∀ s ∈ Icc 0 L, u s ∈ Icc 0 1) → u 0 = y 0 → u L = y L →
        (∫ s in (0)..L, F s (y s) (y' s)) ≤ ∫ s in (0)..L, F s (u s) (u' s)) →
    ∀ g g' g'' : ℝ → ℝ, (∀ s ∈ Icc 0 L, HasDerivAt g (g' s) s) →
      (∀ s ∈ Icc 0 L, HasDerivAt g' (g'' s) s) → ContinuousOn g'' (Icc 0 L) →
      (∀ s ∈ Icc 0 L, g s ∈ Icc 0 1) →
      (∀ s ∈ Icc 0 L, 0 < residual F g g' g'' s) →
      ¬ ∃ p q r, 0 ≤ p ∧ p < q ∧ q < r ∧ r ≤ L ∧ y p = g p ∧ y q = g q ∧ y r = g r

/-- The minimizer that rides `y = 0` on `[0, π]` meets the face-touching arc `(1 - cos 8s)/256`,
whose residual is at least `1/2`, at `π/4`, `π/2` and `3π/4`. -/
theorem not_slopeConvexTwoMeetings : ¬ SlopeConvexTwoMeetings := by
  intro H
  have hL : (0 : ℝ) ≤ 2 * π := by positivity
  refine H SlopeConvex.F (2 * π) SlopeConvex.F_contDiff SlopeConvex.F_strictConvexOn
    (SlopeConvex.path π) (SlopeConvex.path' π) (fun s _ => SlopeConvex.path_hasDerivAt π s)
    (SlopeConvex.path'_continuousOn π _) (fun s _ => SlopeConvex.path_mem π s)
    (fun u u' hu hu' hs e0 eL => SlopeConvex.path_le hL pi_pos.le (by linarith) hu hu' hs e0 eL)
    SlopeConvex.arc (fun s => sin (8 * s) / 32) (fun s => cos (8 * s) / 4)
    (fun s _ => SlopeConvex.arc_hasDerivAt s) (fun s _ => SlopeConvex.arc'_hasDerivAt s)
    (by fun_prop : Continuous fun s : ℝ => cos (8 * s) / 4).continuousOn
    (fun s _ => SlopeConvex.arc_mem s)
    (fun s _ => lt_of_lt_of_le (by norm_num) (SlopeConvex.arc_residual s)) ?_
  have hp := pi_pos
  refine ⟨(1 : ℕ) * π / 4, (2 : ℕ) * π / 4, (3 : ℕ) * π / 4, by positivity, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · rw [SlopeConvex.arc_zero, SlopeConvex.path_low (by push_cast; linarith)]
  · rw [SlopeConvex.arc_zero, SlopeConvex.path_low (by push_cast; linarith)]
  · rw [SlopeConvex.arc_zero, SlopeConvex.path_low (by push_cast; linarith)]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
