import Mathlib.Analysis.SpecialFunctions.Sqrt
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Panels

/-!
The fixed algebraic model has metric `G(x) = diag(g(x₁), g(x₂)) / 2` with
`g(s) = 1 + 1/(1+s)`. Above `s = -1` its scalar Lagrangian `F(s, v) = g(s) v²` is convex at
midpoints, so the diagonal average of two coordinates costs no more than the pair, and `F`
exceeds its affine support by at least `(v - v₀)²`.

A slab clock is a scalar path of constant metric speed `c`, written as the slab ODE
`s' = c √((1+s)/(2+s))`. Its velocity has the explicit derivatives `c²/(2(s+2)²)`,
`-c³√(s+1)/(s+2)^(7/2)` and `c⁴(6s+5)/(2(s+2)⁵)`; on the first slab the last is at least
`16/225`. The clocks are constructed in `Existence`.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap

noncomputable section

/-- Diagonal entry of the model metric, up to the factor `1/2`. -/
def metric (s : ℝ) : ℝ := 1 + 1 / (1 + s)

/-- Scalar Lagrangian `F(s, v) = g(s) v²`. -/
def lagrangian (s v : ℝ) : ℝ := metric s * v ^ 2

theorem one_le_metric {s : ℝ} (hs : -1 < s) : 1 ≤ metric s := by
  have h : 0 < 1 / (1 + s) := one_div_pos.mpr (by linarith)
  unfold metric
  linarith

theorem lagrangian_nonneg {s : ℝ} (hs : -1 < s) (v : ℝ) : 0 ≤ lagrangian s v :=
  mul_nonneg (zero_le_one.trans (one_le_metric hs)) (sq_nonneg v)

/-- **L6.** Joint convexity at the diagonal average, for coordinates above `-1`. -/
theorem lagrangian_average_le {x₁ x₂ : ℝ} (h₁ : -1 < x₁) (h₂ : -1 < x₂) (v₁ v₂ : ℝ) :
    lagrangian ((x₁ + x₂) / 2) ((v₁ + v₂) / 2) ≤ (lagrangian x₁ v₁ + lagrangian x₂ v₂) / 2 := by
  have ha₁ : 0 < 1 + x₁ := by linarith
  have ha₂ : 0 < 1 + x₂ := by linarith
  have hA : (1 + x₁) + (1 + x₂) ≠ 0 := by positivity
  have hB : 1 + (x₁ + x₂) / 2 ≠ 0 := by linarith
  have key : v₁ ^ 2 / (1 + x₁) + v₂ ^ 2 / (1 + x₂) - (v₁ + v₂) ^ 2 / ((1 + x₁) + (1 + x₂)) =
      (v₁ * (1 + x₂) - v₂ * (1 + x₁)) ^ 2 / ((1 + x₁) * (1 + x₂) * ((1 + x₁) + (1 + x₂))) := by
    field_simp
    ring
  have hk : 0 ≤ (v₁ * (1 + x₂) - v₂ * (1 + x₁)) ^ 2 /
      ((1 + x₁) * (1 + x₂) * ((1 + x₁) + (1 + x₂))) := by positivity
  have e : lagrangian ((x₁ + x₂) / 2) ((v₁ + v₂) / 2) =
      ((v₁ + v₂) / 2) ^ 2 + (v₁ + v₂) ^ 2 / ((1 + x₁) + (1 + x₂)) / 2 := by
    have hm : 1 + (x₁ + x₂) / 2 = ((1 + x₁) + (1 + x₂)) / 2 := by ring
    unfold lagrangian metric
    rw [hm, one_div_div]
    ring
  have e₁ : lagrangian x₁ v₁ = v₁ ^ 2 + v₁ ^ 2 / (1 + x₁) := by unfold lagrangian metric; ring
  have e₂ : lagrangian x₂ v₂ = v₂ ^ 2 + v₂ ^ 2 / (1 + x₂) := by unfold lagrangian metric; ring
  have hsq : ((v₁ + v₂) / 2) ^ 2 ≤ (v₁ ^ 2 + v₂ ^ 2) / 2 := by nlinarith [sq_nonneg (v₁ - v₂)]
  rw [e, e₁, e₂]
  linarith

/-- Support remainder of `v²`. -/
theorem square_remainder (v v₀ : ℝ) : v ^ 2 - (v₀ ^ 2 + 2 * v₀ * (v - v₀)) = (v - v₀) ^ 2 := by
  ring

/-- Support remainder of the perspective `v²/a` at `(a₀, v₀)`. -/
theorem perspective_remainder {a a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (v v₀ : ℝ) :
    v ^ 2 / a - (v₀ ^ 2 / a₀ - v₀ ^ 2 / a₀ ^ 2 * (a - a₀) + 2 * v₀ / a₀ * (v - v₀)) =
      (v - v₀ * a / a₀) ^ 2 / a := by
  field_simp
  ring

/-- **L7.** `F` exceeds its affine support at `(s₀, v₀)` by at least `(v - v₀)²`. The
partial derivatives are `F_s = -v₀²/(1+s₀)²` and `F_v = 2 g(s₀) v₀`. -/
theorem lagrangian_support {s s₀ : ℝ} (hs : -1 < s) (hs₀ : -1 < s₀) (v v₀ : ℝ) :
    (v - v₀) ^ 2 ≤ lagrangian s v - (lagrangian s₀ v₀ - v₀ ^ 2 / (1 + s₀) ^ 2 * (s - s₀) +
      2 * metric s₀ * v₀ * (v - v₀)) := by
  have ha : 0 < 1 + s := by linarith
  have ha₀ : 0 < 1 + s₀ := by linarith
  have hp := perspective_remainder ha ha₀ v v₀
  have hn : 0 ≤ (v - v₀ * (1 + s) / (1 + s₀)) ^ 2 / (1 + s) := by positivity
  have e : lagrangian s v - (lagrangian s₀ v₀ - v₀ ^ 2 / (1 + s₀) ^ 2 * (s - s₀) +
      2 * metric s₀ * v₀ * (v - v₀)) = (v - v₀) ^ 2 + (v ^ 2 / (1 + s) - (v₀ ^ 2 / (1 + s₀) -
        v₀ ^ 2 / (1 + s₀) ^ 2 * ((1 + s) - (1 + s₀)) + 2 * v₀ / (1 + s₀) * (v - v₀))) := by
    unfold lagrangian metric
    ring
  rw [e, hp]
  linarith

/-- Speed profile `√((1+s)/(2+s)) = 1/√g(s)` of constant metric speed. -/
def profile (s : ℝ) : ℝ := √((1 + s) / (2 + s))

theorem profile_sq {s : ℝ} (hs : -1 < s) : profile s ^ 2 = (1 + s) / (2 + s) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem profile_pos {s : ℝ} (hs : -1 < s) : 0 < profile s :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

theorem metric_mul_profile_sq {s : ℝ} (hs : -1 < s) : metric s * profile s ^ 2 = 1 := by
  have h₁ : 1 + s ≠ 0 := by linarith
  have h₂ : 2 + s ≠ 0 := by linarith
  rw [profile_sq hs]
  unfold metric
  field_simp
  ring

/-- **L8** data for the scalar optimum on the slab `[a, b]`: end values `sa`, `sb` and the
slab ODE `s' = c √((1+s)/(2+s))`, with one-sided derivatives at the slab ends. Where
`s > -1` this is constant metric speed `g(s) s'² = c²` (`lagrangian_eq`); an increasing slab
starting above `-1` stays there (`speed_pos_and_mem`). -/
structure SlabClock (a b sa sb : ℝ) where
  speed : ℝ
  clock : ℝ → ℝ
  start : clock a = sa
  stop : clock b = sb
  hasDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt clock (speed * profile (clock t)) (Icc a b) t

namespace SlabClock

variable {a b sa sb : ℝ} (S : SlabClock a b sa sb)

/-- The reference velocity `s*'`. -/
def velocity (t : ℝ) : ℝ := S.speed * profile (S.clock t)

theorem continuousOn : ContinuousOn S.clock (Icc a b) := fun t ht =>
  (S.hasDeriv t ht).continuousWithinAt

theorem hasDerivAt {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt S.clock (S.velocity t) t :=
  (S.hasDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- An increasing slab has positive metric speed and stays between its end values. -/
theorem speed_pos_and_mem (hab : a < b) (hs : sa < sb) :
    0 < S.speed ∧ ∀ t ∈ Icc a b, S.clock t ∈ Icc sa sb := by
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope S.clock S.velocity hab S.continuousOn
    fun t ht => S.hasDerivAt ht
  have hpos : 0 < S.velocity ξ := by
    rw [hslope, S.start, S.stop]
    exact div_pos (sub_pos.mpr hs) (sub_pos.mpr hab)
  have hc : 0 < S.speed := lt_of_not_ge fun h =>
    hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))
  refine ⟨hc, fun t ht => ?_⟩
  have mono : MonotoneOn S.clock (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) S.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht ⊢
        exact (S.hasDerivAt ht).hasDerivWithinAt)
      (fun t _ => mul_nonneg hc.le (Real.sqrt_nonneg _))
  have h₁ := mono (left_mem_Icc.mpr hab.le) ht ht.1
  have h₂ := mono ht (right_mem_Icc.mpr hab.le) ht.2
  rw [S.start] at h₁
  rw [S.stop] at h₂
  exact ⟨h₁, h₂⟩

/-- Constant metric speed `F(s*, s*') = c²` where `s* > -1`. -/
theorem lagrangian_eq {t : ℝ} (hs : -1 < S.clock t) :
    lagrangian (S.clock t) (S.velocity t) = S.speed ^ 2 := by
  have h := metric_mul_profile_sq hs
  unfold lagrangian velocity
  linear_combination S.speed ^ 2 * h

theorem hasDerivWithinAt_profile {t : ℝ} (ht : t ∈ Icc a b) (hs : -1 < S.clock t) :
    HasDerivWithinAt (fun t => profile (S.clock t)) (S.speed / (2 * (S.clock t + 2) ^ 2))
      (Icc a b) t := by
  have d := S.hasDeriv t ht
  have h₁ : 1 + S.clock t ≠ 0 := by linarith
  have h₂ : 2 + S.clock t ≠ 0 := by linarith
  have h₂' : S.clock t + 2 ≠ 0 := by linarith
  have hp := (profile_pos hs).ne'
  refine (((d.const_add 1).fun_div (d.const_add 2) h₂).sqrt (div_ne_zero h₁ h₂)).congr_deriv ?_
  unfold profile at hp ⊢
  field_simp
  ring

/-- `s*'' = c²/(2(s*+2)²)`. -/
theorem hasDerivWithinAt_velocity {t : ℝ} (ht : t ∈ Icc a b) (hs : -1 < S.clock t) :
    HasDerivWithinAt S.velocity (S.speed ^ 2 / (2 * (S.clock t + 2) ^ 2)) (Icc a b) t :=
  ((S.hasDerivWithinAt_profile ht hs).const_mul S.speed).congr_deriv (by ring)

/-- `s*''' = -c³ √((1+s*)/(2+s*)) / (s*+2)³`. -/
theorem hasDerivWithinAt_accel {t : ℝ} (ht : t ∈ Icc a b) (hs : -1 < S.clock t) :
    HasDerivWithinAt (fun t => S.speed ^ 2 / (2 * (S.clock t + 2) ^ 2))
      (-(S.speed ^ 3 * profile (S.clock t) / (S.clock t + 2) ^ 3)) (Icc a b) t := by
  have d := S.hasDeriv t ht
  have h₂ : 2 * (S.clock t + 2) ^ 2 ≠ 0 := by
    have : 0 < S.clock t + 2 := by linarith
    positivity
  have h₃ : S.clock t + 2 ≠ 0 := by linarith
  refine ((hasDerivWithinAt_const t _ (S.speed ^ 2)).fun_div
    (((d.add_const 2).fun_pow 2).const_mul 2) h₂).congr_deriv ?_
  field_simp
  ring

/-- `s*'''' = c⁴(6s*+5)/(2(s*+2)⁵)`. -/
theorem hasDerivWithinAt_jerk {t : ℝ} (ht : t ∈ Icc a b) (hs : -1 < S.clock t) :
    HasDerivWithinAt (fun t => -(S.speed ^ 3 * profile (S.clock t) / (S.clock t + 2) ^ 3))
      (S.speed ^ 4 * (6 * S.clock t + 5) / (2 * (S.clock t + 2) ^ 5)) (Icc a b) t := by
  have d := S.hasDeriv t ht
  have h₃ : (S.clock t + 2) ^ 3 ≠ 0 := by
    have : 0 < S.clock t + 2 := by linarith
    positivity
  have h₁ : S.clock t + 2 ≠ 0 := by linarith
  have h₂ : 2 + S.clock t ≠ 0 := by linarith
  have hP2 := profile_sq hs
  refine (((S.hasDerivWithinAt_profile ht hs).const_mul (S.speed ^ 3)).fun_div
    ((d.add_const 2).fun_pow 3) h₃).fun_neg.congr_deriv ?_
  calc
    _ = -S.speed ^ 4 / (2 * (S.clock t + 2) ^ 5) +
        3 * S.speed ^ 4 * profile (S.clock t) ^ 2 / (S.clock t + 2) ^ 4 := by
      field_simp
      ring
    _ = -S.speed ^ 4 / (2 * (S.clock t + 2) ^ 5) +
        3 * S.speed ^ 4 * ((1 + S.clock t) / (2 + S.clock t)) / (S.clock t + 2) ^ 4 := by
      rw [hP2]
    _ = _ := by
      rw [show 2 + S.clock t = S.clock t + 2 by ring]
      field_simp
      ring

/-- The report's form of the third derivative: `-c³√(s+1)/(s+2)^(7/2)`. -/
theorem accel_eq {s : ℝ} (hs : -1 < s) (c : ℝ) :
    -(c ^ 3 * profile s / (s + 2) ^ 3) = -(c ^ 3 * √(s + 1) / √(s + 2) ^ 7) := by
  have h₂ : 0 < √(s + 2) := Real.sqrt_pos.mpr (by linarith)
  have h7 : √(s + 2) ^ 7 = √(s + 2) * (s + 2) ^ 3 := by
    rw [show (7 : ℕ) = 1 + 2 * 3 by rfl, pow_add, pow_mul, Real.sq_sqrt (by linarith), pow_one]
  rw [profile, Real.sqrt_div (by linarith), h7, add_comm 1 s, add_comm 2 s]
  field_simp

/-- The first slab: `0 → 1/2` on `[0, 1/2]`. Its metric speed satisfies `c² ≥ 5/3`. -/
theorem speed_sq_ge (S : SlabClock 0 (1 / 2) 0 (1 / 2)) : 5 / 3 ≤ S.speed ^ 2 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope S.clock S.velocity (by norm_num)
    S.continuousOn fun t ht => S.hasDerivAt ht
  obtain ⟨-, hmem⟩ := S.speed_pos_and_mem (by norm_num) (by norm_num)
  have hs := hmem ξ (Ioo_subset_Icc_self hξ)
  rw [S.start, S.stop] at hslope
  have hone : S.speed * profile (S.clock ξ) = 1 := by
    rw [← velocity, hslope]
    norm_num
  have hP2 := profile_sq (s := S.clock ξ) (by linarith [hs.1])
  have hle : (1 + S.clock ξ) / (2 + S.clock ξ) ≤ 3 / 5 := by
    rw [div_le_div_iff₀ (by linarith [hs.1]) (by norm_num)]
    linarith [hs.2]
  have hsq : S.speed ^ 2 * profile (S.clock ξ) ^ 2 = 1 := by rw [← mul_pow, hone, one_pow]
  rw [hP2] at hsq
  nlinarith [sq_nonneg S.speed]

end SlabClock

/-- The bend bound: `c² ≥ 5/3` and `0 ≤ s ≤ 1/2` give `c⁴(6s+5)/(2(s+2)⁵) ≥ 16/225`. -/
theorem jerk_lower {c s : ℝ} (hc : 5 / 3 ≤ c ^ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) :
    16 / 225 ≤ c ^ 4 * (6 * s + 5) / (2 * (s + 2) ^ 5) := by
  rw [le_div_iff₀ (by positivity)]
  have h5 : (s + 2) ^ 5 ≤ (5 / 2) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hc4 : (5 / 3) ^ 2 ≤ c ^ 4 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by norm_num) hc 2
  have h6 : c ^ 4 * 5 ≤ c ^ 4 * (6 * s + 5) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

namespace SlabClock

variable (S : SlabClock 0 (1 / 2) 0 (1 / 2))

private theorem first_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    S.clock t ∈ Icc (0 : ℝ) (1 / 2) :=
  (S.speed_pos_and_mem (by norm_num) (by norm_num)).2 t ht

private theorem first_above {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : -1 < S.clock t := by
  linarith [(S.first_mem ht).1]

/-- **L8.** The first slab velocity bends at rate at least `16/225`: its third derivative is
`c⁴(6s*+5)/(2(s*+2)⁵)`. -/
def firstBend : Bend S.velocity (16 / 225) 0 (1 / 2) where
  d1 t := S.speed ^ 2 / (2 * (S.clock t + 2) ^ 2)
  d2 t := -(S.speed ^ 3 * profile (S.clock t) / (S.clock t + 2) ^ 3)
  d3 t := S.speed ^ 4 * (6 * S.clock t + 5) / (2 * (S.clock t + 2) ^ 5)
  continuous t ht := (S.hasDerivWithinAt_velocity ht (S.first_above ht)).continuousWithinAt
  continuous1 t ht := (S.hasDerivWithinAt_accel ht (S.first_above ht)).continuousWithinAt
  continuous2 t ht := (S.hasDerivWithinAt_jerk ht (S.first_above ht)).continuousWithinAt
  deriv1 t ht := (S.hasDerivWithinAt_velocity (Ioo_subset_Icc_self ht)
    (S.first_above (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  deriv2 t ht := (S.hasDerivWithinAt_accel (Ioo_subset_Icc_self ht)
    (S.first_above (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  deriv3 t ht := (S.hasDerivWithinAt_jerk (Ioo_subset_Icc_self ht)
    (S.first_above (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  integrable3 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine (continuousOn_const.mul ((continuousOn_const.mul S.continuousOn).add
      continuousOn_const)).div (continuousOn_const.mul ((S.continuousOn.add
        continuousOn_const).pow 5)) fun t ht => ?_
    have : 0 < S.clock t + 2 := by linarith [S.first_above ht]
    positivity
  lower t ht := jerk_lower S.speed_sq_ge (S.first_mem (Ioo_subset_Icc_self ht)).1
    (S.first_mem (Ioo_subset_Icc_self ht)).2

end SlabClock

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap
