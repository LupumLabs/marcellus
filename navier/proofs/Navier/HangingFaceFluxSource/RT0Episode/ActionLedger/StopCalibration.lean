import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance

/-! # A velocity jump at the timed contact

Constant metric `G = I/8` on `[0, 1]`, level `x₁ = 1/2` reached at `τ = 1/4`, endpoints
`(0, 0)` and `(1, 1)`. Cauchy and Schwarz on the first coordinate of each slab and on the second
coordinate of the whole interval give `7/24`. The bound is an identity with a sum of squared
rate defects, so a competitor at that price has rates `(2, 1)` and `(2/3, 1)` almost everywhere
and is the two-chord route, whose velocity jumps at `τ`. The class only asks for absolute
continuity, the endpoints, the contact equation and integrable action; it contains the landed
class (state set, forward rates, strict prefix), and the two-chord route lies in the latter.
A throughflow RT₀ cell of constant mass `2` realizes `G`, so the statements also hold for the
landed action `PotentialLower.action`.
-/

open MeasureTheory Set
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration

open PotentialLower (Coord rate AC Cell action)

noncomputable section

/-! ## Squared rate defects -/

theorem defect_integrable {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hsq : IntervalIntegrable (fun t => deriv f t ^ 2) volume a b) :
    IntervalIntegrable (fun t => (deriv f t - c) ^ 2) volume a b := by
  have e : (fun t => (deriv f t - c) ^ 2) =
      fun t => (deriv f t ^ 2 - 2 * c * deriv f t) + c ^ 2 := by
    funext t
    ring
  rw [e]
  exact (hsq.sub (hf.intervalIntegrable_deriv.const_mul _)).add intervalIntegrable_const

/-- `∫ (f' - c)² = ∫ f'² - 2c (f b - f a) + c² (b - a)` for absolutely continuous `f`. -/
theorem integral_defect {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hsq : IntervalIntegrable (fun t => deriv f t ^ 2) volume a b) :
    ∫ t in a..b, (deriv f t - c) ^ 2 =
      (∫ t in a..b, deriv f t ^ 2) - 2 * c * (f b - f a) + c ^ 2 * (b - a) := by
  have hd := hf.intervalIntegrable_deriv
  have e : (fun t => (deriv f t - c) ^ 2) =
      fun t => (deriv f t ^ 2 - 2 * c * deriv f t) + c ^ 2 := by
    funext t
    ring
  rw [e, intervalIntegral.integral_add (hsq.sub (hd.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq (hd.const_mul _), intervalIntegral.integral_const_mul,
    hf.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- An absolutely continuous function with rate `c` almost everywhere on `(a, b]` is affine on
`[a, b]`. -/
theorem affine_of_ae_deriv {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv f t = c) :
    ∀ t ∈ Icc a b, f t = f a + c * (t - a) := by
  intro t ht
  have sub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl ht.2
  have ftc := (hf.mono sub).integral_deriv_eq_sub
  have h' := (ae_restrict_iff' measurableSet_Ioc).1 h
  have congr : ∫ x in a..t, deriv f x = ∫ _ in a..t, c := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h'] with x hx hxt
    rw [uIoc_of_le ht.1] at hxt
    exact hx ⟨hxt.1, hxt.2.trans ht.2⟩
  rw [congr, intervalIntegral.integral_const, smul_eq_mul] at ftc
  linarith

/-- Finite constant-metric action makes both rates square integrable. -/
theorem rate_sq_integrable {r : ℝ → Coord} {a b : ℝ} (hab : a ≤ b)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc a b)) :
    IntervalIntegrable (fun t => deriv (fun u => (r u).1) t ^ 2) volume a b ∧
      IntervalIntegrable (fun t => deriv (fun u => (r u).2) t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have bound := finite.const_mul 8
  constructor
  · refine bound.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [rate]
    nlinarith [sq_nonneg (deriv (fun u => (r u).2) t)]
  · refine bound.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [rate]
    nlinarith [sq_nonneg (deriv (fun u => (r u).1) t)]

/-! ## The two-chord route -/

/-- Rates `(2, 1)` up to `1/4` and `(2/3, 1)` afterwards. -/
def jumpRoute : ℝ → Coord :=
  ActiveControls.glue (1 / 4) (fun t => (2 * t, t)) (fun t => (1 / 2 + 2 / 3 * (t - 1 / 4), t))

theorem jumpRoute_left {t : ℝ} (h : t ≤ 1 / 4) : jumpRoute t = (2 * t, t) :=
  ActiveControls.glue_left h

theorem jumpRoute_right {t : ℝ} (h : 1 / 4 ≤ t) :
    jumpRoute t = (1 / 2 + 2 / 3 * (t - 1 / 4), t) := by
  rcases h.lt_or_eq with h | h
  · exact ActiveControls.glue_right h
  · subst h
    rw [jumpRoute_left le_rfl]
    ext <;> norm_num

private theorem first_hasDerivAt (t : ℝ) : HasDerivAt (fun u : ℝ => 2 * u) 2 t :=
  ((hasDerivAt_id' t).const_mul 2).congr_deriv (mul_one 2)

private theorem second_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ => 1 / 2 + 2 / 3 * (u - 1 / 4)) (2 / 3) t :=
  ((((hasDerivAt_id' t).sub_const (1 / 4 : ℝ)).const_mul (2 / 3 : ℝ)).const_add
    (1 / 2 : ℝ)).congr_deriv (mul_one _)

theorem jumpRoute_rate_left {t : ℝ} (h : t < 1 / 4) : rate jumpRoute t = (2, 1) := by
  rw [jumpRoute, ActiveControls.rate_glue_left h]
  simp only [rate, (first_hasDerivAt t).deriv, deriv_id'']

theorem jumpRoute_rate_right {t : ℝ} (h : 1 / 4 < t) : rate jumpRoute t = (2 / 3, 1) := by
  rw [jumpRoute, ActiveControls.rate_glue_right h]
  simp only [rate, (second_hasDerivAt t).deriv, deriv_id'']

private theorem lipschitz_of_const_deriv {f : ℝ → Coord} {a b c₁ c₂ : ℝ}
    (h₁ : ∀ t, HasDerivAt (fun u => (f u).1) c₁ t)
    (h₂ : ∀ t, HasDerivAt (fun u => (f u).2) c₂ t) : ActiveControls.Lipschitz f a b := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => c₁) (a := a) (b := b)
    (fun t _ => h₁ t) continuousOn_const
  obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => c₂) (a := a) (b := b)
    (fun t _ => h₂ t) continuousOn_const
  exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩

theorem jumpRoute_ac : AC jumpRoute 0 1 := by
  refine ActiveControls.Lipschitz.ac ?_ zero_le_one
  refine ActiveControls.Lipschitz.glue (lipschitz_of_const_deriv first_hasDerivAt
    (fun t => hasDerivAt_id t)) (lipschitz_of_const_deriv second_hasDerivAt
    (fun t => hasDerivAt_id t)) ?_
  ext <;> norm_num

private theorem const_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = c * (b - a) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t hb ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The two-chord route is admitted in the landed sense: it stays in the unit square with
forward rates, first meets `x₁ = 1/2` at `1/4`, has integrable action, and costs `7/24`. -/
theorem jumpRoute_admitted :
    AC jumpRoute 0 1 ∧ jumpRoute 0 = (0, 0) ∧ jumpRoute 1 = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, jumpRoute t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        0 ≤ (rate jumpRoute t).1 ∧ 0 ≤ (rate jumpRoute t).2) ∧
      (jumpRoute (1 / 4)).1 = 1 / 2 ∧ (∀ t ∈ Ico (0 : ℝ) (1 / 4), (jumpRoute t).1 < 1 / 2) ∧
      IntegrableOn (fun t => ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8)
        (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8 = 7 / 24 := by
  obtain ⟨iL, vL⟩ := const_integral (f := fun t =>
      ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8) (c := 5 / 8)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) fun t ht => by
      rw [jumpRoute_rate_left ht.2]
      norm_num
  obtain ⟨iR, vR⟩ := const_integral (f := fun t =>
      ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8) (c := 13 / 72)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) fun t ht => by
      rw [jumpRoute_rate_right ht.1]
      norm_num
  refine ⟨jumpRoute_ac, ?_, ?_, fun t ht => ?_, ?_, ?_, fun t ht => ?_,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR), ?_⟩
  · rw [jumpRoute_left (by norm_num)]
    ext <;> norm_num
  · rw [jumpRoute_right (by norm_num)]
    ext <;> norm_num
  · rcases le_total t (1 / 4) with h | h
    · rw [jumpRoute_left h]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ⟨ht.1, ht.2⟩⟩
    · rw [jumpRoute_right h]
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨ht.1, ht.2⟩⟩
  · filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 4))] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [jumpRoute_rate_left h]
      norm_num
    · rw [jumpRoute_rate_right h]
      norm_num
  · rw [jumpRoute_left le_rfl]
    norm_num
  · rw [jumpRoute_left ht.2.le]
    change 2 * t < 1 / 2
    linarith [ht.2]
  · rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    norm_num

/-! ## The price `7/24` and its defect identity -/

/-- Exact defect identity: the action is `7/24` plus an eighth of the integrated squared
deviation from the rates `(2, 1)` on `[0, 1/4]` and `(2/3, 1)` on `[1/4, 1]`. Only the contact
equation `x₁(1/4) = 1/2` is used; the intermediate height cancels. -/
theorem jump_identity {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1)) :
    ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 =
      7 / 24 + ((∫ t in (0 : ℝ)..1 / 4, (((rate r t).1 - 2) ^ 2 + ((rate r t).2 - 1) ^ 2)) +
        ∫ t in (1 / 4 : ℝ)..1, (((rate r t).1 - 2 / 3) ^ 2 + ((rate r t).2 - 1) ^ 2)) / 8 := by
  obtain ⟨s₁, s₂⟩ := rate_sq_integrable zero_le_one finite
  have subL : uIcc (0 : ℝ) (1 / 4) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have subR : uIcc (1 / 4 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have a₁L := hr.first.mono subL
  have a₁R := hr.first.mono subR
  have a₂L := hr.second.mono subL
  have a₂R := hr.second.mono subR
  have s₁L := s₁.mono_set subL
  have s₁R := s₁.mono_set subR
  have s₂L := s₂.mono_set subL
  have s₂R := s₂.mono_set subR
  have d₁L := integral_defect 2 a₁L s₁L
  have d₁R := integral_defect (2 / 3) a₁R s₁R
  have d₂L := integral_defect 1 a₂L s₂L
  have d₂R := integral_defect 1 a₂R s₂R
  have hx₁ : (r 0).1 = 0 := by rw [start]
  have hy₁ : (r 0).2 = 0 := by rw [start]
  have hx₂ : (r 1).1 = 1 := by rw [finish]
  have hy₂ : (r 1).2 = 1 := by rw [finish]
  simp only [hx₁, hy₁, hx₂, hy₂, hit] at d₁L d₁R d₂L d₂R
  have sumL : ∫ t in (0 : ℝ)..1 / 4, (((rate r t).1 - 2) ^ 2 + ((rate r t).2 - 1) ^ 2) =
      (∫ t in (0 : ℝ)..1 / 4, (deriv (fun u => (r u).1) t - 2) ^ 2) +
        ∫ t in (0 : ℝ)..1 / 4, (deriv (fun u => (r u).2) t - 1) ^ 2 :=
    intervalIntegral.integral_add (defect_integrable 2 a₁L s₁L) (defect_integrable 1 a₂L s₂L)
  have sumR : ∫ t in (1 / 4 : ℝ)..1, (((rate r t).1 - 2 / 3) ^ 2 + ((rate r t).2 - 1) ^ 2) =
      (∫ t in (1 / 4 : ℝ)..1, (deriv (fun u => (r u).1) t - 2 / 3) ^ 2) +
        ∫ t in (1 / 4 : ℝ)..1, (deriv (fun u => (r u).2) t - 1) ^ 2 :=
    intervalIntegral.integral_add (defect_integrable (2 / 3) a₁R s₁R)
      (defect_integrable 1 a₂R s₂R)
  have whole : ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 =
      ((∫ t in (0 : ℝ)..1 / 4, deriv (fun u => (r u).1) t ^ 2) +
        (∫ t in (1 / 4 : ℝ)..1, deriv (fun u => (r u).1) t ^ 2) +
        (∫ t in (0 : ℝ)..1 / 4, deriv (fun u => (r u).2) t ^ 2) +
        ∫ t in (1 / 4 : ℝ)..1, deriv (fun u => (r u).2) t ^ 2) / 8 := by
    rw [intervalIntegral.integral_div]
    simp only [rate]
    rw [intervalIntegral.integral_add s₁ s₂,
      ← intervalIntegral.integral_add_adjacent_intervals s₁L s₁R,
      ← intervalIntegral.integral_add_adjacent_intervals s₂L s₂R]
    ring
  rw [sumL, sumR, whole, d₁L, d₁R, d₂L, d₂R]
  ring

/-- Every absolutely continuous path from `(0, 0)` to `(1, 1)` on `[0, 1]` that meets
`x₁ = 1/2` at time `1/4` and has integrable action costs at least `7/24` in the metric
`I/8`. -/
theorem jump_lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1)) :
    7 / 24 ≤ ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 := by
  rw [jump_identity hr start finish hit finite]
  have h₁ : 0 ≤ ∫ t in (0 : ℝ)..1 / 4, (((rate r t).1 - 2) ^ 2 + ((rate r t).2 - 1) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  have h₂ : 0 ≤ ∫ t in (1 / 4 : ℝ)..1, (((rate r t).1 - 2 / 3) ^ 2 + ((rate r t).2 - 1) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  linarith

private theorem defect_zero {r : ℝ → Coord} {a b c : ℝ} (hab : a ≤ b)
    (h₁ : IntervalIntegrable (fun t => (deriv (fun u => (r u).1) t - c) ^ 2) volume a b)
    (h₂ : IntervalIntegrable (fun t => (deriv (fun u => (r u).2) t - 1) ^ 2) volume a b)
    (zero : ∫ t in a..b, (((rate r t).1 - c) ^ 2 + ((rate r t).2 - 1) ^ 2) = 0) :
    (∀ᵐ t ∂volume.restrict (Ioc a b), deriv (fun u => (r u).1) t = c) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), deriv (fun u => (r u).2) t = 1 := by
  have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
    (ae_of_all _ fun t => by positivity) (h₁.add h₂)).1 zero
  constructor <;> filter_upwards [ae] with t ht <;> simp only [Pi.zero_apply] at ht
  · nlinarith [sq_nonneg (deriv (fun u => (r u).1) t - c),
      sq_nonneg (deriv (fun u => (r u).2) t - 1)]
  · nlinarith [sq_nonneg (deriv (fun u => (r u).1) t - c),
      sq_nonneg (deriv (fun u => (r u).2) t - 1)]

/-- A competitor at price `7/24` is the two-chord route on `[0, 1]`. -/
theorem jump_unique {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 ≤ 7 / 24) :
    ∀ t ∈ Icc (0 : ℝ) 1, r t = jumpRoute t := by
  have id := jump_identity hr start finish hit finite
  obtain ⟨s₁, s₂⟩ := rate_sq_integrable zero_le_one finite
  have subL : uIcc (0 : ℝ) (1 / 4) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have subR : uIcc (1 / 4 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have a₁L := hr.first.mono subL
  have a₁R := hr.first.mono subR
  have a₂L := hr.second.mono subL
  have a₂R := hr.second.mono subR
  have h₁ : 0 ≤ ∫ t in (0 : ℝ)..1 / 4, (((rate r t).1 - 2) ^ 2 + ((rate r t).2 - 1) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  have h₂ : 0 ≤ ∫ t in (1 / 4 : ℝ)..1, (((rate r t).1 - 2 / 3) ^ 2 + ((rate r t).2 - 1) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  obtain ⟨x₁L, x₂L⟩ := defect_zero (by norm_num) (defect_integrable 2 a₁L (s₁.mono_set subL))
    (defect_integrable 1 a₂L (s₂.mono_set subL)) (by linarith)
  obtain ⟨x₁R, x₂R⟩ := defect_zero (by norm_num) (defect_integrable (2 / 3) a₁R (s₁.mono_set subR))
    (defect_integrable 1 a₂R (s₂.mono_set subR)) (by linarith)
  have p₁L := affine_of_ae_deriv (by norm_num) a₁L x₁L
  have p₁R := affine_of_ae_deriv (by norm_num) a₁R x₁R
  have p₂L := affine_of_ae_deriv (by norm_num) a₂L x₂L
  have p₂R := affine_of_ae_deriv (by norm_num) a₂R x₂R
  have hx₀ : (r 0).1 = 0 := by rw [start]
  have hy₀ : (r 0).2 = 0 := by rw [start]
  have hy₄ : (r (1 / 4)).2 = 1 / 4 := by
    have := p₂L (1 / 4) ⟨by norm_num, le_rfl⟩
    simp only [hy₀] at this
    linarith
  intro t ht
  rcases le_total t (1 / 4) with h | h
  · rw [jumpRoute_left h]
    have e₁ := p₁L t ⟨ht.1, h⟩
    have e₂ := p₂L t ⟨ht.1, h⟩
    simp only [hx₀, hy₀] at e₁ e₂
    ext
    · change (r t).1 = 2 * t
      linarith
    · change (r t).2 = t
      linarith
  · rw [jumpRoute_right h]
    have e₁ := p₁R t ⟨h, ht.2⟩
    have e₂ := p₂R t ⟨h, ht.2⟩
    simp only [hit, hy₄] at e₁ e₂
    ext
    · change (r t).1 = 1 / 2 + 2 / 3 * (t - 1 / 4)
      linarith
    · change (r t).2 = t
      linarith

/-! ## The velocity jump -/

theorem jumpRoute_hasDerivAt_left {t : ℝ} (h : t < 1 / 4) : HasDerivAt jumpRoute (2, 1) t := by
  have near : jumpRoute =ᶠ[nhds t] fun u => (2 * u, u) :=
    (gt_mem_nhds h).mono fun _ hs => jumpRoute_left hs.le
  exact ((first_hasDerivAt t).prodMk (hasDerivAt_id t)).congr_of_eventuallyEq near

theorem jumpRoute_hasDerivAt_right {t : ℝ} (h : 1 / 4 < t) :
    HasDerivAt jumpRoute (2 / 3, 1) t := by
  have near : jumpRoute =ᶠ[nhds t] fun u => (1 / 2 + 2 / 3 * (u - 1 / 4), u) :=
    (lt_mem_nhds h).mono fun _ hs => jumpRoute_right hs.le
  exact ((second_hasDerivAt t).prodMk (hasDerivAt_id t)).congr_of_eventuallyEq near

/-- A path that agrees with the two-chord route on `[0, 1]` is not differentiable at `1/4`:
the first rate is `2` from the left and `2/3` from the right. -/
theorem not_differentiableAt_of_eqOn {r : ℝ → Coord} (h : ∀ t ∈ Icc (0 : ℝ) 1, r t = jumpRoute t) :
    ¬ DifferentiableAt ℝ r (1 / 4) := by
  intro hd
  have d₁ := hd.fst.hasDerivAt
  have left : HasDerivWithinAt (fun t => (r t).1) 2 (Icc 0 (1 / 4)) (1 / 4) := by
    refine (first_hasDerivAt (1 / 4)).hasDerivWithinAt.congr_of_mem (fun t ht => ?_)
      ⟨by norm_num, le_rfl⟩
    rw [h t ⟨ht.1, ht.2.trans (by norm_num)⟩, jumpRoute_left ht.2]
  have right : HasDerivWithinAt (fun t => (r t).1) (2 / 3) (Icc (1 / 4) 1) (1 / 4) := by
    refine (second_hasDerivAt (1 / 4)).hasDerivWithinAt.congr_of_mem (fun t ht => ?_)
      ⟨le_rfl, by norm_num⟩
    rw [h t ⟨(show (0 : ℝ) ≤ 1 / 4 by norm_num).trans ht.1, ht.2⟩, jumpRoute_right ht.1]
  have e₁ := ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 4)) (1 / 4)
    ⟨by norm_num, le_rfl⟩).eq_deriv _ d₁.hasDerivWithinAt left
  have e₂ := ((uniqueDiffOn_Icc (by norm_num : (1 / 4 : ℝ) < 1)) (1 / 4)
    ⟨le_rfl, by norm_num⟩).eq_deriv _ d₁.hasDerivWithinAt right
  linarith

/-- Headline (refutes H-C1). In the metric `I/8` on `[0, 1]` with contact `x₁(1/4) = 1/2`, let
`r` be absolutely continuous from `(0, 0)` to `(1, 1)` with integrable action, costing no more
than the two-chord route (which is admitted, `jumpRoute_admitted`). Then `r` is that route on
`[0, 1]`, its velocity is `(2, 1)` on `(0, 1/4)` and `(2/3, 1)` on `(1/4, 1)`, and `r` is not
differentiable at the contact time. So every minimizer of the landed class, or of any class
between it and this one, has a velocity jump at `τ`. -/
theorem jump_minimizer {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8 ≤
      ∫ t in (0 : ℝ)..1, ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8) :
    (∀ t ∈ Icc (0 : ℝ) 1, r t = jumpRoute t) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1 / 4), HasDerivAt r (2, 1) t) ∧
      (∀ t ∈ Ioo (1 / 4 : ℝ) 1, HasDerivAt r (2 / 3, 1) t) ∧ ¬ DifferentiableAt ℝ r (1 / 4) := by
  rw [jumpRoute_admitted.2.2.2.2.2.2.2.2] at minimal
  have eq := jump_unique hr start finish hit finite minimal
  refine ⟨eq, fun t ht => ?_, fun t ht => ?_, not_differentiableAt_of_eqOn eq⟩
  · have near : r =ᶠ[nhds t] jumpRoute :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 (ht.2.trans (by norm_num)))
        fun u hu => eq u ⟨hu.1.le, hu.2.le⟩
    exact (jumpRoute_hasDerivAt_left ht.2).congr_of_eventuallyEq near
  · have near : r =ᶠ[nhds t] jumpRoute :=
      Filter.eventually_of_mem (Ioo_mem_nhds ((show (0 : ℝ) < 1 / 4 by norm_num).trans ht.1)
        ht.2) fun u hu => eq u ⟨hu.1.le, hu.2.le⟩
    exact (jumpRoute_hasDerivAt_right ht.1).congr_of_eventuallyEq near

/-- The two-chord route minimizes over the class of `jump_lower` and is not differentiable at the
contact time. -/
theorem jumpRoute_optimal_kink :
    (∀ r : ℝ → Coord, AC r 0 1 → r 0 = (0, 0) → r 1 = (1, 1) → (r (1 / 4)).1 = 1 / 2 →
      IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) (Ioc 0 1) →
      ∫ t in (0 : ℝ)..1, ((rate jumpRoute t).1 ^ 2 + (rate jumpRoute t).2 ^ 2) / 8 ≤
        ∫ t in (0 : ℝ)..1, ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 8) ∧
      ¬ DifferentiableAt ℝ jumpRoute (1 / 4) := by
  refine ⟨fun r hr start finish hit finite => ?_, not_differentiableAt_of_eqOn fun _ _ => rfl⟩
  rw [jumpRoute_admitted.2.2.2.2.2.2.2.2]
  exact jump_lower hr start finish hit finite

/-! ## The landed action -/

/-- A unit square at amount `2` carrying both transfers straight through: equal normal values on
opposite faces leave its mass fixed. -/
def jumpCells : Fin 1 → Cell :=
  fun _ => ⟨ActiveControls.unitSquare 0, 2, ⟨1 / 2, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 1 / 2⟩⟩

theorem jumpCells_mass (i : Fin 1) (x : Coord) : (jumpCells i).mass x = 2 := by
  simp only [jumpCells, Cell.mass, Cell.faces, ActiveControls.unitSquare,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
  ring

/-- The landed action of the throughflow cell is the metric `I/8`. -/
theorem jumpCells_action (x v : Coord) : action jumpCells x v = (v.1 ^ 2 + v.2 ^ 2) / 8 := by
  simp only [action, Fin.sum_univ_one, jumpCells_mass]
  simp only [jumpCells, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    ActiveControls.unitSquare, Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

/-- `jump_lower` for the landed action of the throughflow cell. -/
theorem jump_cells_lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => action jumpCells (r t) (rate r t)) (Ioc 0 1)) :
    7 / 24 ≤ ∫ t in (0 : ℝ)..1, action jumpCells (r t) (rate r t) := by
  simp only [jumpCells_action] at finite ⊢
  exact jump_lower hr start finish hit finite

/-- `jump_minimizer` for the landed action of the throughflow cell. -/
theorem jump_cells_minimizer {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 4)).1 = 1 / 2)
    (finite : IntegrableOn (fun t => action jumpCells (r t) (rate r t)) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, action jumpCells (r t) (rate r t) ≤
      ∫ t in (0 : ℝ)..1, action jumpCells (jumpRoute t) (rate jumpRoute t)) :
    (∀ t ∈ Icc (0 : ℝ) 1, r t = jumpRoute t) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1 / 4), HasDerivAt r (2, 1) t) ∧
      (∀ t ∈ Ioo (1 / 4 : ℝ) 1, HasDerivAt r (2 / 3, 1) t) ∧ ¬ DifferentiableAt ℝ r (1 / 4) := by
  simp only [jumpCells_action] at finite minimal
  exact jump_minimizer hr start finish hit finite minimal

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration
