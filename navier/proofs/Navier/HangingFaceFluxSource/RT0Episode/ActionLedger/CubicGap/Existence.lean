import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Stability

/-!
Slab clocks exist: on an increasing slab above `-1` the clock is the inverse of the metric
length `∫ √g`, run at constant rate. Below the slab the length uses a frozen metric so that it
is a global increasing bijection of `ℝ`. With both slab clocks constructed, the fixed cubic
obstruction holds with the explicit reference action `A* = 2 (I₁² + I₂²)`.
-/

open MeasureTheory Set Filter

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap

noncomputable section

variable {P : ℕ}

namespace SlabClock

/-- Every nondecreasing slab above `-1` has a slab clock. -/
theorem exists_of_le {a b sa sb : ℝ} (hab : a < b) (hsa : -1 < sa) (hs : sa ≤ sb) :
    Nonempty (SlabClock a b sa sb) := by
  set m₀ := (sa - 1) / 2 with hm₀
  have hden (s : ℝ) : 1 + max s m₀ ≠ 0 := by
    have := le_max_right s m₀
    linarith
  let ψ : ℝ → ℝ := fun s => √(metric (max s m₀))
  have hψc : Continuous ψ :=
    (continuous_const.add (continuous_const.div (continuous_const.add
      (continuous_id.max continuous_const)) hden)).sqrt
  have hψ1 (s : ℝ) : 1 ≤ ψ s :=
    Real.one_le_sqrt.mpr (one_le_metric (by linarith [le_max_right s m₀]))
  let Φ : ℝ → ℝ := fun s => ∫ σ in (0 : ℝ)..s, ψ σ
  have hΦ (s : ℝ) : HasDerivAt Φ (ψ s) s := (hψc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hmono : StrictMono Φ :=
    strictMono_of_hasDerivAt_pos hΦ fun s => zero_lt_one.trans_le (hψ1 s)
  have hgap : Monotone fun s => Φ s - s :=
    monotone_of_hasDerivAt_nonneg (fun s => (hΦ s).sub (hasDerivAt_id s))
      fun s => sub_nonneg.mpr (hψ1 s)
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective Φ := by
    refine (continuous_iff_continuousAt.mpr fun s => (hΦ s).continuousAt).surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun s hs => ?_) tendsto_id
      have h := hgap hs
      simp only [hΦ0, sub_zero] at h
      change s ≤ Φ s
      linarith
    · refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun s hs => ?_) tendsto_id
      have h := hgap hs
      simp only [hΦ0, sub_zero] at h
      change Φ s ≤ s
      linarith
  let e := StrictMono.orderIsoOfSurjective Φ hmono hsurj
  have hinv (s : ℝ) : e.symm (Φ s) = s :=
    StrictMono.orderIsoOfSurjective_symm_apply_self Φ hmono hsurj s
  have he (y : ℝ) : HasDerivAt e.symm (ψ (e.symm y))⁻¹ y :=
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hΦ _)
      (zero_lt_one.trans_le (hψ1 _)).ne' (Eventually.of_forall fun y => e.apply_symm_apply y)
  set c := (Φ sb - Φ sa) / (b - a) with hc
  let clock : ℝ → ℝ := fun t => e.symm (Φ sa + c * (t - a))
  have hclock (t : ℝ) : HasDerivAt clock ((ψ (clock t))⁻¹ * c) t := by
    have h := (he (Φ sa + c * (t - a))).comp t
      ((((hasDerivAt_id' t).sub_const a).const_mul c).const_add (Φ sa))
    refine h.congr_deriv ?_
    simp only [mul_one]
    rfl
  have hstart : clock a = sa := by
    change e.symm (Φ sa + c * (a - a)) = sa
    rw [sub_self, mul_zero, add_zero, hinv]
  have hstop : clock b = sb := by
    change e.symm (Φ sa + c * (b - a)) = sb
    rw [hc, div_mul_cancel₀ _ (sub_pos.mpr hab).ne', add_sub_cancel, hinv]
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : sa ≤ clock t := by
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hmono.monotone hs)) (sub_nonneg.mpr hab.le)
    have h := e.symm.monotone (le_add_of_nonneg_right (mul_nonneg hc0 (sub_nonneg.mpr ht.1)) :
      Φ sa ≤ Φ sa + c * (t - a))
    rwa [hinv] at h
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt clock (c * profile (clock t)) (Icc a b) t := by
    refine (hclock t).hasDerivWithinAt.congr_deriv ?_
    have h₁ : 0 < 1 + clock t := by linarith [hmem t ht]
    have h₂ : 2 + clock t ≠ 0 := by linarith
    have hmax : max (clock t) m₀ = clock t := max_eq_left (by linarith [hmem t ht])
    change (√(metric (max (clock t) m₀)))⁻¹ * c = c * profile (clock t)
    rw [hmax, profile, ← Real.sqrt_inv, mul_comm]
    congr 2
    unfold metric
    field_simp
    ring
  exact ⟨⟨c, clock, hstart, hstop, hderiv⟩⟩

end SlabClock

/-- The reference action `A* = 2 (I₁² + I₂²)` is a lower bound for every admissible
absolutely continuous competitor of finite action in the fixed model, whatever its contact
point and regularity. -/
theorem fixed_reference_action_le {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1) :
    2 * ((∫ σ in (0 : ℝ)..1 / 2, √(metric σ)) ^ 2 + (∫ σ in (1 / 2 : ℝ)..1, √(metric σ)) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
  obtain ⟨S₁⟩ := SlabClock.exists_of_le (a := 0) (b := 1 / 2) (sa := 0) (sb := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S₂⟩ := SlabClock.exists_of_le (a := 1 / 2) (b := 1) (sa := 1 / 2) (sb := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h := diagonal_stability S₁ S₂ h₁ h₂ domain start contact stop finite
  have hn : 0 ≤ ∫ t in (0 : ℝ)..1 / 2,
      (deriv (fun t => (x₁ t + x₂ t) / 2) t - S₁.velocity t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  rw [← reference_action_eq S₁ S₂]
  linarith

/-- **Theorem 5**, unconditional, in the fixed algebraic model: `T = 1`, `τ = 1/2`,
`D = {0 ≤ x₂ ≤ x₁ ≤ 1}`, observation `x₁ + x₂ = 1` at `τ`, `G(x) = diag(g(x₁), g(x₂))/2`
with `g(s) = 1 + 1/(1+s)`. Every absolutely continuous competitor with finite action from
the corner `0` to `(1, 1)` that meets the observation line at `τ`, at any point, and whose
coordinates are cubic on the same `P` panels with arbitrary real seams has action at least
`2 (I₁² + I₂²) + 1 / (2551500000 P⁶)`, where `I₁ = ∫₀^{1/2} √g` and `I₂ = ∫_{1/2}^1 √g`. Only
nonnegativity is used from `D`. -/
theorem fixed_cubic_obstruction {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1)
    (s : Seams P) (hcover : 1 / 2 ≤ s.knot P) (cubic₁ : CubicOn s x₁) (cubic₂ : CubicOn s x₂) :
    2 * ((∫ σ in (0 : ℝ)..1 / 2, √(metric σ)) ^ 2 + (∫ σ in (1 / 2 : ℝ)..1, √(metric σ)) ^ 2) +
        1 / (2551500000 * (P : ℝ) ^ 6) ≤
      ∫ t in (0 : ℝ)..1,
        (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
  obtain ⟨S₁⟩ := SlabClock.exists_of_le (a := 0) (b := 1 / 2) (sa := 0) (sb := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S₂⟩ := SlabClock.exists_of_le (a := 1 / 2) (b := 1) (sa := 1 / 2) (sb := 1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← reference_action_eq S₁ S₂]
  exact cubic_obstruction S₁ S₂ h₁ h₂ domain start contact stop finite s hcover cubic₁ cubic₂

/-- **Theorem 5**, unconditional budget form: a budget `H` less than `3 · 2^-Q` above
`A* = 2 (I₁² + I₂²)` admits a cubic certificate only if `2^Q < 7654500000 P⁶`. -/
theorem fixed_cubic_panel_count {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1)
    (s : Seams P) (hcover : 1 / 2 ≤ s.knot P) (cubic₁ : CubicOn s x₁) (cubic₂ : CubicOn s x₂)
    {H : ℝ} {Q : ℕ}
    (hbudget : (∫ t in (0 : ℝ)..1,
      (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) ≤ H)
    (hH : H - 2 * ((∫ σ in (0 : ℝ)..1 / 2, √(metric σ)) ^ 2 +
      (∫ σ in (1 / 2 : ℝ)..1, √(metric σ)) ^ 2) < 3 / 2 ^ Q) :
    2 ^ Q < 7654500000 * P ^ 6 :=
  panel_count_of_gap (s.ne_zero (by norm_num) hcover)
    (fixed_cubic_obstruction h₁ h₂ domain start contact stop finite s hcover cubic₁ cubic₂)
    hbudget hH

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap
