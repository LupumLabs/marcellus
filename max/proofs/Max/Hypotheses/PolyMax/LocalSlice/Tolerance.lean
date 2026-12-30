import Max.Hypotheses.PolyMax.LocalSlice.Taylor

/-! # Uniform recurrence errors for translated, rescaled Taylor series

Use the radius `r` in both plane coordinates and allow translations of
size `r²`. The degree-`k` term changes by `O(r)` after normalization, and
the Taylor tail has the same bound. These estimates are relative to the
size of the moments and independent of the norm of the observation.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ} {p : Series}
  {M r ρ R : ℝ} {L : Observation} {v w u b : Space}

/-- The observation annihilates the projected field series. -/
def Vanishes (L : Observation) (p : Series) (v w u : Space) (r : ℝ) (b : Space) : Prop :=
  HasSum (fun n => (r : ℂ) ^ n * L (sample p n v w u r b)) 0

private theorem scale_tail (hr : 0 < r) (hrρ : r ≤ ρ) {n : ℕ} (hn : k + 1 ≤ n) :
    r ^ n ≤ (r / ρ) ^ (k + 1) * ρ ^ n := by
  have hρ := hr.trans_le hrρ
  have h := pow_le_pow_of_le_one (div_pos hr hρ).le ((div_le_one hρ).mpr hrρ) hn
  simpa only [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')] using
    mul_le_mul_of_nonneg_right h (pow_nonneg hρ.le n)

/-- Absolute majorant after subtracting the untranslated leading term.
The bound is relative to the observed monomials, and also works for
observations that only approximately annihilate the full series. -/
theorem term_bound (zero : ∀ j < k, Leading.term p j = 0)
    (hr : 0 < r) (hrρ : r ≤ ρ) (small : ρ ≤ 1)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hu : ‖u‖ ≤ R) (hm : 0 ≤ M)
    (bound : ∀ i j, ‖L (mon i j)‖ ≤ M) (b : Space) (n : ℕ) :
    ‖(r : ℂ) ^ n * L (sample p n v w u r b) -
      (if n = k then (r : ℂ) ^ k * L (sample p k v w u 0 b) else 0)‖ ≤
      ((r / ρ) ^ (k + 1) * ‖b‖ * M) * (‖p n‖ * (3 * R) ^ n * ρ ^ n) := by
  have hρ := hr.trans_le hrρ
  have hR := (norm_nonneg _).trans hv
  rcases lt_trichotomy n k with lt | rfl | gt
  · have eq : sample p n v w u r b = 0 := by
      funext z
      simp [sample, zero n lt]
    rw [if_neg lt.ne, eq, map_zero, mul_zero, sub_zero, norm_zero]
    positivity
  · rw [if_pos rfl, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have le : r ^ n * r ≤ (r / ρ) ^ (n + 1) * ρ ^ n := by
      rw [← pow_succ]
      refine (scale_tail (k := n) hr hrρ le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le small (Nat.le_succ _))
        (by positivity)
    calc
      _ ≤ r ^ n * (r * (‖p n‖ * (3 * R) ^ n) * ‖b‖ * M) :=
        mul_le_mul_of_nonneg_left (sample_sub_bound bound hv hw hu p n b hr.le
          (hrρ.trans small)) (by positivity)
      _ = (r ^ n * r) * (‖p n‖ * (3 * R) ^ n * ‖b‖ * M) := by ring
      _ ≤ ((r / ρ) ^ (n + 1) * ρ ^ n) * (‖p n‖ * (3 * R) ^ n * ‖b‖ * M) :=
        mul_le_mul_of_nonneg_right le (by positivity)
      _ = _ := by ring
  · rw [if_neg gt.ne', sub_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc
      _ ≤ ((r / ρ) ^ (k + 1) * ρ ^ n) * (‖p n‖ * (3 * R) ^ n * ‖b‖ * M) :=
        mul_le_mul (scale_tail hr hrρ gt)
          (sample_bound bound hv hw hu p n b hr.le (hrρ.trans small)) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Once the scale is small enough, every observation annihilating the full
series almost annihilates the untranslated leading term. -/
theorem tolerance (h : Principal f x H k) (hp : HasFPowerSeriesAt f p x)
    (v w b : Space) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : Space, ‖u‖ ≤ 1 → ∀ (L : Observation) (M : ℝ),
      0 ≤ M → (∀ i j, ‖L (mon i j)‖ ≤ M) → Vanishes L p v w u r b →
        ‖L (sample p k v w u 0 b)‖ ≤ ε * M := by
  let R := ‖v‖ + ‖w‖ + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨ρ, hρ, small, major⟩ := majorant hp (show 0 < 3 * R by positivity)
  let S := ∑' n, ‖p n‖ * (3 * R) ^ n * ρ ^ n
  have tiny : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (‖b‖ * S / ρ ^ (k + 1)) < ε := by
    have lim := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (‖b‖ * S / ρ ^ (k + 1))
    rw [zero_mul] at lim
    exact lim.eventually (gt_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hρ),
    tiny] with r hr hrρ tiny
  change 0 < r at hr
  change r < ρ at hrρ
  intro u hu L M hm bound vanish
  have hv : ‖v‖ ≤ R := by unfold R; linarith [norm_nonneg w]
  have hw : ‖w‖ ≤ R := by unfold R; linarith [norm_nonneg v]
  have hU : ‖u‖ ≤ R := by unfold R; linarith [norm_nonneg v, norm_nonneg w]
  have sub := HasSum.sub vanish (hasSum_ite_eq k ((r : ℂ) ^ k * L (sample p k v w u 0 b)))
  have estimate := sub.norm_le_of_bounded
    (major.hasSum.mul_left ((r / ρ) ^ (k + 1) * ‖b‖ * M))
    (term_bound (terms h hp).1 hr hrρ.le small hv hw hU hm bound b)
  rw [zero_sub, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    at estimate
  apply le_of_mul_le_mul_left _ (pow_pos hr k)
  refine estimate.trans ?_
  calc
    _ = r ^ k * ((r * (‖b‖ * S / ρ ^ (k + 1))) * M) := by
      unfold S
      rw [div_pow, pow_succ r]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tiny.le hm) (by positivity)

end
end Max.Hypotheses.PolyMax.LocalSlice
