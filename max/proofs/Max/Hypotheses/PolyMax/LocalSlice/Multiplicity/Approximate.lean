import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Count

/-! # The moment test with an approximate zero on the right side

Reserve half the tolerance for the Taylor tail and half for the residual
of the sampled field equations.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ} {p : Series}

theorem approximate (h : Principal f x H k) (hp : HasFPowerSeriesAt f p x)
    (v w b : Space) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), ∀ u : Space, ‖u‖ ≤ 1 → ∀ (L : Observation) (M : ℝ),
      0 ≤ M → (∀ i j, ‖L (mon i j)‖ ≤ M) → ∀ s : ℂ, ‖s‖ ≤ r ^ k * (ε / 2) * M →
      HasSum (fun n => (r : ℂ) ^ n * L (sample p n v w u r b)) s →
        ‖L (sample p k v w u 0 b)‖ ≤ ε * M := by
  let R := ‖v‖ + ‖w‖ + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨ρ, hρ, small, major⟩ := majorant hp (show 0 < 3 * R by positivity)
  let S := ∑' n, ‖p n‖ * (3 * R) ^ n * ρ ^ n
  have tiny : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), r * (‖b‖ * S / ρ ^ (k + 1)) < ε / 2 := by
    have lim := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (‖b‖ * S / ρ ^ (k + 1))
    rw [zero_mul] at lim
    exact lim.eventually (gt_mem_nhds (half_pos he))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hρ),
    tiny] with r hr hrρ tiny
  change 0 < r at hr
  change r < ρ at hrρ
  intro u hu L M hm bound s residual sum
  have hv : ‖v‖ ≤ R := by unfold R; linarith [norm_nonneg w]
  have hw : ‖w‖ ≤ R := by unfold R; linarith [norm_nonneg v]
  have hU : ‖u‖ ≤ R := by unfold R; linarith [norm_nonneg v, norm_nonneg w]
  have sub := sum.sub (hasSum_ite_eq k ((r : ℂ) ^ k * L (sample p k v w u 0 b)))
  have estimate := sub.norm_le_of_bounded
    (major.hasSum.mul_left ((r / ρ) ^ (k + 1) * ‖b‖ * M))
    (term_bound (terms h hp).1 hr hrρ.le small hv hw hU hm bound b)
  have tail : (r / ρ) ^ (k + 1) * ‖b‖ * M * S ≤ r ^ k * (ε / 2) * M := by
    calc
      _ = r ^ k * (r * (‖b‖ * S / ρ ^ (k + 1))) * M := by rw [div_pow, pow_succ r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left tiny.le (by positivity)) hm
  rw [norm_sub_rev] at estimate
  have le := (norm_sub_norm_le _ _).trans (estimate.trans tail)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at le
  apply le_of_mul_le_mul_left _ (pow_pos hr k)
  linarith

/-- The projected field in the normalized coordinates. -/
def profile (f : Space → Space) (x v w u : Space) (r : ℝ) (b : Space) (z : ℝ × ℝ) : ℂ :=
  ↑⟪f (x + r • planePoint v w u r z), b⟫

theorem profile_sum (hp : HasFPowerSeriesAt f p x) (v w : Space) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), ∀ u : Space, ‖u‖ ≤ 1 → ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 →
      ∀ b, HasSum (fun n => (r : ℂ) ^ n * sample p n v w u r b z) (profile f x v w u r b z) := by
  obtain ⟨δ, hd, ball⟩ := Metric.mem_nhds_iff.mp hp.eventually_hasSum
  let R := ‖v‖ + ‖w‖ + 1
  have small : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), r * R < δ := by
    have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const R
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, small,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)] with r hr le one
  change 0 < r at hr
  intro u hu z hz b
  have near : r • planePoint v w u r z ∈ Metric.ball (0 : Space) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hr.le) le
    rw [Prod.norm_def, max_le_iff] at hz
    unfold planePoint R
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hz.1
    · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hz.2
    · rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_one₀ one (norm_nonneg _) hu
  have hs : HasSum (fun n => Leading.term p n (r • planePoint v w u r z))
      (f (x + r • planePoint v w u r z)) := ball near
  let g := innerSL ℝ b
  simpa [g, Leading.term_smul, real_inner_smul_right, sample, profile, real_inner_comm b]
    using Complex.hasSum_ofReal.mpr (hs.map g g.continuous)

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
