import Max.Hypotheses.Electrostatics.ExteriorStability

/-! # Persistence without a uniform uniqueness neighborhood -/

namespace Max.Hypotheses.Electrostatics.ExteriorStability

set_option autoImplicit false

open Filter Topology

/-- On a compact interval the sole base zero can stay regular on a constant
branch while a second zero approaches it. The spatial map agrees with the
identity near zero for each fixed parameter, but the neighborhood shrinks. -/
theorem persistence_without_exact_count :
    ∃ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) ∧
      zeros (Set.Icc (-1) 1) (F 0) = {0} ∧
      (∀ t, F t 0 = 0 ∧ Function.Bijective (fderiv ℝ (F t) 0)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), zeros (Set.Icc (-1) 1) (F t) = {0, t} ∧
        (zeros (Set.Icc (-1) 1) (F t)).ncard = 2 := by
  let F : ℝ → ℝ → ℝ := fun t x => min x |x - t|
  have h0 : F 0 = id := by
    funext x
    simp only [F, sub_zero, min_eq_left (le_abs_self x), id_eq]
  have hz : ∀ t, F t 0 = 0 := fun t => min_eq_left (abs_nonneg _)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.min (continuous_snd.sub continuous_fst).abs
  · rw [h0]
    ext x
    simp [zeros]
    rintro rfl
    simp
  · intro t
    have he : F t =ᶠ[𝓝 0] id := by
      by_cases ht : t = 0
      · rw [ht, h0]
      have hc : ContinuousAt (fun x : ℝ => |x - t|) 0 :=
        (continuousAt_id.sub continuousAt_const).abs
      have hp : (0 : ℝ) < |0 - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht))
      filter_upwards [continuousAt_id.eventually_lt hc hp] with x hx
      exact min_eq_left hx.le
    rw [he.fderiv_eq, fderiv_id]
    exact ⟨hz t, Function.bijective_id⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t ht hlt
  have hp : 0 < t := ht
  have he : zeros (Set.Icc (-1) 1) (F t) = {0, t} := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      rcases min_eq_iff.mp hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (sub_eq_zero.mp (abs_eq_zero.mp h.1))
    · rintro (rfl | hx)
      · exact ⟨⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, hz t⟩
      · have he : x = t := hx
        subst x
        exact ⟨⟨(neg_nonpos.mpr zero_le_one).trans hp.le, le_of_lt hlt⟩, by simp [F, hp.le]⟩
  exact ⟨he, by rw [he, Set.ncard_pair hp.ne]⟩

end Max.Hypotheses.Electrostatics.ExteriorStability
