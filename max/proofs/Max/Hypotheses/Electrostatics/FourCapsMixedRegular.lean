import Max.Hypotheses.Electrostatics.FourCapsMixed
import Max.Hypotheses.Electrostatics.ProfileExtrema
import Mathlib.Analysis.Normed.Module.Connected

/-! # Regular mixed levels with four separated components

On the sphere the multiplier is greater than one quarter. Thus all four
samples of the original value 24 still beat the new threshold by more
than 1/4000. Keep the mixed data fixed while varying the level in this
interval and avoid the finitely many critical values.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps.Mixed

open Metric

set_option autoImplicit false
noncomputable section

private def region (i : Option (Fin 3)) (z : Point) := margin i (boost (sources 0) z)

private theorem region_continuous (i : Option (Fin 3)) :
    ContinuousOn (region i) (sphere 0 1) :=
  (margin_continuous i).comp_continuousOn (continuous (sources_inside 0))

private theorem boundary {z : Point} (hz : z ∈ sphere 0 1) (i : Option (Fin 3))
    (h : region i z = 0) : profile rows strengths z < threshold := by
  rw [← sub_neg, covariance hz]
  exact mul_neg_of_pos_of_neg (multiplier_pos hz)
    (sub_neg.mpr (low_boundary (on_sphere (sources_inside 0) hz) i h))

private theorem multiplier_bound {z : Point} (hz : z ∈ sphere 0 1) :
    1 / 4 < kernel (den (sources 0) z) := by
  have hd := den_pos (sources_inside 0) (x := z) (by simpa using hz.le)
  have hu : den (sources 0) z ≤ 2 := by
    have h := real_inner_le_norm (sources 0) z
    rw [show ‖z‖ = 1 by simpa using hz] at h
    unfold den
    linarith [sources_inside 0]
  apply lt_kernel hd
  linarith [pow_le_pow_left₀ hd.le hu 3]

private theorem high (i : Option (Fin 3)) : ∃ z ∈ sphere (0 : Point) 1,
    0 < region i z ∧ threshold + 1 / 4000 < profile rows strengths z := by
  obtain ⟨x, hx, eq, pos⟩ := attained (t := 24) ⟨by norm_num [level], le_rfl⟩ i
  have hz := on_sphere (b := -sources 0) (by rw [norm_neg]; exact sources_inside 0) hx
  refine ⟨_, hz, ?_, ?_⟩
  · rwa [region, inverse (sources_inside 0) hx]
  have h := covariance hz
  rw [inverse (sources_inside 0) hx, eq, level] at h
  linarith [multiplier_bound hz]

variable {t : ℝ}

/-- Take the minimum of the margin and the excess over the desired level.
A zero of this minimum cannot lie on the boundary, where the excess is negative. -/
private theorem hit (ht : t ∈ Set.Icc threshold (threshold + 1 / 4000))
    (i : Option (Fin 3)) : ∃ z ∈ sphere (0 : Point) 1,
      profile rows strengths z = t ∧ 0 < region i z := by
  obtain ⟨x, hx, eq, _⟩ := attained (t := level) ⟨le_rfl, by norm_num [level]⟩ none
  let a := levelHomeomorph ⟨x, hx, eq⟩
  obtain ⟨b, hb, pos, above⟩ := high i
  have dim : 1 < Module.rank ℝ Point :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have cont := (region_continuous i).inf
    ((ProfileCritical.continuous rows_inside strengths).sub (continuousOn_const (c := t)))
  have lo : min (region i a.val) (profile rows strengths a.val - t) ≤ 0 :=
    (min_le_right _ _).trans (sub_nonpos.mpr (a.property.2.le.trans ht.1))
  have hi : 0 ≤ min (region i b) (profile rows strengths b - t) :=
    le_min pos.le (sub_nonneg.mpr (ht.2.trans above.le))
  obtain ⟨z, hz, zero⟩ := (isPreconnected_sphere dim 0 1).intermediate_value a.property.1 hb cont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨lo, hi⟩)
  change min (region i z) (profile rows strengths z - t) = 0 at zero
  have le := le_min_iff.mp zero.ge
  have ne : region i z ≠ 0 := fun e =>
    (boundary hz i e).not_ge (ht.1.trans (sub_nonneg.mp le.2))
  refine ⟨z, hz, sub_eq_zero.mp ?_, le.1.lt_of_ne ne.symm⟩
  exact ((min_choice _ _).resolve_left (fun e => ne (e.symm.trans zero))).symm.trans zero

theorem nearby (ht : t ∈ Set.Icc threshold (threshold + 1 / 4000)) :
    Nonempty (Fin 4 ↪ ConnectedComponents
      {z : Point // z ∈ sphere 0 1 ∧ profile rows strengths z = t}) := by
  obtain ⟨e⟩ := LevelBarrier.components (domain := sphere (0 : Point) 1)
    (P := fun p => profile rows strengths p = t) region region_continuous (hit ht)
    (fun h h' => disjoint h h')
    (fun i _ hp eq h => (boundary hp i h).not_ge (ht.1.trans eq.ge))
  exact ⟨(finSuccEquiv 3).toEmbedding.trans e⟩

/-- The regular value can be chosen arbitrarily close to the explicit
threshold from above, without changing any source or coefficient. -/
theorem regular_above {u : ℝ} (hu : threshold < u) :
    ∃ t ∈ Set.Ioo threshold u, t < 0 ∧
      (∀ z ∈ sphere (0 : Point) 1, profile rows strengths z = t →
        ¬ ProfileCritical.Critical rows strengths z) ∧
      Nonempty (Fin 4 ↪ ConnectedComponents
        {z : Point // z ∈ sphere 0 1 ∧ profile rows strengths z = t}) := by
  have h : threshold < min u (min 0 (threshold + 1 / 4000)) :=
    lt_min hu (lt_min signs.2.2.2 (by linarith))
  have fin := (ProfileCritical.finite_critical rows_independent rows_inside
    strengths_ne_zero).image (profile rows strengths)
  obtain ⟨t, ⟨lo, hi⟩, avoid⟩ := (Set.Ioo_infinite h).exists_notMem_finite fin
  rw [lt_min_iff, lt_min_iff] at hi
  exact ⟨t, ⟨lo, hi.1⟩, hi.2.1, fun z hz eq crit => avoid ⟨z, ⟨hz, crit⟩, eq⟩,
    nearby ⟨lo.le, hi.2.2.le⟩⟩

theorem exists_regular :
    ∃ t : ℝ, t < 0 ∧
      (∀ z ∈ sphere (0 : Point) 1, profile rows strengths z = t →
        ¬ ProfileCritical.Critical rows strengths z) ∧
      Nonempty (Fin 4 ↪ ConnectedComponents
        {z : Point // z ∈ sphere 0 1 ∧ profile rows strengths z = t}) := by
  obtain ⟨t, _, h⟩ := regular_above signs.2.2.2
  exact ⟨t, h⟩

end
end Max.Hypotheses.Electrostatics.FourCaps.Mixed
