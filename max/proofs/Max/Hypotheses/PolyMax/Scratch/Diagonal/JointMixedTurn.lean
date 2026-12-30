import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A scalar local maximum forces a change in the sign of the derivative

An interval of incoming points on both sides has height at most the
terminal height. A common strict derivative orientation at all regular
points of the punctured interval is impossible.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTurn

open Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

theorem impossible (f g : ℝ → ℝ) (d : ℝ) (diff : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (turn : ∀ᶠ t in 𝓝[≠] (0:ℝ), f t ≤ f 0 ∧ 0 < d * g t) : False := by
  have near := diff.and (eventually_nhdsWithin_iff.mp turn)
  obtain ⟨r,pos,localize⟩ := Metric.eventually_nhds_iff.mp near
  let h := r/2
  have hp : 0 < h := half_pos pos
  have ok (t) (ht : t ∈ Icc (-h) h) :
      HasDerivAt f (g t) t ∧ (t ≠ 0 → f t ≤ f 0 ∧ 0 < d * g t) := by
    apply localize
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self pos)
  have ct : ContinuousOn f (Icc (-h) h) :=
    fun t ht => (ok t ht).1.continuousAt.continuousWithinAt
  have low := neg_lt_zero.mpr hp
  have right := ((ok h ⟨low.le.trans hp.le,le_rfl⟩).2 hp.ne').1
  have left := ((ok (-h) ⟨le_rfl,low.le.trans hp.le⟩).2 low.ne).1
  rcases le_total 0 d with hd|hd
  · have sub : Icc 0 h ⊆ Icc (-h) h := Icc_subset_Icc low.le le_rfl
    obtain ⟨t,intr,eq⟩ := exists_hasDerivAt_eq_slope f g hp (ct.mono sub)
      fun t ht => (ok t (sub (Ioo_subset_Icc_self ht))).1
    have sign := ((ok t (sub (Ioo_subset_Icc_self intr))).2 intr.1.ne').2
    rw [eq] at sign
    exact sign.not_ge (mul_nonpos_of_nonneg_of_nonpos hd
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr right) (sub_nonneg.mpr hp.le)))
  have sub : Icc (-h) 0 ⊆ Icc (-h) h := Icc_subset_Icc le_rfl hp.le
  obtain ⟨t,intr,eq⟩ := exists_hasDerivAt_eq_slope f g low (ct.mono sub)
    fun t ht => (ok t (sub (Ioo_subset_Icc_self ht))).1
  have sign := ((ok t (sub (Ioo_subset_Icc_self intr))).2 intr.2.ne).2
  rw [eq] at sign
  exact sign.not_ge (mul_nonpos_of_nonpos_of_nonneg hd
    (div_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr low.le)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTurn
