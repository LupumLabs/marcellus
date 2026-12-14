import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A closed planar curve whose directions turn strictly counterclockwise at each parameter
meets every ray from the origin. The curve may wind several times. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter Topology

set_option autoImplicit false

def directionCross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private theorem directionCross_mul (k z w : ℂ) :
    directionCross (k * z) (k * w) = Complex.normSq k * directionCross z w := by
  simp only [directionCross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem arg_lt_of_directionCross {z w : ℂ} (h : 0 < directionCross z w)
    (near : z.arg - Real.pi < w.arg) : z.arg < w.arg := by
  have hz : z ≠ 0 := by rintro rfl; simp [directionCross] at h
  have hw : w ≠ 0 := by rintro rfl; simp [directionCross] at h
  have id : (‖w‖ * ‖z‖) * Real.sin (w.arg - z.arg) = directionCross z w := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz, Complex.cos_arg hw, Complex.sin_arg]
    unfold directionCross
    field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hw]
  have hs : 0 < Real.sin (w.arg - z.arg) :=
    (mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz))).mp (id ▸ h)
  by_contra! le
  exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr le) (by linarith)).not_gt hs

private theorem closed_curve_reaches_cut {z : ℝ → ℂ} {T : ℝ} (period : 0 < T)
    (cont : Continuous z) (closed : z T = z 0)
    (turns : ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[>] t, 0 < directionCross (z t) (z s)) :
    ∃ t ∈ Icc 0 T, z t ∉ Complex.slitPlane := by
  by_contra! inside
  have contArg : ContinuousOn (fun t => (z t).arg) (Icc 0 T) :=
    Complex.continuousOn_arg.comp cont.continuousOn inside
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr period.le) contArg
  have exists_max : ∃ u ∈ Ico 0 T, IsMaxOn (fun s => (z s).arg) (Icc 0 T) u := by
    rcases ht.2.eq_or_lt with h | h
    · subst t
      refine ⟨0, ⟨le_rfl, period⟩, isMaxOn_iff.mpr fun s hs => ?_⟩
      simpa only [closed] using isMaxOn_iff.mp hmax s hs
    · exact ⟨t, ⟨ht.1, h⟩, hmax⟩
  obtain ⟨u, hu, hmax⟩ := exists_max
  have contAt : ContinuousAt (fun t => (z t).arg) u :=
    (Complex.continuousAt_arg (inside u ⟨hu.1, hu.2.le⟩)).comp cont.continuousAt
  have low : ∀ᶠ s in 𝓝 u, (z u).arg - Real.pi < (z s).arg :=
    continuousAt_const.eventually_lt contAt (sub_lt_self _ Real.pi_pos)
  have after : ∀ᶠ s in 𝓝[>] u, u < s := self_mem_nhdsWithin
  have below : ∀ᶠ s in 𝓝[>] u, s < T := (gt_mem_nhds hu.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hturn, hlo, ha, hb⟩ :=
    ((turns u hu).and ((low.filter_mono nhdsWithin_le_nhds).and (after.and below))).exists
  exact (isMaxOn_iff.mp hmax s ⟨hu.1.trans ha.le, hb.le⟩).not_gt (arg_lt_of_directionCross hturn hlo)

/-- Each direction has a source parameter, even when several laps cover the same ray. -/
theorem closed_curve_reaches_ray {z : ℝ → ℂ} {T : ℝ} (period : 0 < T)
    (cont : Continuous z) (closed : z T = z 0) (nonzero : ∀ t ∈ Icc 0 T, z t ≠ 0)
    (turns : ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[>] t, 0 < directionCross (z t) (z s))
    {w : ℂ} (hw : w ≠ 0) :
    ∃ t ∈ Icc 0 T, ∃ a : ℝ, 0 < a ∧ z t = (a : ℂ) * w := by
  let k := -w⁻¹
  have hk : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hw)
  obtain ⟨t, ht, out⟩ := closed_curve_reaches_cut (z := fun s => k * z s) period
    (continuous_const.mul cont) (by rw [closed]) (by
      intro s hs
      filter_upwards [turns s hs] with u hu
      exact (directionCross_mul k (z s) (z u)) ▸ mul_pos (Complex.normSq_pos.mpr hk) hu)
  simp only [Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at out
  have hreal : k * z t = ((k * z t).re : ℂ) := Complex.ext (by simp) (by simpa using out.2)
  have neg : (k * z t).re < 0 := lt_of_le_of_ne out.1 (fun heq =>
    mul_ne_zero hk (nonzero t ht) (by simpa [heq] using hreal))
  refine ⟨t, ht, -(k * z t).re, neg_pos.mpr neg, ?_⟩
  calc
    z t = -(k * z t) * w := by dsimp [k]; field_simp
    _ = ((-(k * z t).re : ℝ) : ℂ) * w := by
      conv_lhs => rw [hreal]
      simp

end Max.MovingPlanar.PlanarMesh
