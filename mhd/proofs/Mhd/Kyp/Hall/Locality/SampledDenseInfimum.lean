import Mhd.Kyp.Hall.Locality.SampledDenseGap
import Mhd.Kyp.Hall.Locality.SampledDenseFinite

/-!
# Recovering the endpoint slope from fixed gaps

For each positive gap r the cost overestimates the slope. The one-site
uncertainty in the inverse problem costs at most 1/(2r) of this estimate.
Consequently the infimum over fixed gaps equals their limit.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Dense Filter Set Topology

variable {r : ℕ}

private theorem gap_finite (hr : 0 < r) {n : ℕ} (hn : r < n) :
    (1-(r:ℝ)/n) * ((1-1/(2*(r:ℝ))) * scaledMass r n) ≤ denseSlope ∧
    denseSlope * (1-(r:ℝ)/n) ≤ scaledMass r n := by
  have hp : 0 < n := by omega
  have h := denseSlope_finite (m := 2*n) (d := n-r) (by omega) (by omega)
  have he : 2*(((n-r:ℕ):ℝ))/(2*n:ℕ) = 1-(r:ℝ)/n := by
    rw [Nat.cast_sub hn.le,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have hu : 1-(2*(((n-r:ℕ):ℝ))+1)/(2*n:ℕ) = (1-1/(2*(r:ℝ)))*((r:ℝ)/n) := by
    rw [Nat.cast_sub hn.le,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rwa [he,hu,sub_sub_cancel,mul_assoc (1-1/(2*(r:ℝ)))] at h

theorem gapCost_slope (hr : 0 < r) :
    denseSlope ≤ gapCost r ∧ (1-1/(2*(r:ℝ)))*gapCost r ≤ denseSlope := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ)).const_sub 1
  rw [sub_zero] at h
  have hl := h.const_mul denseSlope
  have hu := h.mul ((gapCost_limit hr).const_mul (1-1/(2*(r:ℝ))))
  rw [mul_one] at hl
  rw [one_mul] at hu
  exact ⟨le_of_tendsto_of_tendsto hl (gapCost_limit hr)
      ((eventually_gt_atTop r).mono fun _ hn => (gap_finite hr hn).2),
    le_of_tendsto hu ((eventually_gt_atTop r).mono fun _ hn => (gap_finite hr hn).1)⟩

theorem gapCost_tendsto : Tendsto gapCost atTop (𝓝 denseSlope) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).const_sub 1
  rw [sub_zero] at h
  have hu := tendsto_const_nhds (x := denseSlope) |>.div h one_ne_zero
  rw [div_one] at hu
  apply tendsto_const_nhds.squeeze' hu
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (gapCost_slope hr).1
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change gapCost r ≤ denseSlope / (1-1/2/(r:ℝ))
  rw [show (1:ℝ)/2/r = 1/(2*(r:ℝ)) by ring]
  exact (le_div_iff₀' (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))).mpr
    (gapCost_slope hr).2

theorem denseSlope_isGLB : IsGLB (gapCost '' Ioi 0) denseSlope := by
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    exact (gapCost_slope hr).1
  intro b hb
  exact ge_of_tendsto gapCost_tendsto
    ((eventually_gt_atTop 0).mono fun r hr => hb ⟨r,hr,rfl⟩)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
