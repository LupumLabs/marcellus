import Mhd.Kyp.Hall.Locality.SampledDenseInfimum
import Mhd.Kyp.Hall.Locality.SampledDenseTrial
import Mhd.Kyp.Hall.Locality.SampledDenseDual

/-!
# Strict improvements on the endpoint bounds

Correcting high modes by their third harmonics gives the lower bound.
The linear trial uses just two missing degrees. With only one missing
degree the sole normalized multiplier is constant. That case gives a
different limit, explaining the growing-gap hypothesis.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Finset

theorem denseSlope_lower : 12/11 ≤ denseSlope := by
  have h := gapCost_tendsto.comp
    (tendsto_atTop_mono (fun s => show s ≤ 3*s by omega) tendsto_id)
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with s hs
  apply ge_of_tendsto (gapCost_limit (by omega : 0 < 3*s))
  filter_upwards [eventually_ge_atTop (7*s)] with n hn
  have hd := denseDual hs hn
  rw [Dense.scaledMass,Nat.cast_mul,Nat.cast_ofNat]
  convert mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 12/11) using 1 <;> ring

theorem denseSlope_upper : denseSlope ≤ 39/20 := by
  refine (gapCost_slope (show 0 < 2 by decide)).1.trans ?_
  apply le_of_tendsto (gapCost_limit (by decide : 0 < 2))
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hu := denseTrial hn
  push_cast at hu
  rw [Dense.scaledMass,Nat.cast_ofNat]
  convert mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring

private theorem constant {g : ℝ → ℝ} (hg : Harmonics 0 g) (t : ℝ) : g t = g 0 := by
  induction hg with
  | wave k hk => simp [Nat.eq_zero_of_le_zero hk]
  | add _ _ ha hb => simp only [ha,hb]
  | scale _ _ h => simp only [h]

theorem bestError_last {n : ℕ} (hn : 0 < n) :
    bestError (2*n) (n-1) = (2*(n:ℝ)-1)⁻¹ := by
  obtain ⟨g,hg,hz,he⟩ := (meanMass_min (n := n) (r := 1) (by decide) hn).1
  have hc (t : ℝ) : g t = 1 := (constant hg t).trans hz
  simp only [hc,abs_one,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at he
  have h := (div_left_inj' (by positivity : 2*(n:ℝ) ≠ 0)).mp he
  rw [bestError,if_pos (by omega : n-1 < 2*n/2)]
  congr 1
  linarith only [h]

theorem last_degree_limit :
    Tendsto (fun n : ℕ => (1-2*((n-1:ℕ):ℝ)/(2*n:ℕ)) / bestError (2*n) (n-1))
      atTop (𝓝 2) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_sub 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [bestError_last hn,div_inv_eq_mul,Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
