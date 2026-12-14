import Mhd.Kyp.Hall.Locality.SampledFraction
import Mhd.Kyp.Hall.Locality.SampledRadius

/-!
# A common limiting fraction for the two physical radii

The scalar degree interval and the physical radius bracket give
a uniform additive error in site coordinates.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology

variable {m : ℕ}

/-- In original site coordinates the lower error is at most three
sites and the upper error is at most two. No optimization over the rate
is left in the definition of the limiting constant. -/
theorem uniform_radius (hm : 3 ≤ m) :
    fraction*m-3 ≤ (weakRadius m:ℝ) ∧ weakRadius m ≤ strictRadius m ∧
    (strictRadius m:ℝ) ≤ fraction*m+2 := by
  have hp : 0 < m := by omega
  obtain ⟨l,u⟩ := fraction_bounds hp
  rw [div_le_iff₀ (by positivity)] at l
  rw [le_div_iff₀ (by positivity)] at u
  obtain ⟨_,_,a,b,c⟩ := radius_bracket hm
  have a' : 2*(scalarDegree m:ℝ) ≤ weakRadius m + 2 := by exact_mod_cast a
  have c' : (strictRadius m:ℝ) ≤ 2*scalarDegree m := by exact_mod_cast c
  exact ⟨by linarith only [a',u],b,by linarith only [c',l]⟩

/-- Includes every convention between weak and strict feasibility. -/
theorem radius_limit (r : ℕ → ℕ)
    (h : ∀ m, 3 ≤ m → weakRadius m ≤ r m ∧ r m ≤ strictRadius m) :
    Tendsto (fun m => (r m:ℝ)/m) atTop (𝓝 fraction) := by
  have lo : Tendsto (fun m : ℕ => fraction-3/m) atTop (𝓝 fraction) := by
    simpa using (tendsto_const_nhds (x := fraction)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  have up : Tendsto (fun m : ℕ => fraction+2/m) atTop (𝓝 fraction) := by
    simpa using (tendsto_const_nhds (x := fraction)).add
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  refine lo.squeeze' up ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have hp : 0 < m := by omega
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact (uniform_radius hm).1.trans (Nat.cast_le.mpr (h m hm).1)
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hp : 0 < m := by omega
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Nat.cast_le.mpr (h m hm).2).trans (uniform_radius hm).2.2

theorem endpoint_limits :
    Tendsto (fun m => (weakRadius m:ℝ)/m) atTop (𝓝 fraction) ∧
    Tendsto (fun m => (strictRadius m:ℝ)/m) atTop (𝓝 fraction) :=
  ⟨radius_limit _ fun _ hm => ⟨le_rfl,(uniform_radius hm).2.1⟩,
    radius_limit _ fun _ hm => ⟨(uniform_radius hm).2.1,le_rfl⟩⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
