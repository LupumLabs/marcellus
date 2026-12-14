import Mhd.Kyp.Hall.Locality.SampledResonanceSparse

/-!
# Independent multipliers

A product of minimizers gives a bound for the enlarged degree.
The gain certified by the product of their separate norms has
vanishing slope, uniformly in the original degree.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Real
open Mhd.Kyp.Hall.Locality.CosineExchange

/-- Multiplying independent minimizers bounds the error at the combined degree. -/
theorem bestError_submultiplicative (m d h : ℕ) :
    bestError m (d+h) ≤ bestError m d * bestError m h := by
  by_contra! he
  have hp := (mul_nonneg (bestError_mem _ _).1 (bestError_mem _ _).1).trans_lt he
  obtain ⟨a,ha,hb⟩ := bestError_attained m d
  obtain ⟨b,hc,hd⟩ := bestError_attained m h
  obtain ⟨r,hr⟩ := ((Harmonics.of_coeff a).mul (Harmonics.of_coeff b)).to_coeff
  suffices PassesAt m (d+h) (bestError m (d+h)) from lt_irrefl _ ((passes_iff_error hp).mp this)
  refine ⟨r,by simpa only [cos_zero,ha,hc,one_mul] using hr 0,fun i => ?_⟩
  rw [node,hr,abs_mul]
  exact (mul_le_mul (hb i) (hd i) (abs_nonneg _) (bestError_mem _ _).1).trans_lt he

/-- Even the optimal separate multiplier has zero first-order gain. -/
theorem multiplier_zero_slope {M H : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    (hh : ∀ᶠ i in atTop, 0 < H i)
    (ht : Tendsto (fun i => 2*(H i:ℝ)/M i) atTop (𝓝 0)) :
    Tendsto (fun i => (1-bestError (M i) (H i))/(2*(H i:ℝ)/M i)) atTop (𝓝 0) := by
  have hu := (bestError_sparse_limit_of_pos hm hh ht).mul ht
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hh] with i hi hj
  field_simp

/-- No linear gain in the added bandwidth follows from the product of norms alone. -/
theorem multiplier_product_barrier {M H : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    (hh : ∀ᶠ i in atTop, 0 < H i)
    (ht : Tendsto (fun i => 2*(H i:ℝ)/M i) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ d, bestError (M i) d - bestError (M i) d * bestError (M i) (H i) <
      c * (2*(H i:ℝ)/M i) := by
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hh,
    (multiplier_zero_slope hm hh ht).eventually_lt_const hc] with i hi hj he d
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (bestError_mem (M i) (H i)).2)
    (bestError_mem (M i) d).2
  rw [mul_sub,mul_one] at h
  exact h.trans_lt ((div_lt_iff₀ (by positivity)).mp he)

/-- The corresponding mass bound is valid below the vanishing degree. -/
theorem minimumMass_supermultiplicative {m d h : ℕ} (hr : d+h < m/2) :
    minimumMass m d * minimumMass m h ≤ minimumMass m (d+h) := by
  have hd : d < m/2 := by omega
  have hh : h < m/2 := by omega
  have hu := bestError_submultiplicative m d h
  rw [bestError,if_pos hr,bestError,if_pos hd,bestError,if_pos hh,← mul_inv] at hu
  have hd' := zero_lt_one.trans_le (minimumMass_spec hd).2.2.1
  have hh' := zero_lt_one.trans_le (minimumMass_spec hh).2.2.1
  exact (inv_le_inv₀ (zero_lt_one.trans_le (minimumMass_spec hr).2.2.1) (mul_pos hd' hh')).mp hu

/-- At mass six the product bound certifies a quadratic increment with
coefficient 3π². The actual increment may be larger. -/
theorem critical_multiplier_mass_limit {M D H : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    (hd : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 fraction))
    (hh : ∀ᶠ i in atTop, 0 < H i)
    (ht : Tendsto (fun i => 2*(H i:ℝ)/M i) atTop (𝓝 0)) :
    Tendsto (fun i => (minimumMass (M i) (D i) * minimumMass (M i) (H i) -
      minimumMass (M i) (D i))/(2*(H i:ℝ)/M i)^2) atTop (𝓝 (3*π^2)) := by
  have hu := minimumMass_limit (show (1:ℝ) ∈ Set.Ioc 0 1 by simp) hm
    (D := H) (by rw [bandwidth_one]; exact ht)
  have he := ((critical_mass_limit hm hd).mul hu).mul (bestError_sparse_limit_of_pos hm hh ht)
  rw [show (6:ℝ)*1⁻¹*(π^2/2) = 3*π^2 by ring] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hh,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hk hj
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at hj
  have : 2*H i*2 < M i := by exact_mod_cast hj
  have hr : H i < M i/2 := by omega
  have hp := zero_lt_one.trans_le (minimumMass_spec hr).2.2.1
  rw [bestError,if_pos hr,← mul_div_assoc,mul_sub,mul_one,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
