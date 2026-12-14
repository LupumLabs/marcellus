import Mhd.Kyp.Hall.Locality.SampledEndpoint
import Mhd.Kyp.Hall.Locality.LocalIntervals

/-!
# Strict recovery within two sites

A passing polynomial supplies a strict trial at the enlarged radius.
Averaging and mixing with it allows any positive increase in rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Kyp.Hall.Locality.CosineExchange

variable {m R : ℕ} {l L : ℝ}

/-- The rate increase can be arbitrarily small. If strict storage
already exists at R, local_strict_of_weak needs no additional sites. -/
theorem strict_at_any_larger_rate (hm : 3 ≤ m) (hl : l ∈ localWeakRates m R)
    (hL : l < L) : L ∈ localStrictRates m (R+2) := by
  have ht := strict_at_two_more hm ⟨l,hl⟩
  obtain ⟨hp,inst,B,hr,hs,hw⟩ := hl
  exact local_strict_of_weak ⟨hp,inst,B,fun i j hij => hr i j (by omega),hs,hw⟩ ht hL

theorem strict_recovery (hm : 3 ≤ m) (hl : l ∈ localWeakRates m R) :
    24*l ∈ localStrictRates m (R+2) :=
  strict_at_any_larger_rate hm hl (by linarith only [hl.1])

/-- A mass criterion for divergence along a sequence of radii. -/
theorem diverges {r : ℕ → ℕ} {rate M : ℕ → ℝ}
    (h : ∀ᶠ m in atTop, rate m ∈ localWeakRates m (r m) ∧
      ∃ w, Moments (r m/2+1) (node m) w ∧ mass w = M m)
    (hl : Tendsto M atTop (𝓝 6)) :
    Tendsto (fun m : ℕ => rate m/(m:ℝ)^2) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  have ht : Tendsto (fun m => 16*c^2*(M m+1)*(M m-6)) atTop (𝓝 0) := by
    simpa using ((hl.add_const 1).const_mul (16*c^2)).mul (hl.sub_const 6)
  filter_upwards [eventually_ge_atTop 3,h,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 75*(5/14)^4))] with m hm hf hb
  obtain ⟨⟨hp,inst,B,hr,hs,hw⟩,w,he,ha⟩ := hf
  by_contra! bad
  have hc : |rate m| ≤ c*(m:ℝ)^2 := by
    rw [abs_of_pos hp]
    exact ((div_lt_iff₀ (by positivity)).mp bad).le
  rw [← ha] at hb
  exact hb.not_ge (mass_gap hm hs hw hr he hc)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
