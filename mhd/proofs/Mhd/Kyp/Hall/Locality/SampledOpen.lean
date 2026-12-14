import Mhd.Kyp.Hall.Locality.SampledCritical
import Mhd.Kyp.Hall.Locality.SampledThreshold

/-!
# The open threshold for a quadratic rate

The endpoint obstruction works for varying radii, arbitrary
subsequences of sizes and rates of either sign.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Mhd.HallCycle

/-- Along any feasible sequence approaching the limiting fraction,
the normalized rate escapes every bounded interval. -/
theorem critical_divergence {m R : ℕ → ℕ} {l : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun i => (R i:ℝ)/m i) atTop (𝓝 fraction))
    (hw : ∀ᶠ i in atTop, ∃ (_ : NeZero (2*m i)) (B : Storage (m i)),
      LiveSymm B ∧ Weak 0 (l i) B ∧ Radius (R i) B) :
    Tendsto (fun i => |l i|/(m i:ℝ)^2) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  obtain ⟨δ,hd,h⟩ := separation c
  have ht : Tendsto (fun i => ((R i:ℝ)+5)/m i) atTop (𝓝 fraction) := by
    simpa only [add_div,add_zero,Function.comp_def] using
      hr.add ((tendsto_const_div_atTop_nhds_zero_nat (5:ℝ)).comp hm)
  filter_upwards [hm.eventually (eventually_ge_atTop 3),hw,
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right fraction hd))] with i hi hw' hu
  obtain ⟨inst,B,hs,hw',hb⟩ := hw'
  have hp : 0 < (m i:ℝ) := by exact_mod_cast show 0 < m i by omega
  by_contra! hc
  have hl := ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hc).le
  exact ((div_lt_iff₀ hp).mp hu).not_ge (h hi hs hw' hb hl)

/-- A fixed quadratic rate coefficient works strictly at a given
fraction exactly on the open side of the threshold. -/
theorem quadratic_iff (β : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ R : ℕ, (R:ℝ) ≤ β*m ∧
      c*(m:ℝ)^2 ∈ localStrictRates m R) ↔ fraction < β := by
  refine ⟨?_,above⟩
  rintro ⟨c,hc,h⟩
  obtain ⟨δ,hd,hb⟩ := separation c
  obtain ⟨n,hn⟩ := exists_nat_gt (5/δ)
  obtain ⟨m,⟨R,hr,hl⟩,hm,h₁⟩ :=
    (h.and ((eventually_ge_atTop 3).and (eventually_ge_atTop n))).exists
  obtain ⟨hp,inst,B,hR,hs,hw⟩ := local_subset _ _ hl
  have ht := hb hm hs hw hR (abs_of_pos hp).le
  have ha := (div_lt_iff₀ hd).mp (hn.trans_le (Nat.cast_le.mpr h₁))
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg m)
  linarith only [hr,ht,ha]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
