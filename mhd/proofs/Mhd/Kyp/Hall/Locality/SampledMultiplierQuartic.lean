import Mhd.Kyp.Hall.Locality.SampledMultiplierGrid
import Mhd.Kyp.Hall.Locality.SampledResonanceSparse

/-!
# Fourth-order remainder for separate multipliers

The finite bounds on both sides have the same quadratic coefficient.
They give the same explicit remainder on finite grids and in the limit.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Topology Set

variable {m d : ℕ} {η : ℝ}

private theorem quartic {q : ℝ} (hq : 0 ≤ q) (hr : q ≤ 4)
    (hl : q/2*η ≤ 1-η) (hu : 1-η ≤ q/(2*(1-q/8))) :
    |1-η-q/2| ≤ q^2/4 := by
  have hp : 0 < 2*(1-q/8) := by linarith only [hr]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2+q)
    linarith only [hl,pow_nonneg hq 3]
  apply le_of_mul_le_mul_left _ hp
  linarith only [(le_div_iff₀ hp).mp hu,mul_nonneg (sq_nonneg q)
    (show 0 ≤ 6-q by linarith only [hr])]

/-- A fourth-order remainder uniform in the degree and grid parity. -/
theorem bestError_multiplier_quartic (hm : 3 ≤ m) (hr : π^2*(2*(d:ℝ)/m)^2 ≤ 4) :
    |1-bestError m d - π^2/2*(2*(d:ℝ)/m)^2| ≤ π^4/4*(2*(d:ℝ)/m)^4 := by
  have h := quartic (η := bestError m d) (by positivity) hr
    (by linarith only [bestError_deficit hm d])
    (bestError_multiplier_deficit (by omega) (by linarith only [hr]))
  convert h using 1
  · congr 1
    ring
  ring

/-- The limiting deficit is bounded above by the finite curvature estimate. -/
theorem bandwidth_multiplier_deficit (hη : 0 < η) (hr : 0 < 1-π^2*bandwidth η^2/8) :
    1-η ≤ π^2*bandwidth η^2/(2*(1-π^2*bandwidth η^2/8)) := by
  have ht := ((bandwidth_limit hη).pow 2).const_mul (π^2)
  have hu := (ht.div_const 8).const_sub 1
  refine ge_of_tendsto (ht.div (hu.const_mul 2) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 2,hu.eventually_const_lt hr] with m hm hi
  have he := (passes_iff_error hη).mp (passes_degreeAt m hη)
  exact (sub_le_sub_left he.le 1).trans (bestError_multiplier_deficit hm hi)

/-- In limiting coordinates the quadratic deficit has a uniform quartic remainder. -/
theorem bandwidth_multiplier_quartic (hη : η ∈ Ioc (0:ℝ) 1) (hr : π^2*bandwidth η^2 ≤ 4) :
    |1-η - π^2/2*bandwidth η^2| ≤ π^4/4*bandwidth η^4 := by
  have ht := bandwidth_limit hη.1
  have he := bestError_limit (M := id) (D := fun m => degreeAt m η)
    (Ioc_subset_Icc_self hη) tendsto_id
    (Eventually.of_forall fun m => (passes_full_at m hη.1).degree_le) ht
  have hl : π^2/2*bandwidth η^2 * η ≤ 1-η := by
    apply le_of_tendsto_of_tendsto (((ht.pow 2).const_mul (π^2/2)).mul he) (he.const_sub 1)
    filter_upwards [eventually_ge_atTop 3] with m hm
    exact bestError_deficit hm _
  have h := quartic (η := η) (by positivity) hr (by linarith only [hl])
    (bandwidth_multiplier_deficit hη.1 (by linarith only [hr]))
  convert h using 1
  · congr 1
    ring
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
