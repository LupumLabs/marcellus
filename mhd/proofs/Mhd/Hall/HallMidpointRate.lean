import Mhd.Hall.HallTerminalEnergy

/-!
# Native quadratic rate for a Hall midpoint step

The signed difference work depends on the comparator fluctuation. The
constant guide drops out because its native current vanishes.
-/

namespace Mhd.HallMidpoint

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (pair)
open Mhd.HallTerminalEnergy (growthForm native_hall_difference_work)
open Mhd.NativeHallGuide

variable {Site : Type*}

/-- Faraday's native face rate for the full magnetic field. -/
noncomputable def rate (grid : Grid Site) (k : Site → ℝ) (b : Density Site) : Density Site :=
  -curl grid (electricField grid k b)

theorem rate_in_range (grid : Grid Site) (k : Site → ℝ) (b : Density Site) :
    rate grid k b ∈ LinearMap.range (curl grid) := by
  exact ⟨-electricField grid k b, by simp only [rate, map_neg]⟩

private theorem hallCross_scale (k c : ℝ) (u v : Triple) :
    hallCross k (c • u) (c • v) = c ^ 2 • hallCross k u v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross, smul_eq_mul] <;> ring

/-- The unit-sphere rate bound scales quadratically to any fluctuation. -/
theorem rate_smul (grid : Grid Site) (k : Site → ℝ) (c : ℝ) (b : Density Site) :
    rate grid k (c • b) = c ^ 2 • rate grid k b := by
  have h : electricField grid k (c • b) = c ^ 2 • electricField grid k b := by
    let cell : Density Site := fun q ↦
      hallCross (k q) (gatherEdges grid (current grid b) q) (gatherEdges grid (pairing grid b) q)
    calc
      electricField grid k (c • b) = scatter grid (c ^ 2 • cell) := by
        apply congrArg (scatter grid)
        funext q
        simp only [cell, map_smul, Pi.smul_apply, hallCross_scale]
      _ = c ^ 2 • electricField grid k b := (scatter grid).map_smul _ _
  simp only [rate, h, map_smul, smul_neg]

variable [Fintype Site]

private theorem metricPair_neg_right (grid : Grid Site) (a b : Density Site) :
    metricPair grid a (-b) = -metricPair grid a b := by
  rw [← neg_one_smul ℝ b, metricPair_smul_right, neg_one_mul]

private theorem constant_rate_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (b : Density Site) : metricPair grid (constant guide) (rate grid k b) = 0 := by
  rw [rate, metricPair_neg_right, curl_adjoint, current_constant]
  simp [metricPair, pair, dot]

/-- The fluctuation has zero instantaneous work even with the guide present. -/
theorem rate_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple) (z : Density Site) :
    metricPair grid z (rate grid k (z + constant guide)) = 0 := by
  have h : metricPair grid (z + constant guide) (rate grid k (z + constant guide)) = 0 := by
    rw [rate, metricPair_neg_right, curl_adjoint,
      (electricField_orthogonal grid k (z + constant guide)).1, neg_zero]
  simpa only [metricPair_add_left, constant_rate_work, add_zero] using h

/-- Testing the rate difference against `x-y` leaves only the work of the
comparator fluctuation on the quadratic rate of `x-y`. -/
theorem difference_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (x y : Density Site) :
    metricPair grid (x - y)
      (rate grid k (x + constant guide) - rate grid k (y + constant guide)) =
      -metricPair grid y (rate grid k (x - y)) := by
  have hxy : x + constant guide - (y + constant guide) = x - y := by abel
  calc
    _ = growthForm grid k (y + constant guide) (x - y) := by
      have h := native_hall_difference_work grid k (x + constant guide) (y + constant guide)
      rw [hxy] at h
      simpa only [rate, neg_sub_neg] using h
    _ = _ := by
      change -metricPair grid (gatherEdges grid (current grid (x - y)))
        (fun q ↦ hallCross (k q) (gatherEdges grid (current grid (y + constant guide)) q)
          (gatherEdges grid (pairing grid (x - y)) q)) = _
      rw [map_add, current_constant, add_zero, rate, metricPair_neg_right, curl_adjoint,
        electricField, scatter_adjoint, neg_neg]
      unfold metricPair pair
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      unfold dot hallCross
      ring

/-- info: 'Mhd.HallMidpoint.rate_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_work

/-- info: 'Mhd.HallMidpoint.difference_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_work

end Mhd.HallMidpoint
