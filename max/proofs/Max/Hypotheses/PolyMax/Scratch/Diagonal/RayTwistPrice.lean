import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGlobal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentResidual

/-! # Fixed-array cost after quantitative fold exhaustion

A tail below one half leaves no integer loss in the population
estimate. Before passing to integers it bounds the grouped residual
for every menu, including choices made after the level or sample.
Only the fold grid is charged in the integer estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistPrice

open Electrostatics Level RayReached RayAtlas RayTwistTail RayTwistGlobal RayFoldZone
open Set MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L k b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {ε : ℝ≥0∞} {C : ℝ}

theorem outside (s : Sample p q 0 z) (A : Atlas (ends s)) (k b : ℕ) (D : ℝ) :
    RayFoldLoss.rest s A k b D ≤ RaySpatial.mass p q A (zone p q k b)ᶜ := by
  rw [RayFoldLoss.rest,← one_mul (RaySpatial.mass p q A _),← setLIntegral_const]
  exact (lintegral_mono (fun x => tsub_le_self)).trans
    (lintegral_mono_set (compl_subset_compl.mpr subset_union_left))

theorem grouped {ι : Type} [Fintype ι] {l : ℕ}
    (low : remainder p q b L ε) (high : L ≤ k)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (π : ι → RaySignedPlan.Plan n l)
    (d : ℕ) (D : ℝ) :
    RayMomentResidual.rest s A π k b d D < ε := by
  apply lt_of_le_of_lt _ (low _ _ s A)
  exact (RayMomentResidual.original s A π k b d D).trans
    ((outside s A k b D).trans (measure_mono (contains high)))

theorem count (hc : RayFoldPhysical.Constants C b) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (low : remainder p q b L (1/2)) (high : L ≤ k)
    (s : Sample p q 0 z) : m ≤ n + 2 * price n k b := by
  obtain ⟨A⟩ := charts hp hq 0 s
  let R := RaySpatial.mass p q A (zone p q k b)ᶜ
  have sm : R < 1/2 := lt_of_le_of_lt (measure_mono (contains high)) (low _ _ s A)
  have paid := (RayFoldLoss.unweighted hc k hp hq s A).2
  have tiny : 2*R < 1 := by
    rw [mul_comm,← ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    exact sm
  have bd : (m : ℝ≥0∞) < ↑(n + 2*price n k b) + 1 := by
    apply lt_of_le_of_lt paid
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,← add_assoc]
    exact ENNReal.add_lt_add_left (by finiteness) tiny
  rw [← Nat.cast_one (R := ℝ≥0∞),← Nat.cast_add] at bd
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp bd)

theorem eventual (hc : RayFoldPhysical.Constants C b) (good : RayTwistGeneric.Regular (p,q))
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∀ᶠ L in atTop, ∀ k ≥ L, ∀ m : ℕ, ∀ z : Fin m → Space,
      Sample p q 0 z → m ≤ n + 2 * price n k b := by
  filter_upwards [small good hp hq b (show (0:ℝ≥0∞) < 1/2 by norm_num)]
    with L low k high _ _ s using count hc hp hq low high s

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistPrice
