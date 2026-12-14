import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Navier.FrozenTraceReplay.Anchors

/-! Accumulated local observation charges from a squared adjacent-error budget. -/

namespace Navier.FrozenTraceReplay

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {K W F S : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def adjacentVariation (faces : Finset F) (increments : F → K) : K :=
  ∑ i ∈ faces, |increments i|

/-- The cap on the duration times the face count cancels the spatial Cauchy-Schwarz factor. -/
theorem elapsed_variation_sq_le (windows : Finset W) (faces : Finset F) {width : K}
    (duration : W → K) (increment : W → F → K)
    (nonnegative : ∀ j ∈ windows, 0 ≤ duration j)
    (durationCap : ∀ j ∈ windows, duration j ≤ width) (faceCap : (faces.card : K) * width ≤ 1) :
    (∑ j ∈ windows, duration j * adjacentVariation faces (increment j)) ^ 2 ≤
      (∑ j ∈ windows, duration j) * ∑ j ∈ windows, ∑ i ∈ faces, increment j i ^ 2 := by
  have spatial (j : W) : (adjacentVariation faces (increment j)) ^ 2 ≤
      (faces.card : K) * ∑ i ∈ faces, increment j i ^ 2 := by
    simpa only [adjacentVariation, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq faces (fun _ : F => (1 : K))
        (fun i => |increment j i|)
  have temporal := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul windows (f := duration)
    (g := fun j => duration j * (adjacentVariation faces (increment j)) ^ 2)
    (r := fun j => duration j * adjacentVariation faces (increment j)) nonnegative
    (fun j hj => mul_nonneg (nonnegative j hj) (sq_nonneg _)) (fun j _ => by
      rw [mul_pow, pow_two (duration j), mul_assoc])
  refine temporal.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg nonnegative))
  refine Finset.sum_le_sum fun j hj => ?_
  have windowCard : duration j * (faces.card : K) ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (durationCap j hj) (Nat.cast_nonneg _)).trans faceCap
  calc
    _ ≤ duration j * ((faces.card : K) * ∑ i ∈ faces, increment j i ^ 2) :=
      mul_le_mul_of_nonneg_left (spatial j) (nonnegative j hj)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) windowCard

/-- The reported bracket charge is strictly below `1/2` under its elapsed and local budgets.
The squared estimate lets this comparison use exact rational constants. -/
theorem bracket_charge_lt_half (windows : Finset W) (faces : Finset F) (remaps : Finset S)
    {width : K} (duration : W → K) (increment : W → F → K)
    (evolutionCharge : W → K) (seamCharge : S → K)
    (nonnegative : ∀ j ∈ windows, 0 ≤ duration j)
    (durationCap : ∀ j ∈ windows, duration j ≤ width) (faceCap : (faces.card : K) * width ≤ 1)
    (elapsed : (∑ j ∈ windows, duration j) ≤ 1 / 4)
    (squared : (∑ j ∈ windows, ∑ i ∈ faces, increment j i ^ 2) ≤ 4560)
    (remapCount : (remaps.card : K) * width ≤ 3 / 8)
    (evolution : ∀ j ∈ windows, evolutionCharge j ≤
      (73 / 800) * duration j + (1 / 80) * (duration j * adjacentVariation faces (increment j)))
    (seam : ∀ j ∈ remaps, seamCharge j ≤ (7 / 48) * width) :
    (∑ j ∈ windows, evolutionCharge j) + (∑ j ∈ remaps, seamCharge j) < 1 / 2 := by
  let variation := ∑ j ∈ windows, duration j * adjacentVariation faces (increment j)
  have energy_nonnegative : 0 ≤ ∑ j ∈ windows, ∑ i ∈ faces, increment j i ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have square : variation ^ 2 ≤ (1140 : K) := by
    refine (elapsed_variation_sq_le windows faces duration increment nonnegative durationCap faceCap).trans ?_
    calc
      _ ≤ (1 / 4 : K) * (∑ j ∈ windows, ∑ i ∈ faces, increment j i ^ 2) :=
        mul_le_mul_of_nonneg_right elapsed energy_nonnegative
      _ ≤ (1 / 4 : K) * 4560 := mul_le_mul_of_nonneg_left squared (by norm_num)
      _ = _ := by norm_num
  have small : variation < (169 / 5 : K) := by
    by_contra! opposite
    have lower := pow_le_pow_left₀ (by norm_num : (0 : K) ≤ 169 / 5) opposite 2
    linarith only [lower, square]
  have evo := Finset.sum_le_sum evolution
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at evo
  change (∑ j ∈ windows, evolutionCharge j) ≤
    (73 / 800) * (∑ j ∈ windows, duration j) + (1 / 80) * variation at evo
  have remap := Finset.sum_le_sum seam
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm] at remap
  linarith only [evo, remap, elapsed, remapCount, small]

/-- Apply the numeric bracket budget to a partition of the actual scan edges. -/
theorem bracket_trace_charge_lt_half {Trace : Type*} (edges : List (K × Trace))
    (windows remaps : Finset (Fin edges.length)) (faces : Finset F) {width : K}
    (disjoint : Disjoint windows remaps) (cover : windows ∪ remaps = Finset.univ)
    (duration : Fin edges.length → K) (increment : Fin edges.length → F → K)
    (nonnegative : ∀ j ∈ windows, 0 ≤ duration j)
    (durationCap : ∀ j ∈ windows, duration j ≤ width) (faceCap : (faces.card : K) * width ≤ 1)
    (elapsed : (∑ j ∈ windows, duration j) ≤ 1 / 4)
    (squared : (∑ j ∈ windows, ∑ i ∈ faces, increment j i ^ 2) ≤ 4560)
    (remapCount : (remaps.card : K) * width ≤ 3 / 8)
    (evolution : ∀ j ∈ windows, (edges.get j).1 ≤
      (73 / 800) * duration j + (1 / 80) * (duration j * adjacentVariation faces (increment j)))
    (seam : ∀ j ∈ remaps, (edges.get j).1 ≤ (7 / 48) * width) :
    totalCharge edges < 1 / 2 := by
  have total : totalCharge edges = ∑ j : Fin edges.length, (edges.get j).1 := by
    rw [totalCharge, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [total, ← cover, Finset.sum_union disjoint]
  exact bracket_charge_lt_half windows faces remaps duration increment
    (fun j => (edges.get j).1) (fun j => (edges.get j).1) nonnegative
    durationCap faceCap elapsed squared remapCount evolution seam

end Navier.FrozenTraceReplay
