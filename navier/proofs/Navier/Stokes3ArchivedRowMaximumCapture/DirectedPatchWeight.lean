import Navier.Stokes3ArchivedRowMaximumCapture.DirectedTurnTrig
import Navier.PeriodicPatchTractionSource.Term
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

/-! A rational directed operand for the original wrapped X-patch weight. -/

namespace NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Trace Lattice Supplier
open DirectedTurnTrig
open Observation.DegreeTwoFixtureNormal (primaryPatch)
open DegreeTwoSignedRow (patchWeight)
open Navier.PeriodicPatchTractionSource.Term (corners_lower corners_upper)

set_option autoImplicit false

structure Interval where
  lo : ℚ
  hi : ℚ

namespace Interval

def Contains (x : Interval) (a : ℝ) : Prop := (x.lo : ℝ) ≤ a ∧ a ≤ (x.hi : ℝ)

def point (a : ℚ) : Interval := ⟨a, a⟩

theorem point_contains (a : ℚ) : (point a).Contains (a : ℝ) := ⟨le_rfl, le_rfl⟩

def mul (x y : Interval) : Interval :=
  let ac := x.lo * y.lo
  let ad := x.lo * y.hi
  let bc := x.hi * y.lo
  let bd := x.hi * y.hi
  ⟨min (min ac ad) (min bc bd), max (max ac ad) (max bc bd)⟩

theorem mul_contains {x y : Interval} {a b : ℝ} (hx : x.Contains a) (hy : y.Contains b) :
    (x.mul y).Contains (a * b) := by
  simp only [Contains, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · refine corners_lower _ _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2 ?_ ?_ ?_ ?_
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine corners_upper _ _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2 ?_ ?_ ?_ ?_
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Round outwards onto the common Q48 denominator before summing row endpoints. -/
def roundQ48 (x : Interval) : Interval :=
  ⟨(⌊x.lo * 281474976710656⌋ : ℚ) / 281474976710656,
   (⌈x.hi * 281474976710656⌉ : ℚ) / 281474976710656⟩

theorem roundQ48_contains {x : Interval} {a : ℝ} (hx : x.Contains a) :
    (x.roundQ48).Contains a := by
  have positive : 0 < (281474976710656 : ℝ) := by norm_num
  have down : (⌊x.lo * 281474976710656⌋ : ℝ) ≤ (x.lo : ℝ) * 281474976710656 := by
    exact_mod_cast Int.floor_le (x.lo * 281474976710656)
  have up : (x.hi : ℝ) * 281474976710656 ≤ (⌈x.hi * 281474976710656⌉ : ℝ) := by
    exact_mod_cast Int.le_ceil (x.hi * 281474976710656)
  simp only [Contains, roundQ48, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  exact ⟨((div_le_iff₀ positive).mpr down).trans hx.1, hx.2.trans ((le_div_iff₀ positive).mpr up)⟩

end Interval

private def around (a : ℚ) : Interval := ⟨a - trigError, a + trigError⟩

private theorem around_contains {a : ℚ} {x : ℝ} (h : |(a : ℝ) - x| ≤ (trigError : ℝ)) :
    (around a).Contains x := by
  have difference := abs_le.mp h
  simp only [around, Interval.Contains, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith [difference.2], by linarith [difference.1]⟩

private def reciprocalAngle (u : ℚ) : Interval :=
  ⟨(piUpper * |u|)⁻¹, (piLower * |u|)⁻¹⟩

private theorem reciprocal_contains {u : ℚ} (nonzero : (u : ℝ) ≠ 0) :
    (reciprocalAngle u).Contains (Real.pi * |(u : ℝ)|)⁻¹ := by
  have magnitude : 0 < |(u : ℝ)| := abs_pos.mpr nonzero
  have lowPositive : 0 < (piLower : ℝ) := by norm_num [piLower]
  have anglePositive := mul_pos Real.pi_pos magnitude
  simp only [reciprocalAngle, Interval.Contains, Rat.cast_inv, Rat.cast_mul, Rat.cast_abs]
  refine ⟨?_, ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le anglePositive
      (mul_le_mul_of_nonneg_right pi_bounds.2 magnitude.le)
  · simpa only [one_div] using one_div_le_one_div_of_le (mul_pos lowPositive magnitude)
      (mul_le_mul_of_nonneg_right pi_bounds.1 magnitude.le)

/-- A zero frequency gives one. A nonzero exact integer argument gives zero.
All other ratios use a signed sine interval and positive reciprocal endpoints. -/
def sinc (u : ℚ) : Interval :=
  if u = 0 then Interval.point 1
  else if u = (⌊u⌋ : ℚ) then Interval.point 0
  else (around (trig (|u| / 2)).2).mul (reciprocalAngle u)

theorem sinc_contains (u : ℚ) : (sinc u).Contains (Real.sinc (Real.pi * (u : ℝ))) := by
  by_cases zero : u = 0
  · subst u
    simpa [sinc] using Interval.point_contains 1
  have nonzero : (u : ℝ) ≠ 0 := by exact_mod_cast zero
  have productNonzero := mul_ne_zero Real.pi_ne_zero nonzero
  rw [sinc, if_neg zero]
  by_cases integral : u = (⌊u⌋ : ℚ)
  · rw [if_pos integral]
    have integer : (u : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast integral
    have sinZero : Real.sin (Real.pi * (u : ℝ)) = 0 := by
      rw [integer, mul_comm]
      exact Real.sin_int_mul_pi _
    simpa only [Real.sinc_of_ne_zero productNonzero, sinZero, zero_div, Rat.cast_zero]
      using Interval.point_contains 0
  · rw [if_neg integral]
    have magnitude := abs_pos.mpr nonzero
    have anglePos := mul_pos Real.pi_pos magnitude
    have even : Real.sinc (Real.pi * (u : ℝ)) = Real.sinc (Real.pi * |(u : ℝ)|) := by
      rcases le_or_gt 0 (u : ℝ) with nonneg | neg
      · rw [abs_of_nonneg nonneg]
      · rw [abs_of_neg neg, mul_neg, Real.sinc_neg]
    have sine := around_contains (trig_error (|u| / 2)).2
    have angle : 2 * Real.pi * ((|u| / 2 : ℚ) : ℝ) = Real.pi * |(u : ℝ)| := by
      simp only [Rat.cast_div, Rat.cast_abs, Rat.cast_ofNat]
      ring
    rw [angle] at sine
    rw [even, Real.sinc_of_ne_zero anglePos.ne', div_eq_mul_inv]
    exact Interval.mul_contains sine (reciprocal_contains nonzero)

private noncomputable def patchOfTurns : Patch :=
  Patch.ofTurns fixtureLengths 0 true (7 / 20) ![9 / 10, 22 / 25] ![4 / 15, 6 / 25]
    (fun i => by fin_cases i <;> norm_num)

private theorem primary_contact : primaryPatch = patchOfTurns := by
  unfold primaryPatch patchOfTurns Patch.ofTurns
  congr 1
  · norm_num [fixtureLengths]
  · funext i
    fin_cases i <;> norm_num [fixtureLengths, tangent, Matrix.cons_val_two]
  · funext i
    fin_cases i <;> norm_num [fixtureLengths, tangent, Matrix.cons_val_two]

/-- The unwrapped midpoint turns are exactly 7/20, 31/30 and 1. -/
def midpoint (l : Mode) (sourceTurn : ℚ) : ℚ :=
  (l 0 : ℚ) * (7 / 20) + (l 1 : ℚ) * (31 / 30) + (l 2 : ℚ) + sourceTurn

private theorem weight_value (l : Mode) (sourceTurn : ℚ) :
    patchWeight fixtureLengths primaryPatch l (2 * Real.pi * (sourceTurn : ℝ)) =
      Real.sinc (Real.pi * (((l 1 : ℚ) * (4 / 15)) : ℝ)) *
        Real.sinc (Real.pi * (((l 2 : ℚ) * (6 / 25)) : ℝ)) *
        Real.cos (2 * Real.pi * (midpoint l sourceTurn : ℝ)) := by
  rw [primary_contact]
  unfold patchOfTurns patchWeight
  rw [Observation.HeatRowPhase.angle_ofTurns, Observation.HeatRowPhase.symbol_ofTurns]
  simp only [midpoint, show tangent (0 : Fin 3) 0 = 1 by decide,
    show tangent (0 : Fin 3) 1 = 2 by decide, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat]
  have first : Real.pi * (l 1 : ℝ) * (4 / 15) = Real.pi * ((l 1 : ℝ) * (4 / 15)) := by ring
  have second : Real.pi * (l 2 : ℝ) * (6 / 25) = Real.pi * ((l 2 : ℝ) * (6 / 25)) := by ring
  rw [first, second]
  congr 2
  ring

/-- The normalized signed weight uses the exact original phase and patch, then one Q48 rounding. -/
def weight (l : Mode) (sourceTurn : ℚ) : Interval :=
  (((sinc ((l 1 : ℚ) * (4 / 15))).mul (sinc ((l 2 : ℚ) * (6 / 25)))).mul
    (around (trig (midpoint l sourceTurn)).1)).roundQ48

theorem weight_contains (l : Mode) (sourceTurn : ℚ) :
    (weight l sourceTurn).Contains
      (patchWeight fixtureLengths primaryPatch l (2 * Real.pi * (sourceTurn : ℝ))) := by
  rw [weight_value]
  have bracket := Interval.roundQ48_contains (Interval.mul_contains
    (Interval.mul_contains (sinc_contains ((l 1 : ℚ) * (4 / 15))) (sinc_contains ((l 2 : ℚ) * (6 / 25))))
    (around_contains (trig_error (midpoint l sourceTurn)).1))
  simpa only [weight, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat] using bracket

/-- The phase branch uses the raw lattice index, while the patch coordinates use the mapped mode. -/
def rawTurn (n : Mode) : ℚ := ∑ i, (n i : ℚ) * PrimarySeeds.turns i

theorem archived_weight_contains (n : Mode) :
    (weight (frequency fixtureK n) (rawTurn n)).Contains
      (patchWeight fixtureLengths primaryPatch (frequency fixtureK n)
        (Residual.phaseAngle (fun i => (PrimarySeeds.turns i : ℝ)) n)) := by
  simpa only [rawTurn, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Residual.phaseAngle] using
    weight_contains (frequency fixtureK n) (rawTurn n)

end NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.Interval.mul_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.Interval.mul_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.Interval.roundQ48_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.Interval.roundQ48_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.sinc_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.sinc_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.weight_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.weight_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.archived_weight_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedPatchWeight.archived_weight_contains
