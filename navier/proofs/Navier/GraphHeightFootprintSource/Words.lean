import Navier.GraphHeightFootprintSource.Bound
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Report

/-! Enclose the three signed Q(√2) numerators after the native accumulation. -/

namespace NavierHeightFootprintSource

open Navier.FreeSurfaceResponseCurl
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Clearing the positive rational denominators in this comparison gives the
integer comparison in ExactMean.sign. -/
def exactMeanSign (z : Radical) : Ordering :=
  let a := compare z.re 0
  let b := compare z.im 0
  if a = .eq then b
  else if b = .eq ∨ a = b then a
  else match compare (z.re ^ 2) (2 * z.im ^ 2) with
    | .gt => a
    | .lt => b
    | .eq => .eq

theorem exactMeanSign_denotes (z : Radical) : exactMeanSign z = compare (realRadical z) 0 := by
  rw [← GraphWindImpulse.Wake.radicalSign_denotes]
  have scaled (a b : ℚ) : compare (2 * a) (2 * b) = compare a b := by
    simpa only [cmp_eq_compare] using cmp_mul_pos_left (by norm_num : (0 : ℚ) < 2) a b
  have limb : compare (2 * z.im) 0 = compare z.im 0 := by simpa using scaled z.im 0
  have square : (2 * z.im) ^ 2 = 2 * (2 * z.im ^ 2) := by ring
  simp only [exactMeanSign, GraphWindImpulse.Wake.radicalSign, Continuation.Quadratic.sign,
    Projection.enstrophySign, limb, square, scaled]
  cases compare (z.re ^ 2) (2 * z.im ^ 2) <;> rfl

theorem realRadical_ofRat (value : ℚ) :
    realRadical (algebraMap ℚ Radical value) = (value : ℝ) :=
  realRadical.commutes value

def reciprocalBounds (power : ℕ) (z : Radical) : Radical × Radical :=
  let lo := algebraMap ℚ Radical (reciprocalPiLower ^ power) * z
  let hi := algebraMap ℚ Radical (reciprocalPiUpper ^ power) * z
  if exactMeanSign z = .lt then (hi, lo) else (lo, hi)

theorem reciprocalBounds_enclose (power : ℕ) (z : Radical) :
    realRadical (reciprocalBounds power z).1 ≤ realRadical z / Real.pi ^ power ∧
      realRadical z / Real.pi ^ power ≤ realRadical (reciprocalBounds power z).2 := by
  obtain ⟨nonnegative, lower, upper⟩ := reciprocalPi_bracket
  have lowerPower := pow_le_pow_left₀ nonnegative lower power
  have upperPower := pow_le_pow_left₀ (inv_nonneg.mpr Real.pi_pos.le) upper power
  simp only [reciprocalBounds, exactMeanSign_denotes, compare_lt_iff_lt,
    div_eq_mul_inv, ← inv_pow, mul_comm (realRadical z)]
  split_ifs with negative
  · simp only [map_mul, realRadical_ofRat, Rat.cast_pow]
    exact ⟨mul_le_mul_of_nonpos_right upperPower negative.le,
      mul_le_mul_of_nonpos_right lowerPower negative.le⟩
  · simp only [map_mul, realRadical_ofRat, Rat.cast_pow]
    exact ⟨mul_le_mul_of_nonneg_right lowerPower (le_of_not_gt negative),
      mul_le_mul_of_nonneg_right upperPower (le_of_not_gt negative)⟩

def groupedValue (numerators : Fin 3 → Radical) : ℝ :=
  ∑ power, realRadical (numerators power) / Real.pi ^ power.val

private def lowerMean (numerators : Fin 3 → Radical) : Radical :=
  ∑ power, (reciprocalBounds power.val (numerators power)).1

private def upperMean (numerators : Fin 3 → Radical) : Radical :=
  ∑ power, (reciprocalBounds power.val (numerators power)).2

/-- Use the lower word of the lower endpoint and the upper word of the upper endpoint. -/
def footprintWords (numerators : Fin 3 → Radical) : SignedWords :=
  ⟨(signedWords (lowerMean numerators)).lower, (signedWords (upperMean numerators)).upper⟩

theorem footprintWords_encloses (numerators : Fin 3 → Radical) :
    (footprintWords numerators).Encloses (groupedValue numerators) := by
  have lower : realRadical (lowerMean numerators) ≤ groupedValue numerators := by
    rw [lowerMean, map_sum, groupedValue]
    exact Finset.sum_le_sum fun power _ => (reciprocalBounds_enclose _ (numerators power)).1
  have upper : groupedValue numerators ≤ realRadical (upperMean numerators) := by
    rw [upperMean, map_sum, groupedValue]
    exact Finset.sum_le_sum fun power _ => (reciprocalBounds_enclose _ (numerators power)).2
  exact ⟨(signedWords_encloses _).1.trans lower, upper.trans (signedWords_encloses _).2⟩

@[simp] theorem footprintWords_zero : footprintWords (fun _ => 0) = ⟨0, 0⟩ := by
  have lower : lowerMean (fun _ => 0) = 0 := by simp [lowerMean, reciprocalBounds]
  have upper : upperMean (fun _ => 0) = 0 := by simp [upperMean, reciprocalBounds]
  rw [footprintWords, lower, upper]
  rfl

end
end NavierHeightFootprintSource
