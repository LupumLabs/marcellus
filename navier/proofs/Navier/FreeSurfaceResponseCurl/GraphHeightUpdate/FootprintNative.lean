import Navier.GraphHeightFootprintSource.Meaning
import Navier.GraphHeightFootprintSource.Words
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Footprint

/-! The native numerator groups, with one entry for each power of reciprocal π. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Aeneas Aeneas.Std NavierHeightFootprintSource
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_apply)
open GraphKinetic (SignedWords)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

abbrev FootprintWave := Fin 2 → Std.I32

def footprintWavevector (wave : FootprintWave) : Wavevector :=
  fun j => (wave j).val

def footprintPower (wave : FootprintWave) : Fin 3 :=
  ⟨(axisData (wave 0)).1.val + (axisData (wave 1)).1.val, by
    have x := (axisData_properties (wave 0)).2.2.1
    have y := (axisData_properties (wave 1)).2.2.1
    omega⟩

private def axisNumerator (axis : AxisData) : Radical :=
  ⟨(axis.2.1.val : ℚ), (axis.2.2.1.val : ℚ)⟩

/-- Multiplying the emitted integer limbs reproduces the two native
intermediate numerators. -/
theorem axisNumerator_mul (x y : AxisData) :
    axisNumerator x * axisNumerator y =
      ⟨((x.2.1.val * y.2.1.val + 2 * x.2.2.1.val * y.2.2.1.val : ℤ) : ℚ),
        ((x.2.1.val * y.2.2.1.val + x.2.2.1.val * y.2.1.val : ℤ) : ℚ)⟩ := by
  apply QuadraticAlgebra.ext <;> simp [axisNumerator]

private theorem axisNumerator_denotes (axis : AxisData) :
    realRadical (axisNumerator axis) =
      (axis.2.1.val : ℝ) + (axis.2.2.1.val : ℝ) * Real.sqrt 2 := by
  simp [axisNumerator]

def footprintNumerator (wave : FootprintWave) (origin : Radical) : Radical :=
  let x := axisData (wave 0)
  let y := axisData (wave 1)
  let divisor : ℤ := x.2.2.2.val * y.2.2.2.val
  algebraMap ℚ Radical (1 / (divisor : ℚ)) * (origin * (axisNumerator x * axisNumerator y))

theorem footprintNumerator_denotes (wave : FootprintWave) (origin : Radical) :
    realRadical (footprintNumerator wave origin) / Real.pi ^ (footprintPower wave).val =
      realRadical origin * quarterMultiplier (footprintWavevector wave) := by
  simp only [quarterMultiplier, footprintWavevector, ← (axisData_properties (wave 0)).2.2.2,
    ← (axisData_properties (wave 1)).2.2.2]
  simp only [footprintNumerator, map_mul, realRadical_ofRat, axisNumerator_denotes]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
  simp only [Int.cast_mul, footprintPower, pow_add, AxisData.multiplier, div_eq_mul_inv, mul_inv_rev]
  ring

def footprintNumerators {ι : Type*} (rows : Finset ι)
    (wave : ι → FootprintWave) (origin : ι → Radical) (power : Fin 3) : Radical :=
  ∑ i ∈ rows, if footprintPower (wave i) = power then footprintNumerator (wave i) (origin i) else 0

theorem footprintNumerators_denote {ι : Type*} (rows : Finset ι)
    (wave : ι → FootprintWave) (origin : ι → Radical) :
    groupedValue (footprintNumerators rows wave origin) =
      ∑ i ∈ rows, realRadical (origin i) * quarterMultiplier (footprintWavevector (wave i)) := by
  simp only [groupedValue, footprintNumerators, map_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [apply_ite, map_zero, ite_div, zero_div]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using
    footprintNumerator_denotes (wave i) (origin i)

theorem footprintWords_enclose_band {ι : Type*} [Fintype ι] (p : Parameters) (band : Band ι)
    (a : ι → PhaseVector) (wave : ι → FootprintWave) (origin : ι → Radical)
    (waves : ∀ i, footprintWavevector (wave i) = (band.frequency i).wavevector)
    (origins : ∀ i, realRadical (origin i) = height (band.frequency i).wavevector (a i) 0) :
    (footprintWords (footprintNumerators Finset.univ wave origin)).Encloses
      ((quarterFootprintMetres p).mean (fun x => bandHeight band a (p.fundamental • x))) := by
  have result := footprintWords_encloses (footprintNumerators Finset.univ wave origin)
  rw [footprintNumerators_denote] at result
  simp only [origins, waves] at result
  simpa only [quarterFootprintMetres_bandHeight] using result

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
