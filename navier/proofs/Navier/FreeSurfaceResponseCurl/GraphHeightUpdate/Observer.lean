import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.FootprintNative
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal

/-! Exact signed phase readouts at the arbitrary-precision native boundary. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open NavierHeightFootprintSource (footprintWords realRadical_ofRat)
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_apply)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

/-- Canonical rational limb and coefficient of the inverse square root of two. -/
abbrev ObserverPhases := Fin 2 → ℚ × ℚ

def observerPhase (limbs : ObserverPhases) : PhaseVector :=
  WithLp.toLp 2 (fun j => Modal.phaseValue (limbs j).1 (limbs j).2)

def phaseOrigin (limbs : ObserverPhases) : Radical :=
  ⟨(limbs 0).2, (limbs 0).1⟩

theorem phaseOrigin_denotes (k : Wavevector) (limbs : ObserverPhases) :
    realRadical (phaseOrigin limbs) = height k (observerPhase limbs) 0 := by
  rw [height_origin]
  simp only [phaseOrigin, realRadical_apply,
    observerPhase, PiLp.toLp_apply, Modal.phaseValue, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', one_mul]
  ring

def phaseMeanSquare (limbs : ObserverPhases) : Radical :=
  ∑ j, ⟨(limbs j).1 ^ 2 + (limbs j).2 ^ 2 / 2, (limbs j).1 * (limbs j).2⟩

theorem phaseMeanSquare_denotes (limbs : ObserverPhases) :
    realRadical (phaseMeanSquare limbs) = ‖observerPhase limbs‖ ^ 2 := by
  rw [phaseMeanSquare, map_sum, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have rootSquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have invSquare : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, rootSquare]
  have twiceInv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', ← pow_two,
      rootSquare]
  simp only [realRadical_apply, Rat.cast_add,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_mul, Real.norm_eq_abs, sq_abs,
    observerPhase, PiLp.toLp_apply, Modal.phaseValue, add_sq, mul_pow, invSquare]
  rw [show 2 * ((limbs j).1 : ℝ) * ((Real.sqrt 2)⁻¹ * ((limbs j).2 : ℝ)) =
      (2 * (Real.sqrt 2)⁻¹) * (((limbs j).1 : ℝ) * ((limbs j).2 : ℝ)) by ring, twiceInv]
  ring

private theorem phaseOrigin_zero : phaseOrigin (fun _ => (0, 0)) = 0 := rfl

private theorem phaseMeanSquare_zero : phaseMeanSquare (fun _ => (0, 0)) = 0 := by
  unfold phaseMeanSquare
  apply Finset.sum_eq_zero
  intro j _
  apply QuadraticAlgebra.ext <;> norm_num

/-- The operands read by one native retained or generated band. -/
structure BandOperands (ι : Type*) where
  wave : ι → FootprintWave
  installed : ι → ObserverPhases
  following : ι → ObserverPhases
  installUnitEnergy : ι → ℚ
  followingUnitEnergy : ι → ℚ

structure ElevationWords where
  origin : SignedWords
  footprint : SignedWords
  heightMeanSquare : SignedWords
  mechanicalEnergy : SignedWords

def ElevationWords.Encloses (words : ElevationWords) (p : Parameters)
    (heightField : Horizontal → ℝ) (energy : ℝ) : Prop :=
  words.origin.Encloses (heightField 0) ∧
  words.footprint.Encloses ((quarterFootprintMetres p).mean heightField) ∧
  words.heightMeanSquare.Encloses (normalizedMean p (fun x => heightField x ^ 2)) ∧
  words.mechanicalEnergy.Encloses energy

namespace BandOperands

variable {ι : Type*} [Fintype ι]

def sourceRows (native : BandOperands ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => native.installed i ≠ fun _ => (0, 0)

def elevationWords (native : BandOperands ι) (sample : ι → ObserverPhases) (unitEnergy : ι → ℚ) :
    ElevationWords where
  origin := signedWords (∑ i ∈ native.sourceRows, phaseOrigin (sample i))
  footprint := footprintWords (footprintNumerators native.sourceRows native.wave (fun i => phaseOrigin (sample i)))
  heightMeanSquare := signedWords (∑ i ∈ native.sourceRows, phaseMeanSquare (sample i))
  mechanicalEnergy := signedWords (∑ i ∈ native.sourceRows,
    phaseMeanSquare (native.installed i) * algebraMap ℚ Radical (unitEnergy i))

def installWords (native : BandOperands ι) : ElevationWords :=
  native.elevationWords native.installed native.installUnitEnergy

def followingWords (native : BandOperands ι) : ElevationWords :=
  native.elevationWords native.following native.followingUnitEnergy

/-- Phase comparisons determine the rows skipped by the native code.
Zero installed phases stay zero at the same frequency through the homogeneous response. -/
theorem elevationWords_encloses (native : BandOperands ι) (p : Parameters) (band : Band ι)
    (sample : ι → ObserverPhases) (unitEnergy : ι → ℚ)
    (waves : ∀ i, footprintWavevector (native.wave i) = (band.frequency i).wavevector)
    (sampleZero : ∀ i, native.installed i = (fun _ => (0, 0)) → sample i = (fun _ => (0, 0))) :
    (native.elevationWords sample unitEnergy).Encloses p
      (fun x => bandHeight band (fun i => observerPhase (sample i)) (p.fundamental • x))
      (∑ i, ‖observerPhase (native.installed i)‖ ^ 2 * (unitEnergy i : ℝ)) := by
  classical
  have complete (f : ι → Radical)
      (zeroAtAbsent : ∀ i, native.installed i = (fun _ => (0, 0)) → f i = 0) :
      (∑ i ∈ native.sourceRows, f i) = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ absent => zeroAtAbsent i ?_
    by_contra nonzero
    apply absent
    simp only [sourceRows, Finset.mem_univ, Finset.mem_filter, true_and]
    exact nonzero
  have origin : realRadical (∑ i ∈ native.sourceRows, phaseOrigin (sample i)) =
      bandHeight band (fun i => observerPhase (sample i)) (p.fundamental • 0) := by
    rw [complete (fun i => phaseOrigin (sample i))
      (fun i zero => by rw [sampleZero i zero, phaseOrigin_zero])]
    simp only [map_sum, bandHeight, smul_zero]
    exact Finset.sum_congr rfl fun i _ => phaseOrigin_denotes (band.frequency i).wavevector (sample i)
  have footprint : footprintNumerators native.sourceRows native.wave (fun i => phaseOrigin (sample i)) =
      footprintNumerators Finset.univ native.wave (fun i => phaseOrigin (sample i)) := by
    funext power
    unfold footprintNumerators
    refine complete _ fun i zero => ?_
    simp [sampleZero i zero, phaseOrigin_zero, footprintNumerator]
  have heightSquare : realRadical (∑ i ∈ native.sourceRows, phaseMeanSquare (sample i)) =
      normalizedMean p (fun x => bandHeight band (fun i => observerPhase (sample i)) (p.fundamental • x) ^ 2) := by
    rw [complete (fun i => phaseMeanSquare (sample i))
      (fun i zero => by rw [sampleZero i zero, phaseMeanSquare_zero])]
    simp only [map_sum, phaseMeanSquare_denotes, normalizedMean, smul_smul,
      mul_inv_cancel₀ p.fundamental_pos.ne', one_smul, bandHeight_mean_square]
  have energy : realRadical (∑ i ∈ native.sourceRows, phaseMeanSquare (native.installed i) *
      algebraMap ℚ Radical (unitEnergy i)) =
      ∑ i, ‖observerPhase (native.installed i)‖ ^ 2 * (unitEnergy i : ℝ) := by
    rw [complete (fun i => phaseMeanSquare (native.installed i) * algebraMap ℚ Radical (unitEnergy i))
      (fun i zero => by rw [zero, phaseMeanSquare_zero, zero_mul])]
    simp only [map_sum, map_mul, phaseMeanSquare_denotes, realRadical_ofRat]
  simp only [ElevationWords.Encloses, elevationWords]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← origin]
    exact signedWords_encloses _
  · rw [footprint]
    exact footprintWords_enclose_band p band _ native.wave _ waves
      (fun i => phaseOrigin_denotes _ (sample i))
  · rw [← heightSquare]
    exact signedWords_encloses _
  · rw [← energy]
    exact signedWords_encloses _

end BandOperands
end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
