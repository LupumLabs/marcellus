import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Metric
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Source
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Report

/-! The signed elevation and energy words measure the exact full-state
difference from the original impulse. The numerical stage solves and Fourier
products enter through their checked residuals and matching operands. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

open Continuation Projection
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_apply realRadical_injective)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetailSource
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def nativeOrigin (x : SplitState) : Radical :=
  ⟨∑ m, x.inverseRootTwo.height m 0, ∑ m, x.rational.height m 0⟩

theorem nativeOrigin_denotes (p : Parameters) (x : SplitState) :
    realRadical (nativeOrigin x) = surface p x 0 := by
  simp only [nativeOrigin, realRadical_apply, Rat.cast_sum, surface, physicalHeight,
    bandHeight, height_apply, smul_zero, angle, Pi.zero_apply, mul_zero, add_zero,
    Real.sin_zero, Real.cos_zero, mul_one, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [SplitState.coefficients, carryCoefficients, StageState.coefficients,
    StageState.coordinate_height, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne', one_mul]
  ring

def radicalSign (value : Radical) : Ordering :=
  (⟨value.re, 2 * value.im⟩ : Quadratic).sign

theorem radicalSign_denotes (value : Radical) : radicalSign value = compare (realRadical value) 0 := by
  rw [radicalSign, Quadratic.sign_eq_compare, Quadratic.denote_eq_add_div, realRadical_apply]
  simp only [Rat.cast_mul, Rat.cast_ofNat]
  have scale : 2 * (value.im : ℝ) / Real.sqrt 2 = (value.im : ℝ) * Real.sqrt 2 := by
    apply (div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne').2
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [scale]

structure EndpointReport where
  originWords : SignedWords
  originSign : Ordering
  energyWords : SignedWords

def endpointReport (p : RationalParameters) (order : Order) (x : SplitState) : EndpointReport :=
  ⟨signedWords (nativeOrigin x), radicalSign (nativeOrigin x), signedWords (nativeEnergy p order x)⟩

theorem endpointReport_denotes (p : RationalParameters) (order : Order) (x : SplitState) :
    let report := endpointReport p order x
    report.originWords.Encloses (surface p.parameters x 0) ∧
    report.originSign = compare (surface p.parameters x 0) 0 ∧
    report.energyWords.Encloses ((responseSlab p order).energy x) := by
  exact ⟨nativeOrigin_denotes p.parameters x ▸ signedWords_encloses _,
    (radicalSign_denotes _).trans (congrArg (fun value : ℝ => compare value 0) (nativeOrigin_denotes p.parameters x)),
    nativeEnergy_denotes p order x ▸ signedWords_encloses _⟩

theorem endpointReport_signed_difference (p : RationalParameters) (order : Order) (base x : SplitState) :
    let report := endpointReport p order x
    let elevation := surface p.parameters (base.add x) 0 - surface p.parameters base 0
    report.originWords.Encloses elevation ∧ report.originSign = compare elevation 0 := by
  simp only [surface_add, add_sub_cancel_left]
  exact ⟨(endpointReport_denotes p order x).1, (endpointReport_denotes p order x).2.1⟩

theorem source_seed_energy {c : Trajectory} (native : NativeSamples c) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b) :
    (responseSlab c.parametersQ c.order).energy (seed a b) = (physicalLedger c a b).impulseSelfEnergy := by
  rw [energy_physical]
  have potential : surfaceEnergy c.parameters (seed a b) = 0 := by
    simp [surfaceEnergy, seed_elevation_zero]
  change slabKineticEnergy c.parameters (activeVelocity c.parameters c.order (physicalRate (seed a b))) +
    surfaceEnergy c.parameters (seed a b) = _
  rw [potential, add_zero, slabKineticEnergy]
  exact congrArg (fun x : ℝ => x / 2)
    (successful_source_weak_impulse native a b checked solved (physicalRate (seed a b)))

theorem source_native_seed_energy {c : Trajectory} (native : NativeSamples c) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b) :
    nativeEnergy c.parametersQ c.order (seed a b) = (nativeLedger native a b).impulseSelfEnergy := by
  apply realRadical_injective
  rw [nativeEnergy_denotes, source_seed_energy native a b checked solved, native.selfEnergy_denotes a b checked]

/-- Every sampled prefix has a full-state energy budget and signed graph
readout on the source chart. The first sample is the impulse self-energy. -/
theorem successful_source_wake {c : Trajectory} (native : NativeSamples c) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b) {cells : List CheckedCell}
    (wake : CheckedWake c.receipt (seed a b) cells) (elapsed : ℕ) :
    let s := responseSlab c.parametersQ c.order
    let sampled := cells.take elapsed
    let x := finalState (seed a b) sampled
    let report := endpointReport c.parametersQ c.order x
    s.energy x + totalTemporalLoss (seed a b) sampled + totalDissipation sampled =
      (physicalLedger c a b).impulseSelfEnergy ∧
    0 ≤ s.energy x ∧ s.energy x ≤ (physicalLedger c a b).impulseSelfEnergy ∧
    report.originWords.Encloses (surface c.parameters x 0) ∧
    report.originSign = compare (surface c.parameters x 0) 0 ∧ report.energyWords.Encloses (s.energy x) := by
  have account := (wake.take elapsed).energy_account c.admitted
  have contracts := (wake.take elapsed).energy_nonincrease c.admitted
  change (responseSlab c.parametersQ c.order).energy _ + _ + _ =
    (responseSlab c.parametersQ c.order).energy (seed a b) at account
  change (responseSlab c.parametersQ c.order).energy _ ≤
    (responseSlab c.parametersQ c.order).energy (seed a b) at contracts
  rw [source_seed_energy native a b checked solved] at account contracts
  exact ⟨account, energy_nonneg _ _, contracts, endpointReport_denotes _ _ _⟩

theorem successful_commit_wake {prepared : Prepared} (below : prepared.state.steps.val < U64.max)
    (admitted : AdmittedParameters prepared.receipt) (positive : PositiveWord prepared.receipt.duration.bits.val)
    (native : NativeSamples ⟨prepared.receipt, admitted, positive⟩) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b) {cells : List CheckedCell}
    (wake : CheckedWake prepared.receipt (seed a b) cells) :
    let c : Trajectory := ⟨prepared.receipt, admitted, positive⟩
    let committed := Commit.committed prepared below
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
    sourceBase c.receipt = wordState committed.state.values ∧
    (sourceSplitEndpoint c a b).timeWord = committed.state.time.bits ∧
    sourceSplitHeight c a b = c.graph 1 ∧
    (∀ k, c.active k →
      massPair c.parameters (indexedBasis c.parameters k) (sourceSplitVelocity c a b) -
        massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) = sourceImpulse c k) ∧
    (∀ elapsed : ℕ,
      let s := responseSlab c.parametersQ c.order
      let x := finalState (seed a b) (cells.take elapsed)
      let report := endpointReport c.parametersQ c.order x
      0 ≤ s.energy x ∧ s.energy x ≤ (physicalLedger c a b).impulseSelfEnergy ∧
      report.originWords.Encloses (surface c.parameters x 0) ∧
      report.originSign = compare (surface c.parameters x 0) 0 ∧ report.energyWords.Encloses (s.energy x)) := by
  obtain ⟨call, original, time⟩ := sourceBase_of_commit prepared below
  exact ⟨call, original, time, sourceSplitHeight_eq _ a b,
    successful_source_weak_endpoint_jump native a b checked solved,
    fun elapsed => (successful_source_wake native a b checked solved wake elapsed).2⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake
