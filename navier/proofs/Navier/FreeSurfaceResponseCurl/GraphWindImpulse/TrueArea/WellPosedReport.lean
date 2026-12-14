import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.WellPosed
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.SameWind

/-! The origin enclosure has real stage witnesses after the true-area kick. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation Projection
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseSource
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Wake (CheckedCell CheckedWake SplitState seed coefficientSurface)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- A joined receipt suffix admits a real path driven by its original wind
from any exact initial state. -/
theorem realForcedWake_exists {previous : Receipt} {cubicOld : SplitState} {cells : List CheckedCell}
    (cubic : CheckedWake previous cubicOld cells) (admitted : AdmittedParameters previous)
    (inverse : CheckedInverse (sourceWindCell previous admitted).parameters (receiptOrder previous))
    (old : RealState) : ∃ path : RealPath cells, RealForcedWake old path := by
  induction cubic generalizing old with
  | nil => exact ⟨.nil, trivial⟩
  | @cons previous cubicOld cell tail contact _ _ ih =>
    let next := Meaning.Domain.parameters (self := cell.receipt) cell.domain
    let localInverse := inverse.forSuccessor cell contact
    obtain ⟨stages, fits, _⟩ := realForced_exists cell.wind rfl localInverse cell.duration_pos old
    obtain ⟨path, rest⟩ := ih next localInverse (realEndState cell.wind stages)
    exact ⟨.cons stages path, fits, rest⟩

/-- One real impulse solve and one homogeneous path witness every reported
sample of the true-area wake. -/
theorem successful_source_true_area_wake_exists {c : Trajectory}
    (inverse : CheckedInverse c.parametersQ c.order) (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    {cells : List CheckedCell} (cubic : CheckedWake c.receipt (seed a b) cells) :
    let u := inverse.solve (trueImpulse c)
    ∃ path : RealPath cells, TrueSolve c u ∧ RealWake (impulseState u) path ∧
      ∀ elapsed, (originReport c inverse a b cells elapsed).Valid c
        (trueWakeSurface c u path elapsed 0) := by
  let u := inverse.solve (trueImpulse c)
  have trueSolved : TrueSolve c u := trueSource_solved c inverse
  obtain ⟨path, fits⟩ := realWake_exists cubic c.admitted inverse (impulseState u)
  exact ⟨path, trueSolved, fits, fun elapsed =>
    successful_source_true_area_wake inverse native a b checked solved u trueSolved cubic fits elapsed⟩

/-- Two actual original-wind paths witness the signed difference at every
sample. Their source states differ by the solved square-root-area impulse. -/
theorem successful_source_true_area_same_wind_exists {c : Trajectory}
    (inverse : CheckedInverse c.parametersQ c.order) (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    {cells : List CheckedCell} (cubic : CheckedWake c.receipt (seed a b) cells) :
    let u := inverse.solve (trueImpulse c)
    ∃ corrected baseline : RealPath cells, TrueSolve c u ∧
      RealForcedWake (trueSourceState c u) corrected ∧
      RealForcedWake (sourceBase c.receipt).coefficients baseline ∧
      ∀ elapsed, (originReport c inverse a b cells elapsed).Valid c
        (coefficientSurface c.parameters (realFinalState (trueSourceState c u) (corrected.take elapsed)) 0 -
          coefficientSurface c.parameters
            (realFinalState (sourceBase c.receipt).coefficients (baseline.take elapsed)) 0) := by
  let u := inverse.solve (trueImpulse c)
  have trueSolved : TrueSolve c u := trueSource_solved c inverse
  obtain ⟨corrected, trueFits⟩ := realForcedWake_exists cubic c.admitted inverse (trueSourceState c u)
  obtain ⟨baseline, baseFits⟩ := realForcedWake_exists cubic c.admitted inverse (sourceBase c.receipt).coefficients
  exact ⟨corrected, baseline, trueSolved, trueFits, baseFits, fun elapsed =>
    source_wake_report_same_wind inverse native a b checked solved u trueSolved cubic trueFits baseFits elapsed⟩

/-- The committed source, physical jump and signed wake report admit a real
witness without any hypothesis that the true stages already solve the rows. -/
theorem successful_commit_true_area_wake_exists {prepared : Prepared}
    (below : prepared.state.steps.val < U64.max) (admitted : AdmittedParameters prepared.receipt)
    (positive : PositiveWord prepared.receipt.duration.bits.val)
    (inverse : CheckedInverse (Trajectory.mk prepared.receipt admitted positive).parametersQ
      (Trajectory.mk prepared.receipt admitted positive).order)
    (native : NativeSamples ⟨prepared.receipt, admitted, positive⟩) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b)
    {cells : List CheckedCell} (cubic : CheckedWake prepared.receipt (seed a b) cells) :
    let c : Trajectory := ⟨prepared.receipt, admitted, positive⟩
    let committed := Commit.committed prepared below
    let u := inverse.solve (trueImpulse c)
    ∃ path : RealPath cells, TrueSolve c u ∧ RealWake (impulseState u) path ∧
      Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
      sourceBase c.receipt = wordState committed.state.values ∧
      (Commit.endpointTime c.receipt).bits = committed.state.time.bits ∧
      coefficientSurface c.parameters (trueSourceState c u) = c.graph 1 ∧
      (∀ k, c.active k →
        massPair c.parameters (indexedBasis c.parameters k) (trueSourceVelocity c u) -
          massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) =
          sourceImpulse c k + physicalRowError c k) ∧
      ∀ elapsed, (originReport c inverse a b cells elapsed).Valid c (trueWakeSurface c u path elapsed 0) := by
  let c : Trajectory := ⟨prepared.receipt, admitted, positive⟩
  let u := inverse.solve (trueImpulse c)
  have trueSolved : TrueSolve c u := trueSource_solved c inverse
  obtain ⟨path, fits⟩ := realWake_exists cubic admitted inverse (impulseState u)
  exact ⟨path, trueSolved, fits,
    successful_commit_true_area_wake below admitted positive inverse native a b
      checked solved u trueSolved cubic fits⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
