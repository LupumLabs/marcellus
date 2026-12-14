import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Impulse
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Rounding

/-! Outward Q96 words widen the checked cubic wake by the computed true-area
radius. The sign refers to the physical graph on a wet source interval. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation Projection
open GraphKinetic (SignedWords)
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Wake (CheckedCell CheckedWake seed finalState)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev SourceWet (c : Trajectory) : Prop :=
  2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2

structure OriginReport where
  sourceClearance : Bool
  areaErrorWord : ℕ
  extensionWords : SignedWords
  physicalSign : Option Ordering

/-- The source sample precedes the propagation and has zero displacement. At
later samples the integer error word is added outward to the cubic endpoints. -/
def originReport (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order)
    (a b : Rate) (cells : List CheckedCell) (elapsed : ℕ) : OriginReport :=
  let sampled := cells.take elapsed
  let atSource := sampled.isEmpty
  let error := if atSource then 0 else upperErrorWord (elevationAllowanceSquared c inverse)
  let cubic := (Wake.endpointReport c.parametersQ c.order (finalState (seed a b) sampled)).originWords
  let words := if atSource then ⟨0, 0⟩ else widenWords cubic error
  let clearance := decide (SourceWet c)
  ⟨clearance, error, words, if clearance then enclosedSign words else none⟩

structure OriginReport.Valid (report : OriginReport) (c : Trajectory) (x : ℝ) : Prop where
  extension : report.extensionWords.Encloses x
  clearance : report.sourceClearance = true ↔ SourceWet c
  sign : ∀ s, report.physicalSign = some s → SourceWet c ∧ s = compare x 0

theorem originReport_at_source (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order)
    (a b : Rate) (cells : List CheckedCell) (elapsed : ℕ) (source : cells.take elapsed = []) :
    let report := originReport c inverse a b cells elapsed
    report.areaErrorWord = 0 ∧ report.extensionWords.lower = 0 ∧ report.extensionWords.upper = 0 := by
  simp [originReport, source]

theorem originReport_no_clearance (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order)
    (a b : Rate) (cells : List CheckedCell) (elapsed : ℕ) (unresolved : ¬ SourceWet c) :
    (originReport c inverse a b cells elapsed).physicalSign = none := by
  simp [originReport, unresolved]

private theorem originReport_sign_sound (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order)
    (a b : Rate) (cells : List CheckedCell) (elapsed : ℕ) {x : ℝ} {s : Ordering}
    (bounds : (originReport c inverse a b cells elapsed).extensionWords.Encloses x)
    (sign : (originReport c inverse a b cells elapsed).physicalSign = some s) :
    SourceWet c ∧ s = compare x 0 := by
  by_cases wet : SourceWet c
  · have settled : enclosedSign (originReport c inverse a b cells elapsed).extensionWords = some s := by
      simpa only [originReport, wet, decide_true, if_true] using sign
    exact ⟨wet, enclosedSign_sound bounds settled⟩
  · rw [originReport_no_clearance c inverse a b cells elapsed wet] at sign
    cases sign

/-- A definitive physical sign agrees with the checked cubic report as well. -/
theorem originReport_preserves_cubic_sign (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order)
    (a b : Rate) (cells : List CheckedCell) (elapsed : ℕ) {s : Ordering}
    (sign : (originReport c inverse a b cells elapsed).physicalSign = some s) :
    s = (Wake.endpointReport c.parametersQ c.order (finalState (seed a b) (cells.take elapsed))).originSign := by
  let state := finalState (seed a b) (cells.take elapsed)
  have cubic := Wake.endpointReport_denotes c.parametersQ c.order state
  rw [cubic.2.1]
  apply (originReport_sign_sound c inverse a b cells elapsed ?_ sign).2
  cases hs : (cells.take elapsed).isEmpty with
  | false =>
    have zero : |Wake.surface c.parametersQ.parameters state 0 -
        Wake.surface c.parametersQ.parameters state 0| ≤
          (upperErrorWord (elevationAllowanceSquared c inverse) : ℝ) / 2 ^ 96 := by
      simp only [sub_self, abs_zero]
      positivity
    simpa only [originReport, hs, Bool.false_eq_true, if_false] using
      widenWords_encloses _ _ cubic.1 zero
  | true =>
    have source : cells.take elapsed = [] := List.isEmpty_iff.mp hs
    simp [state, source, originReport, SignedWords.Encloses, finalState, Wake.surface,
      physicalHeight, bandHeight, height_apply, Wake.seed_elevation_zero]

theorem OriginReport.Valid.wet {report : OriginReport} {c : Trajectory} {value : ℝ}
    (valid : report.Valid c value) (checked : report.sourceClearance = true)
    {t : ℝ} (ht : t ∈ Set.Icc (startSeconds c) (startSeconds c + wordValue c.receipt.duration.bits.val))
    (x : Horizontal) :
    -c.parameters.physical.1.depth < GraphKinetic.storedGraph c.receipt c.admitted (t - startSeconds c) x :=
  wet_on_physicalCell c (valid.clearance.mp checked) ht x

/-- The widened original cubic words enclose every real solution of the
true source impulse propagated through the checked successors. A definitive
physical sign also requires the source wetness check. -/
theorem successful_source_true_area_wake {c : Trajectory} (inverse : CheckedInverse c.parametersQ c.order)
    (native : NativeSamples c) (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (u : RealRate) (trueSolved : TrueSolve c u) {cells : List CheckedCell} {path : RealPath cells}
    (cubic : CheckedWake c.receipt (seed a b) cells) (trueFits : RealWake (impulseState u) path) (elapsed : ℕ) :
    (originReport c inverse a b cells elapsed).Valid c (trueWakeSurface c u path elapsed 0) := by
  have bounds : (originReport c inverse a b cells elapsed).extensionWords.Encloses
      (trueWakeSurface c u path elapsed 0) := by
    cases hs : (cells.take elapsed).isEmpty with
    | false =>
      have cubicBounds := (Wake.endpointReport_denotes c.parametersQ c.order
        (finalState (seed a b) (cells.take elapsed))).1
      change (Wake.endpointReport c.parametersQ c.order
        (finalState (seed a b) (cells.take elapsed))).originWords.Encloses
        (Wake.surface c.parameters (finalState (seed a b) (cells.take elapsed)) 0) at cubicBounds
      have error := (source_wake_error_le inverse native a b checked solved u trueSolved cubic trueFits elapsed 0).trans
        (upperErrorWord_error_le _ (elevationAllowanceSquared_nonneg c inverse))
      simpa only [originReport, hs, Bool.false_eq_true, if_false] using widenWords_encloses _ _ cubicBounds error
    | true =>
      have source : cells.take elapsed = [] := List.isEmpty_iff.mp hs
      rw [trueWakeSurface_at_source c u path elapsed source]
      simp [originReport, source, SignedWords.Encloses]
  exact ⟨bounds, by simp [originReport], fun _ => originReport_sign_sound c inverse a b cells elapsed bounds⟩

theorem trueSource_weak_jump_original (c : Trajectory) (u : RealRate) (solved : TrueSolve c u)
    (k : BasisIndex) (active : c.active k) :
    massPair c.parameters (indexedBasis c.parameters k) (trueSourceVelocity c u) -
      massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) =
    sourceImpulse c k + physicalRowError c k := by
  rw [trueSource_weak_jump c u solved k active, ← rowError_physicalSeconds, rowError]
  ring

/-- The true source jump is on the original committed endpoint and time. The
source height is unchanged and every sampled successor has the signed
outward enclosure for the true-area correction. -/
theorem successful_commit_true_area_wake {prepared : Prepared} (below : prepared.state.steps.val < U64.max)
    (admitted : AdmittedParameters prepared.receipt) (positive : PositiveWord prepared.receipt.duration.bits.val)
    (inverse : CheckedInverse (Trajectory.mk prepared.receipt admitted positive).parametersQ
      (Trajectory.mk prepared.receipt admitted positive).order)
    (native : NativeSamples ⟨prepared.receipt, admitted, positive⟩) (a b : Rate)
    (checked : native.Matches) (solved : native.Solved a b) (u : RealRate)
    (trueSolved : TrueSolve ⟨prepared.receipt, admitted, positive⟩ u)
    {cells : List CheckedCell} {path : RealPath cells}
    (cubic : CheckedWake prepared.receipt (seed a b) cells) (trueFits : RealWake (impulseState u) path) :
    let c : Trajectory := ⟨prepared.receipt, admitted, positive⟩
    let committed := Commit.committed prepared below
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
    sourceBase c.receipt = wordState committed.state.values ∧
    (Commit.endpointTime c.receipt).bits = committed.state.time.bits ∧
    Wake.coefficientSurface c.parameters (trueSourceState c u) = c.graph 1 ∧
    (∀ k, c.active k →
      massPair c.parameters (indexedBasis c.parameters k) (trueSourceVelocity c u) -
        massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) =
        sourceImpulse c k + physicalRowError c k) ∧
    (∀ elapsed : ℕ, (originReport c inverse a b cells elapsed).Valid c (trueWakeSurface c u path elapsed 0)) := by
  obtain ⟨call, original, time⟩ := sourceBase_of_commit prepared below
  exact ⟨call, original, time, trueSource_height _ u, trueSource_weak_jump_original _ u trueSolved,
    fun elapsed => successful_source_true_area_wake inverse native a b checked solved u trueSolved cubic trueFits elapsed⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
