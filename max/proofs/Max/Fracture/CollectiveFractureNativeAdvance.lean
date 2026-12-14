import Max.Fracture.CollectiveFractureNativeOperations

/-! Retained branches and rupture resets reached by successful native transfer. -/

namespace Max.CollectiveFracture.NativeAdvance

open Aeneas.Std Result
open MaxCollectiveFractureSource MaxCollectiveFractureSource.collective_fracture
open NativeTrace NativeOperations ReplayLogic

set_option autoImplicit false

/-- Anchored vertices send one retained polynomial regardless of their joined branch count. -/
def retainedCount (env : collective_fracture.Envelope) : Option Rational → Nat
  | none => branchCount env
  | some _ => 1

def RetainedRows (trace : Trace) (stage : Stage) (env : collective_fracture.Envelope)
    (anchor : Option Rational) (stiffness minimum : Rational) : Prop :=
  match anchor with
  | none => ∀ j < branchCount env,
      PolyValid (candidateAt trace stage j) ∧
        arithmetic.retain_matches (branchAt trace env j) stiffness
          (candidateAt trace stage j) = ok (some true)
  | some value =>
    PolyValid (candidateAt trace stage 0) ∧
      arithmetic.anchor_matches value stiffness minimum (candidateAt trace stage 0) =
        ok (some true)

/-- A successful advance reconstructs every outgoing candidate and covers their minimum. -/
structure AdvanceChecks (trace : Trace) (stage : Stage) (env : collective_fracture.Envelope)
    (anchor : Option Rational) (spring : ParentSpring) (minimum : Rational) : Prop where
  shape : StageShape trace stage
  count : stage.candidates.len.val = retainedCount env anchor + 1
  retained : RetainedRows trace stage env anchor spring.stiffness minimum
  reset_valid : PolyValid (candidateAt trace stage (retainedCount env anchor))
  reset : arithmetic.cap_matches (candidateAt trace stage (retainedCount env anchor))
    spring.charge minimum = ok (some true)
  cover : check_cover trace stage = ok (.Ok ())

private theorem pass_unit {A : Type} {tested : Result (core.result.Result Unit Fault)}
    {next : Result (core.result.Result A Fault)} {out : A}
    (run : (do
      let result ← tested
      match result with
      | .Ok _ => next
      | .Err fault => ok (.Err fault)) = ok (.Ok out)) :
    tested = ok (.Ok ()) ∧ next = ok (.Ok out) := by
  obtain ⟨result, testing, run⟩ := bind_accept run
  cases result with
  | Err _ => cases run
  | Ok payload => cases payload; exact ⟨testing, run⟩

private theorem candidate_accept {A : Type} {trace : Trace} {stage : Stage} {index : Usize}
    {test : Polynomial → Result (Option Bool)} {next : Result (core.result.Result A Fault)}
    {out : A}
    (run : (do
      let candidate ← candidate trace stage index
      let valid ← candidate.valid
      if valid then
        let answer ← test candidate
        let check ← require answer .Algebra
        match check with
        | .Ok _ => next
        | .Err fault => ok (.Err fault)
      else ok (core.result.Result.Err Fault.Algebra : core.result.Result A Fault)) =
        ok (.Ok out)) :
    PolyValid (candidateAt trace stage index.val) ∧
      test (candidateAt trace stage index.val) = ok (some true) ∧ next = ok (.Ok out) := by
  obtain ⟨polynomial, lookup, run⟩ := bind_accept run
  obtain ⟨valid, validity, run⟩ := bind_accept run
  cases valid
  · cases run
  obtain ⟨answer, tested, run⟩ := bind_accept run
  obtain ⟨accepted, nextRun⟩ := pass_unit run
  rw [require_sound accepted] at tested
  rw [candidate_sound lookup]
  exact ⟨poly_valid_sound validity, tested, nextRun⟩

/-- Extract the exact transfer facts from acceptance of the production checker. -/
theorem check_advance_sound {trace : Trace} {stage : Stage}
    {env : collective_fracture.Envelope} {vertex : Vertex} {spring : ParentSpring}
    {minimum : Rational} {fuel remaining : Usize}
    (run : check_advance trace stage env vertex spring minimum fuel = ok (.Ok remaining)) :
    AdvanceChecks trace stage env vertex.anchor spring minimum := by
  unfold check_advance at run
  obtain ⟨admitted, admissionRun, run⟩ := bind_accept run
  cases admitted with
  | Err _ => cases run
  | Ok reserve =>
    have shape := admit_stage_sound admissionRun
    cases hAnchor : vertex.anchor with
    | none =>
      simp only [hAnchor, count_run, bind_tc_ok] at run
      obtain ⟨width, inc, run⟩ := bind_accept run
      split at run
      next => cases run
      next sizeOK =>
        have count : stage.candidates.len.val = retainedCount env none + 1 := by
          have equal : stage.candidates.len.val = width.val := by simpa using sizeOK
          rw [equal, add_value inc]
          rfl
        obtain ⟨retained, run⟩ := pass_unit run
        obtain ⟨resetValid, reset, run⟩ := candidate_accept run
        obtain ⟨cover, _⟩ := pass_unit run
        exact ⟨shape, count, retained_rows_sound retained, resetValid, reset, cover⟩
    | some anchor =>
      simp only [hAnchor, bind_tc_ok] at run
      obtain ⟨width, inc, run⟩ := bind_accept run
      split at run
      next => cases run
      next sizeOK =>
        have count : stage.candidates.len.val = retainedCount env (some anchor) + 1 := by
          have equal : stage.candidates.len.val = width.val := by simpa using sizeOK
          rw [equal, add_value inc]
          rfl
        obtain ⟨retainedValid, retained, run⟩ := candidate_accept run
        obtain ⟨resetValid, reset, run⟩ := candidate_accept run
        obtain ⟨cover, _⟩ := pass_unit run
        exact ⟨shape, count, ⟨retainedValid, retained⟩, resetValid, reset, cover⟩

end Max.CollectiveFracture.NativeAdvance
