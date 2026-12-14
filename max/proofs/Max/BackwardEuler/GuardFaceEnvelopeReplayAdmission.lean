import Max.BackwardEuler.GuardFaceEnvelopeReplayCapture

/-! # Soundness of the captured public guard-face envelope verifier

The Rust profile fixes the model, cap and terminal anchor. Its submitted
certificate supplies all six active rows. Successful return checks those
particular rows and retains the submitted certificate.
-/

namespace Max.GuardFaceEnvelopeReplayCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEnvelopeReplaySource MaxGuardFaceEnvelopeReplaySource.guard_face_envelope_replay
open Max.RemeshingQuadraticEnvelope
  (ActiveGeneratorRow Mixture checkActiveGeneratorRow checkPsd checkMixture payoffForm eval run
    read_sq_le_of_checkActiveGeneratorRows)
open Max.RemeshingQuadraticEnvelope.GuardFaceControls (Coord Aug generator triple tripleCap model
  triple_caps_checked)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped NNReal

set_option autoImplicit false

private abbrev Verdict (α : Type) := Result (core.result.Result α guard_face_envelope_replay.Error)

private theorem pass_then {α : Type} {first : Verdict Unit} {next : Verdict α} {out : α}
    (h : (do
      let verdict ← first
      match verdict with
      | .Ok _ => next
      | .Err error => ok (.Err error)) = ok (.Ok out)) :
    first = ok (.Ok ()) ∧ next = ok (.Ok out) := by
  obtain ⟨verdict, tested, continued⟩ := bind_ok_iff.mp h
  cases verdict with
  | Err _ => cases continued
  | Ok _ => exact ⟨tested, continued⟩

private theorem accepted_modes {c : Certificate} {out : Admitted}
    (h : verify c = ok (.Ok out)) :
    check_mode .First c.first = ok (.Ok ()) ∧
    check_mode .Second c.second = ok (.Ok ()) ∧ out.certificate = c := by
  unfold verify at h
  obtain ⟨hfirst, h⟩ := pass_then (first := check_mode .First c.first) h
  obtain ⟨hsecond, h⟩ := pass_then (first := check_mode .Second c.second) h
  cases h
  exact ⟨hfirst, hsecond, rfl⟩

private theorem accepted_pieces {m : Mode} {rows : ModeRows}
    (h : check_mode m rows = ok (.Ok ())) :
    check_row m .Anchor rows.anchor = ok (.Ok ()) ∧
    check_row m .Plane rows.plane = ok (.Ok ()) ∧
    check_row m .Extra rows.extra = ok (.Ok ()) := by
  unfold check_mode at h
  obtain ⟨anchor, ha, h⟩ := bind_ok_iff.mp h
  cases anchor with
  | Err _ => cases h
  | Ok _ =>
    obtain ⟨plane, hp, h⟩ := bind_ok_iff.mp h
    cases plane with
    | Err _ => cases h
    | Ok _ => exact ⟨ha, hp, h⟩

/-- The checked rows, decoded in the order of the fixed rational model. -/
def decodeCertificate (c : Certificate) (m : Fin 2) (i : Fin 3) :
    ActiveGeneratorRow (Fin 3) Coord :=
  let rows := ![c.first, c.second] m
  decodeRow (![rows.anchor, rows.plane, rows.extra] i)

private theorem checked_rows {c : Certificate} {out : Admitted}
    (h : verify c = ok (.Ok out)) (m : Fin 2) (i : Fin 3) :
    checkActiveGeneratorRow (model.generator m) triple i (decodeCertificate c m i) = true := by
  obtain ⟨hfirst, hsecond, _⟩ := accepted_modes h
  obtain ⟨ha, hp, he⟩ := accepted_pieces hfirst
  obtain ⟨hb, hq, hf⟩ := accepted_pieces hsecond
  fin_cases m <;> fin_cases i
  · change checkActiveGeneratorRow (generator 0) triple 0 (decodeRow c.first.anchor) = true
    exact row_checked (m := .First) (i := .Anchor) (row := c.first.anchor) ha
  · change checkActiveGeneratorRow (generator 0) triple 1 (decodeRow c.first.plane) = true
    exact row_checked (m := .First) (i := .Plane) (row := c.first.plane) hp
  · change checkActiveGeneratorRow (generator 0) triple 2 (decodeRow c.first.extra) = true
    exact row_checked (m := .First) (i := .Extra) (row := c.first.extra) he
  · change checkActiveGeneratorRow (generator 1) triple 0 (decodeRow c.second.anchor) = true
    exact row_checked (m := .Second) (i := .Anchor) (row := c.second.anchor) hb
  · change checkActiveGeneratorRow (generator 1) triple 1 (decodeRow c.second.plane) = true
    exact row_checked (m := .Second) (i := .Plane) (row := c.second.plane) hq
  · change checkActiveGeneratorRow (generator 1) triple 2 (decodeRow c.second.extra) = true
    exact row_checked (m := .Second) (i := .Extra) (row := c.second.extra) hf

private def terminal : Mixture (Fin 3) Aug := ⟨![1, 0, 0], ⟨0, 0⟩⟩

private theorem fixed_terminal :
    checkMixture triple (payoffForm model.gram model.load 0) terminal = true := by
  decide +kernel

/-- The exact rational admission predicate on the decoded certificate and fixed profile. -/
def check (c : Certificate) : Bool :=
  decide (∀ m i, checkActiveGeneratorRow (model.generator m) triple i
    (decodeCertificate c m i) = true) &&
  decide (∀ i, checkPsd (payoffForm model.gram model.load model.budget - triple i)
    (tripleCap i) = true) &&
  checkMixture triple (payoffForm model.gram model.load 0) terminal

/-- Rust success entails acceptance by the exact Lean checker. -/
theorem check_of_verify {c : Certificate} {out : Admitted} (h : verify c = ok (.Ok out)) :
    check c = true := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨⟨checked_rows h, triple_caps_checked⟩, fixed_terminal⟩

/-- The accessor returns the same submitted certificate used in the theorem. -/
theorem certificate_of_verify {c : Certificate} {out : Admitted}
    (h : verify c = ok (.Ok out)) : Admitted.impl.certificate out = ok c := by
  exact congrArg ok (accepted_modes h).2.2

/-- Every finite chronological word of exact flows has squared read gain at most one. -/
theorem read_sq_le_of_verify {c : Certificate} {out : Admitted} (h : verify c = ok (.Ok out))
    (w : List (Fin 2 × ℝ≥0)) (x : Coord → ℝ) :
    (model.read (run model.apply w x) - model.read x) ^ 2 ≤
      eval model.gram x - eval model.gram (run model.apply w x) := by
  simpa [model] using read_sq_le_of_checkActiveGeneratorRows (m := model) (checked_rows h)
    triple_caps_checked fixed_terminal w x

/-- The full verifier cannot admit any first-mode extra-piece rate proposal. -/
theorem first_extra_rate_certificate_not_admitted {c : Certificate} {r : RateRow}
    (hr : c.first.extra = .Rate r) (out : Admitted) : verify c ≠ ok (.Ok out) := by
  intro accepted
  have extra := (accepted_pieces (accepted_modes accepted).1).2.2
  rw [hr] at extra
  exact first_extra_rate_not_admitted r extra

end Max.GuardFaceEnvelopeReplayCapture

/-- info: 'Max.GuardFaceEnvelopeReplayCapture.check_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.GuardFaceEnvelopeReplayCapture.check_of_verify

/-- info: 'Max.GuardFaceEnvelopeReplayCapture.read_sq_le_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.GuardFaceEnvelopeReplayCapture.read_sq_le_of_verify
