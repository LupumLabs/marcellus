import Max.BackwardEuler.GuardFaceEnvelopeReplayCaptureEntries

/-! # Soundness of each captured guard-face active-set row

The captured scan compares all sixteen entries of the appropriate factor
identity. A guard-face row checks its dominating difference first, then its
multiplier-corrected residual.
-/

namespace Max.GuardFaceEnvelopeReplayCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEnvelopeReplaySource MaxGuardFaceEnvelopeReplaySource.guard_face_envelope_replay
open Max.RemeshingQuadraticEnvelope (checkActiveGeneratorRow)
open Max.RemeshingQuadraticEnvelope.GuardFaceControls
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false

private def expected (m : Mode) (i : Piece) (target : Target) (a b : Aug) : ℤ :=
  match target with
  | .RateResidual r => rateNumerator (modeIndex m) (pieceIndex i) (decodeRates r) a b
  | .DominatingDifference r =>
    25 * (pieceNumerator (pieceIndex r.dominator) a b - pieceNumerator (pieceIndex i) a b)
  | .FaceResidual r =>
    correctionNumerator (decodeWeights r.face) (decodeEntries r.face.rows)
      (decodeEntries r.multiplier) a b - derivativeNumerator (modeIndex m) (pieceIndex i) a b

private def submitted (target : Target) (a b : Aug) : ℤ :=
  let f := match target with
    | .RateResidual r => r.residual
    | .DominatingDifference r => r.face
    | .FaceResidual r => r.residual
  gramNumerator (decodeWeights f) (decodeEntries f.rows) a b

private theorem comparison_values {m : Mode} {i : Piece} {target : Target} {a b : Aug}
    {kind : Comparison} {x y : I64}
    (h : comparison_entries m i target (slot a) (slot b) = ok (kind, x, y)) :
    x.val = expected m i target a b ∧ y.val = submitted target a b := by
  cases target with
  | RateResidual r =>
    simp only [comparison_entries, bind_ok_iff, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hx, _, hy, _, rfl, rfl⟩ := h
    exact ⟨rate_value hx, psd_value hy⟩
  | DominatingDifference r =>
    simp only [comparison_entries, bind_ok_iff, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hd, _, hi, _, hsub, _, hscale, _, hy, _, rfl, rfl⟩ := h
    refine ⟨?_, psd_value hy⟩
    rw [mul_value hscale, sub_value hsub, piece_value hd, piece_value hi, MATRIX_SCALE]
    rfl
  | FaceResidual r =>
    simp only [comparison_entries, bind_ok_iff, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hcorr, _, hderiv, _, hsub, _, hy, _, rfl, rfl⟩ := h
    refine ⟨?_, psd_value hy⟩
    rw [sub_value hsub, correction_value hcorr, derivative_value hderiv]
    rfl

private theorem equation_of_entry {m : Mode} {i : Piece} {target : Target} {a b : Aug}
    (h : check_entry m i target (slot a) (slot b) = ok (.Ok ())) :
    expected m i target a b = submitted target a b := by
  unfold check_entry at h
  obtain ⟨⟨kind, x, y⟩, values, pass⟩ := bind_ok_iff.mp h
  obtain ⟨hx, hy⟩ := comparison_values values
  simp at pass
  exact hx.symm.trans (pass.trans hy)

private abbrev Verdict := Result (core.result.Result Unit guard_face_envelope_replay.Error)

private theorem pass_both {first next : Verdict}
    (h : (do
      let r ← first
      match r with
      | .Ok _ => next
      | .Err _ => ok r) = ok (.Ok ())) :
    first = ok (.Ok ()) ∧ next = ok (.Ok ()) := by
  obtain ⟨r, hr, hn⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ => cases hn
  | Ok _ => exact ⟨hr, hn⟩

private theorem scan_four (f : Usize → Verdict)
    (h : (do
      let r ← f 0#usize
      match r with
      | .Ok _ =>
        let r1 ← f 1#usize
        match r1 with
        | .Ok _ =>
          let r2 ← f 2#usize
          match r2 with
          | .Ok _ => f 3#usize
          | .Err _ => ok r2
        | .Err _ => ok r1
      | .Err _ => ok r) = ok (.Ok ())) (k : Aug) :
    f (slot k) = ok (.Ok ()) := by
  obtain ⟨h0, h⟩ := pass_both (first := f 0#usize) h
  obtain ⟨h1, h⟩ := pass_both (first := f 1#usize) h
  obtain ⟨h2, h3⟩ := pass_both (first := f 2#usize) h
  rcases k with j | ⟨⟩
  · fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · exact h3

private theorem comparison_checked {m : Mode} {i : Piece} {target : Target}
    (run : check_comparison m i target = ok (.Ok ())) (a b : Aug) :
    expected m i target a b = submitted target a b := by
  have row := scan_four (check_comparison_row m i target) run a
  exact equation_of_entry (scan_four (check_entry m i target (slot a)) row b)

/-- Successful verification of an arbitrary submitted native row entails
acceptance by the exact rational mixed-row checker for its mode and piece. -/
theorem row_checked {m : Mode} {i : Piece} {row : Row}
    (run : check_row m i row = ok (.Ok ())) :
    checkActiveGeneratorRow (generator (modeIndex m)) triple (pieceIndex i) (decodeRow row) = true := by
  cases row with
  | Rate r => exact check_rate_of_entries _ _ _ _ _ (comparison_checked run)
  | GuardFace r =>
    obtain ⟨dominance, residual⟩ := pass_both run
    exact check_guard_of_entries _ _ _ _ _ _ _ _ (comparison_checked dominance)
      (comparison_checked residual)

/-- Every native rate proposal for the first mode's extra piece fails to gain
admission, including proposals with arbitrary weights and signed row entries. -/
theorem first_extra_rate_not_admitted (r : RateRow) :
    check_row .First .Extra (.Rate r) ≠ ok (.Ok ()) := by
  intro success
  have accepted := row_checked success
  change Max.RemeshingQuadraticEnvelope.checkGeneratorRow (generator 0) triple 2
    ⟨fun j => (decodeRates r j : ℚ), decodeFactor r.residual⟩ = true at accepted
  rw [extra_row_rejected] at accepted
  contradiction

end Max.GuardFaceEnvelopeReplayCapture

/-- info: 'Max.GuardFaceEnvelopeReplayCapture.row_checked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.GuardFaceEnvelopeReplayCapture.row_checked
