import Max.Arithmetic.RationalEnvelopeViolationArithmetic

/-! # Rational generator violation implied by the public Rust verifier

A successful return binds the exact supplied model, selected piece and point. The
closed comparisons range over the original borrowed slice, including duplicate
pieces and ties. All integer equations come from the successful checked operations.
-/

namespace Max.RationalEnvelopeViolationCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxRationalEnvelopeViolationSource.rational_envelope_violation
open Max.SwitchedQuadraticReadCapture (bind_ok_iff index_of_ok scan_ok pass_increment)
open Max.RemeshingQuadraticEnvelope (checkRationalGeneratorViolation)

set_option autoImplicit false

private def scoreBound (pieces : Slice PieceWords) (n : WideVector) (winner : I128) (k : ℕ) : Prop :=
  ∀ a, pieces.val[k]? = some a → bilinear (pieceWords a) (vectorWords n) (vectorWords n) ≤ winner.val

private theorem activity_of_scan {pieces : Slice PieceWords} {selected : Usize}
    {n : WideVector} {winner : I128} (own : scoreBound pieces n winner selected.val)
    (h : check_activity pieces selected n winner = ok (.Ok ())) (j : Fin pieces.val.length) :
    scoreBound pieces n winner j.val := by
  refine scan_ok pieces.val.length (scoreBound pieces n winner)
    (check_activity_loop.body pieces selected n winner) ?_ 0#usize h j.val (Nat.zero_le _) j.isLt
  intro s more c step
  simp only [check_activity_loop.body, UScalar.lt_equiv, Slice.len_val, more, if_true] at step
  by_cases same : s = selected
  · subst s
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at step
    exact pass_increment own step
  · simp only [bne_iff_ne, if_pos same] at step
    obtain ⟨a, slot, step⟩ := bind_ok_iff.mp step
    obtain ⟨o, score, step⟩ := bind_ok_iff.mp step
    rcases o with _ | ⟨hn, z⟩
    · cases step
      trivial
    change (if z > winner then
      ok (done (core.result.Result.Err (MaxRationalEnvelopeViolationSource.rational_envelope_violation.Error.InactivePiece s))) else do
      let next ← s + 1#usize
      ok (cont next)) = ok c at step
    split at step
    · cases step
      trivial
    next below =>
      apply pass_increment _ step
      intro b hb
      rw [index_of_ok slot] at hb
      cases hb
      rw [← (piece_score_value score).2]
      exact le_of_not_gt below

private theorem passed_guard {α ε : Type} {P : Prop} [Decidable P] {error : ε}
    {next : Result (core.result.Result α ε)} {out : α}
    (h : (if P then ok (.Err error) else next) = ok (.Ok out)) :
    ¬ P ∧ next = ok (.Ok out) := by
  split at h <;> simp_all

private theorem positive_word {ty : UScalarTy} {n : UScalar ty} (h : n ≠ UScalar.zero) :
    0 < n.val := Nat.pos_of_ne_zero fun zero => h (UScalar.eq_of_val_eq (by simpa using zero))

/-- Data checked by the captured successful return. The finite selected index
uses the bound established by the verifier on this very slice. -/
structure Accepted (m : Model) (w : Witness) (out : Admitted) : Prop where
  model_bound : Admitted.impl.model out = ok m
  witness_bound : Admitted.impl.witness out = ok w
  pieces_nonempty : 0 < m.pieces.val.length
  pieces_le : m.pieces.val.length ≤ 6
  selected_lt : w.piece.val < m.pieces.val.length
  generator_denominator_pos : 0 < m.generator_denominator.val
  piece_denominator_pos : 0 < m.piece_denominator.val
  witness_denominator_pos : 0 < w.denominator.val
  checked : checkRationalGeneratorViolation (decodeGenerator m) (decodePiece m)
    ⟨w.piece.val, selected_lt⟩ (decodePoint w) = true

/-- Every successful result of the generated public verifier checks the same
selected index, rational state, and supplied coefficients in the exact Lean replay. -/
theorem accepted_of_verify {m : Model} {w : Witness} {out : Admitted}
    (h : verify m w = ok (.Ok out)) : Accepted m w out := by
  unfold verify at h
  obtain ⟨nonempty, h⟩ := passed_guard h
  obtain ⟨bound, h⟩ := passed_guard h
  obtain ⟨index, h⟩ := passed_guard h
  obtain ⟨genDen, h⟩ := passed_guard h
  obtain ⟨pieceDen, h⟩ := passed_guard h
  obtain ⟨pointDen, h⟩ := passed_guard h
  obtain ⟨n, widened, h⟩ := bind_ok_iff.mp h
  obtain ⟨a, slot, h⟩ := bind_ok_iff.mp h
  obtain ⟨scored, scoreRun, h⟩ := bind_ok_iff.mp h
  rcases scored with _ | ⟨hn, winner⟩
  · cases h
  obtain ⟨active, activity, h⟩ := bind_ok_iff.mp h
  cases active with
  | Err _ => cases h
  | Ok _ =>
    obtain ⟨acted, action, h⟩ := bind_ok_iff.mp h
    rcases acted with _ | v
    · cases h
    obtain ⟨deriv, derivative, h⟩ := bind_ok_iff.mp h
    rcases deriv with _ | z
    · cases h
    obtain ⟨sign, output⟩ := passed_guard h
    cases output
    have hi : w.piece.val < m.pieces.val.length := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using lt_of_not_ge index
    have hg := positive_word genDen
    have hp := positive_word pieceDen
    have hw := positive_word pointDen
    refine ⟨rfl, rfl, positive_word nonempty, ?_, hi, hg, hp, hw, ?_⟩
    · simpa [UScalar.le_equiv, MAX_PIECES] using le_of_not_gt bound
    let i : Fin m.pieces.val.length := ⟨w.piece.val, hi⟩
    have actual (j : Fin m.pieces.val.length) : m.pieces.val[j.val]? = some (pieceAt m j) :=
      List.getElem?_eq_getElem j.isLt
    have selected : a = pieceAt m i := Option.some.inj ((index_of_ok slot).symm.trans (actual i))
    obtain ⟨hn_eq, winner_eq⟩ := piece_score_value scoreRun
    have own : scoreBound m.pieces n winner w.piece.val := by
      intro b hb
      rw [index_of_ok slot] at hb
      cases hb
      exact le_of_eq winner_eq.symm
    have der := derivative_numerator_value hn_eq derivative
    rw [generator_action_value action, widen4_value widened, selected] at der
    apply check_of_numerators (generatorWords m.generator) (fun j => pieceWords (pieceAt m j)) i
      (vectorWords w.numerators) _ _ _ hg hp hw
    · intro j
      have hj := activity_of_scan own activity j _ (actual j)
      simpa only [winner_eq, selected, widen4_value widened] using hj
    · rw [← der]
      exact lt_of_not_ge sign

/-- info: 'Max.RationalEnvelopeViolationCapture.accepted_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_of_verify

/-- The rational checker accepts the supplied point at the supplied index. -/
theorem checkRationalGeneratorViolation_of_verify {m : Model} {w : Witness} {out : Admitted}
    (h : verify m w = ok (.Ok out)) :
    ∃ inBounds : w.piece.val < m.pieces.val.length,
      checkRationalGeneratorViolation (decodeGenerator m) (decodePiece m)
        ⟨w.piece.val, inBounds⟩ (decodePoint w) = true :=
  ⟨(accepted_of_verify h).selected_lt, (accepted_of_verify h).checked⟩

/-- info: 'Max.RationalEnvelopeViolationCapture.checkRationalGeneratorViolation_of_verify'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkRationalGeneratorViolation_of_verify

end Max.RationalEnvelopeViolationCapture
