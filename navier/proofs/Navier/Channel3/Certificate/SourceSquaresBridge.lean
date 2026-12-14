import Navier.Channel3.Certificate.SourceSquaresCalls
import Navier.Channel3.Certificate.SourceHost
import Navier.Arithmetic.QuarticSquares

/-! Exact call identities and word-only conversion for the actual owner loop.
These facts do not assert public-wrapper or concurrent-memory adequacy. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Arithmetic

namespace Navier.Channel3.Certificate.SourceSquaresBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

abbrev Prepared := NavierChannel3SquaresSource.cartesian.channel3.transport.PreparedChannelTransport3
abbrev CapturedRow := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.AccuracyRow3
abbrev CapturedTerm := NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.QuarticTerm3
abbrev Term := NavierQuarticSource.reference.quartic.Term
abbrev Row := NavierQuarticSource.reference.quartic.Row
abbrev Sum := NavierQuarticSource.reference.quartic_squares.RowSquares

namespace Core
export NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares
  (begin arithmetic_terms arithmetic_terms_loop step_row advance_rows advance_rows_loop complete
    Transition3 StageMomentumSquares3Error)
end Core

theorem capture_call (prepared : Prepared) (stage face : Usize) :
    NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row
      prepared stage face = SourceHost.call prepared stage face := by
  rw [SourceSquaresCalls.capture_root_call]

theorem evaluate_call (terms : Array Term 46#usize) :
    NavierChannel3SquaresSource.reference.quartic.evaluate terms =
      NavierQuarticSource.reference.quartic.evaluate terms := by
  rw [SourceSquaresCalls.evaluate_root_call]

theorem square_push_call (sum : Sum) (row : Row) :
    NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.push sum row =
      NavierQuarticSource.reference.quartic_squares.RowSquares.push sum row := by
  rw [SourceSquaresCalls.push_root_call]

theorem sum_new_call (limit : U64) :
    NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.new limit =
      NavierQuarticSource.reference.quartic_squares.RowSquares.new limit := by
  rw [SourceSquaresCalls.new_root_call]

theorem forcing_method (prepared : Prepared) :
    NavierChannel3SquaresSource.cartesian.channel3.ChannelForcing3.method prepared.receipt.forcing =
      ok (SourceHost.method prepared) := SourceHost.method_call prepared

theorem temporal_descriptor (prepared : Prepared) :
    NavierChannel3SquaresSource.cartesian.channel3.temporal.ChannelMethod3.descriptor
        (SourceHost.method prepared) = ok (SourceTemporal.descriptor (SourceHost.method prepared)) :=
  SourceTemporal.descriptor_call _

def convertTerm (term : CapturedTerm) : Term := ⟨term.coefficient, term.factors⟩

def converted (row : CapturedRow) : Array Term 46#usize :=
  SourceHost.arrayFromFn 46#usize fun index => convertTerm (SourceRows.arrayAt row.terms index)

theorem converted_at (row : CapturedRow) (index : Fin 46) :
    SourceRows.arrayAt (converted row) index = convertTerm (SourceRows.arrayAt row.terms index) := by
  simp only [converted, SourceHost.arrayFromFn_at]

theorem arithmetic_terms_spec (row : CapturedRow) :
    Core.arithmetic_terms row ⦃ terms => terms = converted row ⦄ := by
  unfold Core.arithmetic_terms
  unfold Core.arithmetic_terms_loop
  dsimp only
  apply loop.spec_decr_nat
    (measure := fun (state : Array Term 46#usize × Usize) => 46 - state.2.val)
    (inv := fun (state : Array Term 46#usize × Usize) =>
      state.2.val ≤ 46 ∧ SourceHost.Prefix state.1 (converted row) state.2.val)
    (post := fun terms => terms = converted row)
    (body := fun (state : Array Term 46#usize × Usize) =>
      NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.arithmetic_terms_loop.body row state.1 state.2)
    (x := (Array.repeat 46#usize ({ coefficient := 0#i16, factors := Array.repeat 4#usize 0#u64 } : Term), 0#usize))
  · rintro ⟨terms, index⟩ ⟨bounded, before⟩
    dsimp only at bounded before ⊢
    by_cases inside : index.val < 46
    · have active : index < 46#usize := inside
      have read := SourceHost.array_read row.terms index inside
      have update := SourceHost.array_update terms index
        (SourceRows.arrayAt (converted row) ⟨index.val, inside⟩) inside
      rw [converted_at] at update
      simp only [convertTerm] at update
      obtain ⟨next, advanced, value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = index.val + 1 := by scalar_tac
      simp only [NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.arithmetic_terms_loop.body,
        if_pos active, read, bind_tc_ok, update, advanced, spec_ok]
      refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [next_value]
      simpa only [converted_at, convertTerm] using SourceHost.prefix_set terms (converted row) index inside before
    · have inactive : ¬index < 46#usize := inside
      have count : index.val = 46 := by omega
      simp only [NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.arithmetic_terms_loop.body,
        if_neg inactive, spec_ok]
      apply SourceHost.prefix_complete terms (converted row)
      change SourceHost.Prefix terms (converted row) 46
      simpa only [count] using before
  · exact ⟨by decide, SourceHost.prefix_zero _ _⟩

theorem arithmetic_terms_call (row : CapturedRow) : Core.arithmetic_terms row = ok (converted row) := by
  obtain ⟨terms, called, same⟩ := spec_imp_exists (arithmetic_terms_spec row)
  simpa only [same] using called

theorem rational_word (word : U64) : QuarticRow.rationalWord word = SourceRows.wordQ word := by
  unfold QuarticRow.rationalWord Signed.signedWord SourceRows.wordQ
  split <;> rfl

theorem rational_term (term : CapturedTerm) :
    QuarticRow.rationalTerm (convertTerm term) = SourceRows.termQ term := by
  simp only [QuarticRow.rationalTerm, QuarticAdmission.rawFactor, convertTerm,
    rational_word, SourceRows.termQ]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero, mul_one]
  simp [SourceRows.arrayAt, mul_assoc]

theorem rational_row (row : CapturedRow) :
    ((converted row).val.map QuarticRow.rationalTerm).sum = SourceRows.rowQ row.terms := by
  unfold converted SourceHost.arrayFromFn SourceRows.rowQ
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro index _
  exact rational_term _

end Navier.Channel3.Certificate.SourceSquaresBridge
