import Max.Arithmetic.RationalEnvelopeViolationAlgebra
import Max.Generated.RationalEnvelopeViolationSource
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop

/-! # Decoding the supplied matrix slice, generator and rational point -/

namespace Max.RationalEnvelopeViolationCapture

open Aeneas Aeneas.Std Result
open MaxRationalEnvelopeViolationSource.rational_envelope_violation
open Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

abbrev PieceWords := Std.Array (Std.Array I64 4#usize) 4#usize
abbrev GeneratorWords := Std.Array (Std.Array I64 3#usize) 3#usize
abbrev WideVector := Std.Array I128 4#usize

private def entry {α : Type} {len : Usize} (a : Std.Array α len) (i : Fin len.val) : α :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

def fourIndex : Aug → Fin 4 := Sum.elim (fun i => i.castSucc) (fun _ => 3)

def readFour {α : Type} (a : Std.Array α 4#usize) (i : Aug) : α :=
  entry a (fourIndex i)

def readThree {α : Type} (a : Std.Array α 3#usize) (i : Coord) : α :=
  entry a i

private theorem index_entry {α : Type} {len : Usize} (a : Std.Array α len) (i : Usize)
    (hi : i.val < len.val) : a.index_usize i = ok (entry a ⟨i.val, hi⟩) := by
  obtain ⟨_, h, rfl⟩ := WP.spec_imp_exists (Std.Array.index_usize_spec a i
    (by rw [Std.Array.length, a.property]; exact hi))
  exact h

theorem index4_0 {α : Type} (a : Std.Array α 4#usize) :
    a.index_usize 0#usize = ok (readFour a (.inl 0)) := index_entry a _ (by decide)
theorem index4_1 {α : Type} (a : Std.Array α 4#usize) :
    a.index_usize 1#usize = ok (readFour a (.inl 1)) := index_entry a _ (by decide)
theorem index4_2 {α : Type} (a : Std.Array α 4#usize) :
    a.index_usize 2#usize = ok (readFour a (.inl 2)) := index_entry a _ (by decide)
theorem index4_3 {α : Type} (a : Std.Array α 4#usize) :
    a.index_usize 3#usize = ok (readFour a (.inr ())) := index_entry a _ (by decide)

theorem index3_0 {α : Type} (a : Std.Array α 3#usize) :
    a.index_usize 0#usize = ok (readThree a 0) := index_entry a _ (by decide)
theorem index3_1 {α : Type} (a : Std.Array α 3#usize) :
    a.index_usize 1#usize = ok (readThree a 1) := index_entry a _ (by decide)
theorem index3_2 {α : Type} (a : Std.Array α 3#usize) :
    a.index_usize 2#usize = ok (readThree a 2) := index_entry a _ (by decide)

def vectorWords {ty : IScalarTy} (a : Std.Array (IScalar ty) 4#usize) (i : Aug) : ℤ :=
  (readFour a i).val

def pieceWords (a : PieceWords) (i j : Aug) : ℤ := vectorWords (readFour a i) j

def generatorWords (a : GeneratorWords) (i j : Coord) : ℤ := (readThree (readThree a i) j).val

def pieceAt (m : Model) (i : Fin m.pieces.val.length) : PieceWords := m.pieces.val[i.val]

/-- Decode each input word of the generator using the supplied common scale. -/
def decodeGenerator (m : Model) : Form Coord :=
  scaledForm (generatorWords m.generator) m.generator_denominator.val

/-- The index ranges over the actual borrowed slice, preserving its order and multiplicities. -/
def decodePiece (m : Model) (i : Fin m.pieces.val.length) : Form Aug :=
  scaledForm (pieceWords (pieceAt m i)) m.piece_denominator.val

/-- The fourth coordinate is the submitted augmented coordinate. -/
def decodePoint (w : Witness) : Aug → ℚ :=
  scaledVector (vectorWords w.numerators) w.denominator.val

end Max.RationalEnvelopeViolationCapture
