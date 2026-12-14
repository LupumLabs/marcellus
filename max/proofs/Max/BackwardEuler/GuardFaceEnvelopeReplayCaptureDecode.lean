import Max.Generated.GuardFaceEnvelopeReplaySource
import Max.BackwardEuler.GuardFaceEnvelopeReplayCaptureAlgebra
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop

/-! # Decoding the captured guard-face envelope certificate and its machine arithmetic -/

namespace Max.GuardFaceEnvelopeReplayCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEnvelopeReplaySource MaxGuardFaceEnvelopeReplaySource.guard_face_envelope_replay
open Max.RemeshingQuadraticEnvelope (ActiveGeneratorRow)
open Max.RemeshingQuadraticEnvelope.GuardFaceControls

set_option autoImplicit false

def modeIndex : Mode → Fin 2
  | .First => 0
  | .Second => 1

def pieceIndex : Piece → Fin 3
  | .Anchor => 0
  | .Plane => 1
  | .Extra => 2

def slot : Aug → Usize := four 0#usize 1#usize 2#usize 3#usize

def rateSlot : Fin 3 → Usize := ![0#usize, 1#usize, 2#usize]

private theorem slot_lt : ∀ a, (slot a).val < (4#usize : Usize).val := by decide +kernel

private theorem rateSlot_lt : ∀ j, (rateSlot j).val < (3#usize : Usize).val := by decide +kernel

def fourAt {α : Type} (v : Std.Array α 4#usize) (a : Aug) : α :=
  v.val[(slot a).val]'(by rw [v.property]; exact slot_lt a)

def threeAt {α : Type} (v : Std.Array α 3#usize) (j : Fin 3) : α :=
  v.val[(rateSlot j).val]'(by rw [v.property]; exact rateSlot_lt j)

theorem index_four {α : Type} (v : Std.Array α 4#usize) (a : Aug) :
    v.index_usize (slot a) = ok (fourAt v a) := by
  obtain ⟨_, h, rfl⟩ := WP.spec_imp_exists
    (Std.Array.index_usize_spec v (slot a) (by rw [Std.Array.length, v.property]; exact slot_lt a))
  exact h

theorem index_three {α : Type} (v : Std.Array α 3#usize) (j : Fin 3) :
    v.index_usize (rateSlot j) = ok (threeAt v j) := by
  obtain ⟨_, h, rfl⟩ := WP.spec_imp_exists
    (Std.Array.index_usize_spec v (rateSlot j)
      (by rw [Std.Array.length, v.property]; exact rateSlot_lt j))
  exact h

def decodeWeights (f : PsdFactor) (a : Aug) : ℕ := (fourAt f.weights a).val

def decodeEntries (r : Std.Array (Std.Array I16 4#usize) 4#usize) (a b : Aug) : ℤ :=
  (fourAt (fourAt r a) b).val

def decodeRates (r : RateRow) (i : Fin 3) : ℕ := (threeAt r.rates i).val

def decodeFactor (f : PsdFactor) : Max.RemeshingQuadraticEnvelope.PsdFactor Aug :=
  fifthsFactor (decodeWeights f) (decodeEntries f.rows)

/-- Decode the submitted tag, rates, weights, factors and multiplier into the
exact checker on the fixed three-piece list. -/
def decodeRow : Row → ActiveGeneratorRow (Fin 3) Coord
  | .Rate r => .rate ⟨fun i => (decodeRates r i : ℚ), decodeFactor r.residual⟩
  | .GuardFace r => .guardFace ⟨pieceIndex r.dominator, decodeFactor r.face,
      fifthsMatrix (decodeEntries r.multiplier), decodeFactor r.residual⟩

theorem widen_unsigned (x : U16) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  exact UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)

theorem widen_signed (x : I16) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

theorem add_value {x y out : I64} (h : x + y = ok out) : out.val = x.val + y.val := by
  have spec := IScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

theorem sub_value {x y out : I64} (h : x - y = ok out) : out.val = x.val - y.val := by
  have spec := IScalar.sub_equiv x y
  rw [h] at spec
  exact spec.2.1

theorem mul_value {x y out : I64} (h : x * y = ok out) : out.val = x.val * y.val := by
  have spec := IScalar.mul_equiv x y
  change IScalar.mul x y = ok out at h
  rw [h] at spec
  exact spec.2.2.1

end Max.GuardFaceEnvelopeReplayCapture
