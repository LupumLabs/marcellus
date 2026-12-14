import Max.Generated.GuardFaceEnvelopeReplaySource

/-! Verdict controls on the generated public Rust verifier. -/

namespace Max.GuardFaceEnvelopeReplaySourceControls

open Aeneas Aeneas.Std Result
open MaxGuardFaceEnvelopeReplaySource.guard_face_envelope_replay

set_option autoImplicit false

private def vec (a b c d : I16) : Array I16 4#usize := Array.make 4#usize [a, b, c, d]

private def weights (a b c d : U16) : Array U16 4#usize := Array.make 4#usize [a, b, c, d]

private def blank : Array I16 4#usize := vec 0#i16 0#i16 0#i16 0#i16

private def stateFactor (normal : Array I16 4#usize) (w : U16) : PsdFactor :=
  ⟨weights 2#u16 0#u16 w 0#u16,
    Array.make 4#usize [normal, blank, vec 0#i16 0#i16 5#i16 0#i16, blank]⟩

private def face : PsdFactor :=
  ⟨weights 0#u16 0#u16 0#u16 1#u16,
    Array.make 4#usize [blank, blank, blank, vec 0#i16 0#i16 5#i16 5#i16]⟩

private def originalRows (normal : Array I16 4#usize) (rate : U16) (scaledRate : I16) :
    ModeRows :=
  { anchor := .Rate ⟨Array.make 3#usize [0#u16, rate, 0#u16], stateFactor normal rate⟩
    plane := .Rate ⟨Array.repeat 3#usize 0#u16, stateFactor normal 0#u16⟩
    extra := .GuardFace
      ⟨.Plane, face, Array.make 4#usize [blank, blank, blank, vec 0#i16 0#i16 scaledRate 0#i16],
        stateFactor normal 0#u16⟩ }

private def firstNormal : Array I16 4#usize := vec 0#i16 5#i16 0#i16 0#i16

def original : Certificate :=
  ⟨originalRows firstNormal 1#u16 5#i16, originalRows (vec 4#i16 (-3)#i16 0#i16 0#i16) 2#u16 10#i16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The public verifier accepts all six submitted rows. -/
theorem guard_face_admitted : verify original = ok (.Ok ⟨original⟩) := by
  with_unfolding_all rfl

private def shiftedRate : RateRow :=
  ⟨Array.make 3#usize [0#u16, 5#u16, 0#u16],
    ⟨weights 0#u16 2#u16 0#u16 5#u16,
      Array.make 4#usize [blank, firstNormal, blank, vec 0#i16 0#i16 4#i16 5#i16]⟩⟩

def shiftedRateCertificate : Certificate :=
  { original with first := { original.first with extra := .Rate shiftedRate } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The shifted PSD factor has numerator 80 where the exact rate row requires 75. -/
theorem shifted_rate_refused :
    verify shiftedRateCertificate =
      ok (.Err ⟨.RateResidual, .First, .Extra, (2#usize, 2#usize)⟩) := by
  with_unfolding_all rfl

end Max.GuardFaceEnvelopeReplaySourceControls
