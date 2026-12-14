import Navier.CorridorSource.Generated
import Navier.TwoScaleCrossings.Corridor

/-! The translated stencil predicate establishes a complete original interior row. -/

namespace Navier.CorridorSource

open Aeneas Aeneas.Std GroundedPotential TwoScaleCrossings

theorem accepts_iff (stencil start finish : Std.U8) :
    NavierCorridorSource.admits_interior stencil start finish = .ok true ↔
      start ≠ finish ∧ stencil = (start ||| finish) := by
  by_cases same : start = finish <;> simp [NavierCorridorSource.admits_interior, same, lift, bind_tc_ok]

def faceIndex : Face → ℕ
  | .xMin => 0
  | .xMax => 1
  | .yMin => 2
  | .yMax => 3
  | .zMin => 4
  | .zMax => 5

def faceWord : Face → Std.U8
  | .xMin => 1#u8
  | .xMax => 2#u8
  | .yMin => 4#u8
  | .yMax => 8#u8
  | .zMin => 16#u8
  | .zMax => 32#u8

def bit (word : Std.U8) (index : ℕ) : Bool := word.bv.getLsbD index

private theorem bit_or (a b : Std.U8) (i : ℕ) :
    bit (a ||| b) i = (bit a i || bit b i) := by
  simp [bit, BitVec.getLsbD_or]

private theorem face_bit (a b : Face) : bit (faceWord a) (faceIndex b) = decide (b = a) := by
  cases a <;> cases b <;> decide

private theorem inlet_bit (a : Face) : bit (faceWord a) 6 = false := by cases a <;> decide

private theorem outlet_bit (a : Face) : bit (faceWord a) 7 = false := by cases a <;> decide

/-- Correspondence of one native `Domain` stencil to its original row. -/
structure Decoded {Cell : Type*} (graph : Graph Cell) (center : Cell) (stencil : Std.U8) : Prop where
  shared : ∀ face, (graph.neighbor center face).isSome = bit stencil (faceIndex face)
  inlet : graph.inlet center = bit stencil 6
  outlet : graph.outlet center = bit stencil 7

/-- A true return, exact stencil decoding and the chosen shared destinations fill the
original-row premises for one interior. -/
def interior_of_accept {Cell : Type*} {graph : Graph Cell} {previous center next : Cell}
    {stencil : Std.U8} (back forward : Face)
    (decoded : Decoded graph center stencil)
    (backShared : graph.neighbor center back = some previous)
    (forwardShared : graph.neighbor center forward = some next)
    (accepted : NavierCorridorSource.admits_interior stencil (faceWord back) (faceWord forward) =
      .ok true) : CorridorInterior graph previous center next := by
  obtain ⟨distinct, complete⟩ := (accepts_iff _ _ _).mp accepted
  refine ⟨back, forward, fun h => distinct (congrArg faceWord h), backShared, forwardShared,
    ?_, ?_, ?_⟩
  · intro face noBack noForward
    have absent := decoded.shared face
    rw [complete, bit_or, face_bit, face_bit] at absent
    simp only [noBack, noForward, decide_false, Bool.or_self] at absent
    cases found : graph.neighbor center face
    · rfl
    · simp [found] at absent
  · rw [decoded.inlet, complete, bit_or, inlet_bit, inlet_bit, Bool.or_self]
  · rw [decoded.outlet, complete, bit_or, outlet_bit, outlet_bit, Bool.or_self]

end Navier.CorridorSource
