import Navier.Endpoint.Reference

/-! The reference reads the generated model's ordered rate words.
Construction admission and native arithmetic remain separate obligations.
-/

namespace Navier.Endpoint.Operator

open NavierSource Navier.SourceProofs

variable [PublicTypes]

structure Admitted (model : periodic.PeriodicTransport) : Prop where
  minimum : 3 ≤ model.cells.val
  maximum : model.cells.val ≤ 64
  right : Word.Admitted model.right_rate.bits
  left : Word.Admitted model.left_rate.bits

def Admitted.ring {model : periodic.PeriodicTransport} (admitted : Admitted model) : Ring :=
  ⟨model.cells.val, admitted.minimum, admitted.maximum,
    ⟨model.right_rate.bits, admitted.right⟩, ⟨model.left_rate.bits, admitted.left⟩⟩

def Matches (model : periodic.PeriodicTransport) (ring : Ring) : Prop :=
  ring.cells = model.cells.val ∧
    ring.right.val = model.right_rate.bits ∧ ring.left.val = model.left_rate.bits

theorem Admitted.matches {model : periodic.PeriodicTransport} (admitted : Admitted model) :
    Matches model admitted.ring := ⟨rfl, rfl, rfl⟩

theorem matches_unique {model : periodic.PeriodicTransport} {first second : Ring}
    (one : Matches model first) (two : Matches model second) : first = second := by
  rcases first with ⟨cells, minimum, maximum, right, left⟩
  rcases second with ⟨cells', minimum', maximum', right', left'⟩
  rcases one with ⟨dimension, rightWord, leftWord⟩
  rcases two with ⟨dimension', rightWord', leftWord'⟩
  have sameCells : cells = cells' := dimension.trans dimension'.symm
  have sameRight : right = right' := Subtype.ext (rightWord.trans rightWord'.symm)
  have sameLeft : left = left' := Subtype.ext (leftWord.trans leftWord'.symm)
  subst cells'
  subst right'
  subst left'
  rfl

theorem matches_admitted {model : periodic.PeriodicTransport} {ring : Ring}
    (matched : Matches model ring) : Admitted model := by
  rcases matched with ⟨cells, right, left⟩
  exact ⟨by simpa only [← cells] using ring.minimum,
    by simpa only [← cells] using ring.maximum,
    by simpa only [← right] using ring.right.property,
    by simpa only [← left] using ring.left.property⟩

theorem unequal_rate_excludes_match {model : periodic.PeriodicTransport} {ring : Ring}
    (different : ring.right.val ≠ model.right_rate.bits ∨ ring.left.val ≠ model.left_rate.bits) :
    ¬Matches model ring := by
  intro matched
  rcases different with right | left
  · exact right matched.2.1
  · exact left matched.2.2

end Navier.Endpoint.Operator

/-- info: 'Navier.Endpoint.Operator.Admitted.ring' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Operator.Admitted.ring

/-- info: 'Navier.Endpoint.Operator.Admitted.matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Operator.Admitted.matches

/-- info: 'Navier.Endpoint.Operator.matches_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Operator.matches_unique

/-- info: 'Navier.Endpoint.Operator.matches_admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Operator.matches_admitted

/-- info: 'Navier.Endpoint.Operator.unequal_rate_excludes_match' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Operator.unequal_rate_excludes_match
