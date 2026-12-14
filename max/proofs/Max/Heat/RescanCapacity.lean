import Max.Heat.RescanIncidence
import Max.Arithmetic.WordExpansion

/-!
# Storage bounds for a native witness rescan

The size limit follows the extracted Aeneas model of 32-bit or 64-bit
`usize`. Count each completed face once per cell. In-flight tail and head
contributions can be at different positions of the same expansion, even
when both endpoints name one cell.
-/

namespace Max.Rescan

open Aeneas Aeneas.Std Result MaxRescanSource
open Max.SignedUpdate (capacity)
open Max.WideNearest (overflowMidpoint)
open Max.WordExpansion (emittedValue)

set_option autoImplicit false
set_option exponentiation.threshold 2200

def faceUnitBound : Nat := 2 ^ 2099

theorem usize_bound_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]
    decide
  · rw [h, U64.max_eq]
    decide

theorem slice_length_lt_two_pow_64 {α : Type} (s : Slice α) : s.length < 2 ^ 64 :=
  s.length_ineq.trans_lt usize_bound_lt

theorem endpointDelta_abs (node : circuit.Node) (cell : Nat) (amount : Int) :
    (endpointDelta node cell amount).natAbs ≤ amount.natAbs := by
  cases node with
  | Electrode _ => simp [endpointDelta]
  | Cell index => by_cases atCell : index.val = cell <;> simp [endpointDelta, atCell]

/-- A completed face contributes at most one amount per cell. If both
endpoints identify the same cell, their signed amounts cancel exactly. -/
theorem faceDelta_abs (face : circuit.Face) (cell : Nat) (amount : Int) :
    (faceDelta face cell amount).natAbs ≤ amount.natAbs := by
  rcases face with ⟨tail, head, _, _, _, _⟩
  cases tail <;> cases head <;> simp only [faceDelta, endpointDelta] <;>
    (repeat' split) <;> simp

private theorem originalOutflow_abs_count (pairs : List (circuit.Face × Int)) (limit : Nat)
    (bounded : ∀ pair ∈ pairs, pair.2.natAbs ≤ limit) (cell : Nat) :
    (originalOutflow pairs cell).natAbs ≤ pairs.length * limit := by
  induction pairs with
  | nil => simp [originalOutflow]
  | cons pair rest ih =>
    obtain ⟨face, units⟩ := pair
    have head := (faceDelta_abs face cell units).trans (bounded _ (List.mem_cons_self ..))
    have tail := ih (fun pair member => bounded pair (List.mem_cons_of_mem _ member))
    change (faceDelta face cell units + originalOutflow rest cell).natAbs ≤ (rest.length + 1) * limit
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * limit) limit]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add head tail)

theorem originalOutflow_abs_bound (pairs : List (circuit.Face × Int))
    (bounded : ∀ pair ∈ pairs, pair.2.natAbs < faceUnitBound) (cell : Nat) :
    (originalOutflow pairs cell).natAbs ≤ (2 * pairs.length) * faceUnitBound :=
  (originalOutflow_abs_count pairs faceUnitBound (fun pair member => (bounded pair member).le) cell).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- The conservative room check used by the two native endpoint writes. -/
theorem within_face_room {faces processed : Nat} (size : faces ≤ Usize.max)
    (processedBound : processed ≤ faces) {base delta word : Int}
    (baseAbs : base.natAbs ≤ (2 * processed + 1) * faceUnitBound)
    (deltaAbs : delta.natAbs ≤ 2 * faceUnitBound) (wordAbs : word.natAbs < faceUnitBound) :
    (base + delta).natAbs + 2 * word.natAbs < capacity := by
  have processedLt : processed < 2 ^ 64 := processedBound.trans_lt (size.trans_lt usize_bound_lt)
  have count : 2 * processed + 1 ≤ 2 ^ 65 := by omega
  have baseRoom := baseAbs.trans (Nat.mul_le_mul_right faceUnitBound count)
  have triangle := Int.natAbs_add_le base delta
  have budget : (base + delta).natAbs + 2 * word.natAbs ≤ 2 ^ 65 * faceUnitBound + 4 * faceUnitBound := by
    omega
  exact budget.trans_lt (by decide +kernel)

private theorem midpoint_lt_face_total : overflowMidpoint < 2 ^ 2098 := by
  unfold overflowMidpoint
  rw [Nat.pow_add 2 54 2044]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)

theorem complete_face_subtotal_abs (pairs : List (circuit.Face × Int))
    (size : pairs.length < 2 ^ 64) (bounded : ∀ pair ∈ pairs, pair.2.natAbs < overflowMidpoint)
    (cell : Nat) {port : Int} (portAbs : port.natAbs < 2 ^ 2098) :
    (originalOutflow pairs cell - port).natAbs ≤ 2 ^ 2162 := by
  have done := originalOutflow_abs_count pairs (2 ^ 2098)
    (fun pair member => ((bounded pair member).trans midpoint_lt_face_total).le) cell
  calc
    _ ≤ (originalOutflow pairs cell).natAbs + port.natAbs := Int.natAbs_sub_le ..
    _ ≤ pairs.length * 2 ^ 2098 + 2 ^ 2098 := Nat.add_le_add done portAbs.le
    _ = (pairs.length + 1) * 2 ^ 2098 := by simp [Nat.add_mul]
    _ ≤ 2 ^ 64 * 2 ^ 2098 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 2162 := (Nat.pow_add 2 64 2098).symm

theorem asynchronous_endpoint_prefix_fits (face : circuit.Face) (cell : Nat)
    {base tailPrefix headPrefix : Int} (baseAbs : base.natAbs ≤ 2 ^ 2162)
    (tailAbs : tailPrefix.natAbs < faceUnitBound) (headAbs : headPrefix.natAbs < faceUnitBound) :
    (base + endpointDelta face.tail cell tailPrefix + endpointDelta face.head cell (-headPrefix)).natAbs <
      capacity := by
  let tail := endpointDelta face.tail cell tailPrefix
  let head := endpointDelta face.head cell (-headPrefix)
  have bt : tail.natAbs ≤ tailPrefix.natAbs := endpointDelta_abs ..
  have bh : head.natAbs ≤ headPrefix.natAbs := by simpa [head] using
    (endpointDelta_abs face.head cell (-headPrefix))
  change (base + tail + head).natAbs < capacity
  calc
    _ ≤ (base + tail).natAbs + head.natAbs := Int.natAbs_add_le ..
    _ ≤ (base.natAbs + tail.natAbs) + head.natAbs := Nat.add_le_add_right (Int.natAbs_add_le ..) _
    _ ≤ 2 ^ 2162 + 2 * faceUnitBound := by omega
    _ < capacity := by decide +kernel

/-- Every state between word writes fits, using the prefixes proved by the
actual extracted iterator. The independent counts include tail-before-head. -/
theorem word_expansion_prefixes_fit
    (input : MaxWordExpansionSource.sum.ExactSum) (admitted : Max.WordExpansion.Admitted input)
    (face : circuit.Face) (cell : Nat) {base : Int} (baseAbs : base.natAbs ≤ 2 ^ 2162) :
    ∃ state words, MaxWordExpansionSource.sum.ExactSum.word_expansion input = ok state ∧
      Max.WordExpansion.Emits state words ∧ emittedValue words = Max.WordExpansion.exactValue input ∧
      ∀ tailCount headCount,
        (base + endpointDelta face.tail cell (emittedValue (words.take tailCount)) +
          endpointDelta face.head cell (-emittedValue (words.take headCount))).natAbs < capacity := by
  obtain ⟨state, words, initial, emits, _, exactValue, bounds⟩ := Max.WordExpansion.word_expansion_bounded input admitted
  exact ⟨state, words, initial, emits, exactValue, fun t h =>
    asynchronous_endpoint_prefix_fits face cell baseAbs (bounds t) (bounds h)⟩

end Max.Rescan

/-- info: 'Max.Rescan.within_face_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.within_face_room

/-- info: 'Max.Rescan.complete_face_subtotal_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.complete_face_subtotal_abs
