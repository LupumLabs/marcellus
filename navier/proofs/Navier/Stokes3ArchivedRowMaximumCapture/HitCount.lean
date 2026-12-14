import Lean

/-! Kernel-checked integer cardinality of the original finite rank traversal. -/

namespace NavierStokes3ArchivedRowMaximumCapture

set_option autoImplicit false

/-- Integer predicate at the original X-major, Z-fastest box rank. -/
def slotHit (k : Nat) : Bool :=
  let x : Int := (k : Int) / 589 - 6
  let y : Int := (k : Int) / 31 % 19 - 9
  let z : Int := (k : Int) % 31 - 15
  decide ((x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    ((-x + 5 * y + 3 * z) % 7 = 0 ∧ (2 * x - 3 * y + z) % 7 = 0 ∧
      (3 * x - y - 2 * z) % 7 = 0) ∧
    (15 * x) ^ 2 + (10 * y) ^ 2 + (6 * z) ^ 2 ≤ 9118)

private def blockCount (start length : Nat) : Nat := (List.range' start length).countP slotHit

private theorem split_count (start rest : Nat) :
    blockCount start (589 + rest) = blockCount start 589 + blockCount (start + 589) rest := by
  unfold blockCount
  rw [← List.range'_append_1 (s := start) (m := 589) (n := rest), List.countP_append]

-- Each contiguous block contains all (Y, Z) pairs at a single X coordinate.
section

set_option maxRecDepth 4096

private theorem count_0 : blockCount 0 589 = 9 := by decide +kernel
private theorem count_1 : blockCount 589 589 = 26 := by decide +kernel
private theorem count_2 : blockCount 1178 589 = 42 := by decide +kernel
private theorem count_3 : blockCount 1767 589 = 52 := by decide +kernel
private theorem count_4 : blockCount 2356 589 = 61 := by decide +kernel
private theorem count_5 : blockCount 2945 589 = 69 := by decide +kernel
private theorem count_6 : blockCount 3534 589 = 66 := by decide +kernel
private theorem count_7 : blockCount 4123 589 = 69 := by decide +kernel
private theorem count_8 : blockCount 4712 589 = 61 := by decide +kernel
private theorem count_9 : blockCount 5301 589 = 52 := by decide +kernel
private theorem count_10 : blockCount 5890 589 = 42 := by decide +kernel
private theorem count_11 : blockCount 6479 589 = 26 := by decide +kernel
private theorem count_12 : blockCount 7068 589 = 9 := by decide +kernel

end

attribute [local irreducible] blockCount

private theorem join_count (start rest first last : Nat)
    (here : blockCount start 589 = first)
    (tail : blockCount (start + 589) rest = last) :
    blockCount start (589 + rest) = first + last := by
  rw [split_count, here, tail]

private theorem range_count (length : Nat) :
    (List.range length).countP slotHit = blockCount 0 length := by
  rw [List.range_eq_range']
  unfold blockCount
  rfl

private theorem count_from_11 : blockCount 6479 1178 = 35 :=
  join_count 6479 589 26 9 count_11 count_12
private theorem count_from_10 : blockCount 5890 1767 = 77 :=
  join_count 5890 1178 42 35 count_10 count_from_11
private theorem count_from_9 : blockCount 5301 2356 = 129 :=
  join_count 5301 1767 52 77 count_9 count_from_10
private theorem count_from_8 : blockCount 4712 2945 = 190 :=
  join_count 4712 2356 61 129 count_8 count_from_9
private theorem count_from_7 : blockCount 4123 3534 = 259 :=
  join_count 4123 2945 69 190 count_7 count_from_8
private theorem count_from_6 : blockCount 3534 4123 = 325 :=
  join_count 3534 3534 66 259 count_6 count_from_7
private theorem count_from_5 : blockCount 2945 4712 = 394 :=
  join_count 2945 4123 69 325 count_5 count_from_6
private theorem count_from_4 : blockCount 2356 5301 = 455 :=
  join_count 2356 4712 61 394 count_4 count_from_5
private theorem count_from_3 : blockCount 1767 5890 = 507 :=
  join_count 1767 5301 52 455 count_3 count_from_4
private theorem count_from_2 : blockCount 1178 6479 = 549 :=
  join_count 1178 5890 42 507 count_2 count_from_3
private theorem count_from_1 : blockCount 589 7068 = 575 :=
  join_count 589 6479 26 549 count_1 count_from_2
private theorem count_from_0 : blockCount 0 7657 = 584 :=
  join_count 0 7068 9 575 count_0 count_from_1

/-- Exactly 584 of the original 7,657 successive ranks are retained. -/
theorem slot_hit_count : (List.range 7657).countP slotHit = 584 :=
  (range_count 7657).trans count_from_0

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.slot_hit_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.slot_hit_count
