import Navier.CyclicTail.PathGroups
import Mathlib.Tactic.IntervalCases

/-! Integer witness for the finite part of the signed square comparison. -/

namespace Navier.CyclicTail.Lattice.TwoHop

set_option autoImplicit false

/-- Nonunit weights of the cyclic orbits. Encoding in base ten is only
used inside cube five. A larger coordinate always makes the key ≥ 600. -/
private def orbitWeight : ℕ → ℕ
  | 300 => 31
  | 301 => 15
  | 302 => 15
  | 310 => 17
  | 311 => 20
  | 312 => 8
  | 320 => 19
  | 321 => 9
  | 322 => 7
  | 330 => 8
  | 331 => 9
  | 332 => 3
  | 333 => 2
  | 400 => 4
  | 401 => 6
  | 402 => 3
  | 403 => 3
  | 410 => 7
  | 411 => 4
  | 412 => 4
  | 413 => 2
  | 420 => 4
  | 421 => 5
  | 422 => 2
  | 423 => 2
  | 430 => 4
  | 431 => 2
  | 432 => 2
  | 520 => 2
  | _ => 1

private def key (k : Wave) : ℕ :=
  let x := (k 0).natAbs
  let y := (k 1).natAbs
  let z := (k 2).natAbs
  max (100*x+10*y+z) (max (100*y+10*z+x) (100*z+10*x+y))

def witness (k : Wave) := orbitWeight (key k)

theorem witness_pos (k : Wave) : 0 < witness k := by
  unfold witness orbitWeight
  split <;> decide

theorem witness_far (k : Wave) (hk : ∃ i, 5 < (k i).natAbs) : witness k = 1 := by
  have h : 600 ≤ key k := by
    obtain ⟨i, hi⟩ := hk
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      simp only [key] <;> omega
  unfold witness orbitWeight
  split <;> first | rfl | omega

theorem witness_rot (k l : Wave)
    (h : ∃ j : Fin 3, ∀ i : Fin 3, (k i).natAbs = (l (i + j)).natAbs) :
    witness k = witness l := by
  obtain ⟨j, hj⟩ := h
  apply congrArg orbitWeight
  unfold key
  rw [hj 0, hj 1, hj 2]
  fin_cases j <;> simp [Fin.reduceAdd, max_comm, max_left_comm]

private def line (x y : ℕ) : Bool :=
  (List.range (x+1)).all fun z => checkRow witness ![(x : ℤ), (y : ℤ), (z : ℤ)]

-- Separate kernel checks keep the live reduction cache bounded by one line.
set_option maxHeartbeats 3000000 in
private theorem lines (x y : ℕ) (hx : x < 8) (hy : y ≤ x) : line x y = true := by
  interval_cases x <;> interval_cases y <;> decide +kernel

theorem checked (x y z : ℕ) (hx : x < 8) (hy : y ≤ x) (hz : z ≤ x) :
    checkRow witness ![(x : ℤ), (y : ℤ), (z : ℤ)] = true :=
  List.all_eq_true.mp (lines x y hx hy) z (List.mem_range.mpr (Nat.lt_succ_of_le hz))

end Navier.CyclicTail.Lattice.TwoHop
