import Navier.Analysis.ShearColumnPhaseBlocksHigh
import Navier.Analysis.ShearColumnPhaseBlocksMid
import Navier.Analysis.ShearColumnPhaseBlocksLeft

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false

def ticket : Trial → Ticket
  | .high => highTicket
  | .mid => midTicket
  | .left => leftTicket

variable (trial : Trial)

def witness := (ticket trial).read

private theorem checked (i : ℕ) (hi : i < 16) : matchesBlock trial (ticket trial) i = true := by
  cases trial
  · exact checked_high i hi
  · exact checked_mid i hi
  · exact checked_left i hi

theorem block_eq (i : ℕ) (hi : i < 16) (k : Term) : block trial i k = witness trial i k := by
  have mem : k ∈ terms := by cases k <;> decide
  have h := List.all_eq_true.mp (checked trial i hi) k mem
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold witness
  generalize block trial i k = x, (ticket trial).read i k = y at h ⊢
  cases x
  cases y
  simp_all only [and_assoc]

def result (k : Term) :=
  endCoeff (packed trial count) k + total (fun n => witness trial n k) 16 - penalty k

theorem cost_eq (k : Term) : cost trial k = result trial k := by
  have aux (n : ℕ) (hn : n ≤ 16) :
      total (fun i => block trial i k) n = total (fun i => witness trial i k) n := by
    induction n with
    | zero => rfl
    | succ i ih => rw [total, total, ih (by omega), block_eq trial i hn]
  rw [cost, result, aux 16 le_rfl]

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
