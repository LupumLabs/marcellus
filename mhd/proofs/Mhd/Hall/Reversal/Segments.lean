import Mhd.Hall.Reversal.Panel

/-! Split kernel reduction at panel boundaries. Adjacent batches share the
same integer cut and both complex traces. -/

namespace Mhd.HallReversal.Graded

open Profile

def initial (ts : List Trial) : Trace :=
  match ts with
  | [] => (0,0,0,0)
  | t :: _ => t.start

variable {c : Case} {second : Bool} {i j : ℕ} {left right last : Trace} {ts us : List Trial}

theorem closed (c : Case) (second : Bool) (z : Trace) :
    walk c second z (count c) z [] = true := by simp [walk, segment]

theorem prepend (seg : segment c second j right i left ts = true)
    (rest : walk c second last j right us = true) :
    walk c second last i left (ts ++ us) = true := by
  unfold walk at *
  induction ts generalizing i left with
  | nil =>
    simp only [segment, decide_eq_true_eq] at seg
    rw [seg.1, seg.2]
    exact rest
  | cons t ts ih =>
    rw [segment, Bool.and_eq_true] at seg
    rw [List.cons_append, segment, seg.1, ih seg.2, Bool.and_self]

theorem complete {budget : ℕ}
    (enough : decide (0 < ts.length ∧ ts.length ≤ 256 ∧
      1001 * massSum ts + 10010000 ≤ budget * 10000000000) = true)
    (h : walk c second (initial ts) 0 (initial ts) ts = true) :
    check c second budget ts = true := by
  cases ts with
  | nil => simp at enough
  | cons t ts =>
    simp only [decide_eq_true_eq, List.length_cons] at enough
    rw [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, enough.2.2⟩, h⟩

end Mhd.HallReversal.Graded
