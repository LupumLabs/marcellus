import Mhd.Certificates.Coverage.Bisection

/-! Signed products, directed rounding and the distinction between failure
to cover and a negative answer. -/

namespace Mhd.Certificates.IntervalTests

open Subdivision

example : (Band.mk (-3) 2 4).mul ⟨-2,5,3⟩ = ⟨-15,10,12⟩ := by rfl
example : (Band.mk (-5) (-1) 3).outward 2 = ⟨-4,0,2⟩ := by rfl
example : (Band.mk (-6) 3 3).outward 2 = ⟨-4,2,2⟩ := by rfl
example : (Band.mk (-1) 1 3).outward 2 = ⟨-1,1,2⟩ := by rfl

example : (Band.mk (-1) 1 2).inside ⟨-3,3,6⟩ = true := by decide
example : (Band.mk (-1) 1 2).inside ⟨-2,3,6⟩ = false := by decide
example : (Band.mk (-2) 2 40).small 20 = true := by decide
example : (Band.mk (-2) 2 39).small 20 = false := by decide
example : (Band.mk 0 0 0).inside (.pt 0) = false := by decide
example : (Band.mk 1 (-1) 1).small 1 = false := by decide
example : (Band.pt 0).small 0 = false := by decide

private def positive (a : Band) : Bool := decide (0 < ((a.mul a).add (.pt 1)).lo)
private def unit : Band := ⟨-1,1,1⟩

example : replay positive 1 ⟨0,1,0⟩ .leaf = .rejected := by decide
example : replay positive 1 ⟨1,0,1⟩ .leaf = .rejected := by decide
example : replay positive 1 unit .leaf = .inconclusive := by decide
example : replay positive 0 unit (.split .leaf .leaf) = .inconclusive := by decide
example : replay positive 1 unit (.split .leaf (.split .leaf .leaf)) = .inconclusive := by decide
example : replay (fun a => decide (a.hi ≤ 0)) 1 unit (.split .leaf .leaf) = .inconclusive := by decide

theorem split_positive {x : ℝ} (hx : unit.Holds x) : 0 < x*x+1 := by
  apply sound (P := fun y => 0 < y*y+1) (test := positive) (tree := .split .leaf .leaf)
    (depth := 1) _ (by decide +kernel) hx
  intro a y hy h
  have hp := (hy.mul hy).add Band.one
  have hl : 0 < ((a.mul a).add (.pt 1)).lo := of_decide_eq_true h
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast hl) hp.pos) hp.bounds.lo

/-- info: 'Mhd.Certificates.IntervalTests.split_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.IntervalTests.split_positive

end Mhd.Certificates.IntervalTests
