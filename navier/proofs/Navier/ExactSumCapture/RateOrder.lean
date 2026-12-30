import Navier.ExactSumCapture.RateTerms

/-! Sort three weighted terms by the position of their low bit.
Zero terms come last. Keep the sign of an all-negative-zero input
independent of this sorting step. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Rate Term)

namespace Stage

def unusedOrNegativeZero (x : Rate) : Bool :=
  decide (x.weight = 0#u32 ∨ x.digits = 9223372036854775808#u64)

def zeroSign (x y z : Rate) : Bool :=
  (x.weight != 0#u32 || y.weight != 0#u32 || z.weight != 0#u32) &&
    unusedOrNegativeZero x && unusedOrNegativeZero y && unusedOrNegativeZero z

private theorem one_sign (x : Rate) :
    kulisch.negative_or_unused x = ok (unusedOrNegativeZero x) := by
  have shift : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := by rfl
  by_cases h : x.weight = 0#u32 <;>
    simp [kulisch.negative_or_unused, unusedOrNegativeZero, h, shift, bind_tc_ok]

theorem zero_sign (x y z : Rate) : kulisch.zero_sign x y z = ok (zeroSign x y z) := by
  simp! only [kulisch.zero_sign, one_sign, zeroSign]
  cases x.weight != 0#u32 <;> cases y.weight != 0#u32 <;>
    simp! only [↓reduceIte, bind_tc_ok, Bool.false_eq_true, one_sign, Bool.true_or, Bool.false_or]
  all_goals
    cases unusedOrNegativeZero x <;> cases unusedOrNegativeZero y <;>
      cases z.weight != 0#u32 <;> rfl

theorem separated_spec {a b : Term} (ha : Bounded a) (hb : Bounded b) :
    kulisch.separated a b = ok (decide (320 < a.power.val - b.power.val)) := by
  have := ha.range
  have := hb.range
  obtain ⟨p, sub, diff⟩ := spec_imp_exists (I32.sub_spec
    (x := a.power) (y := b.power) (by scalar_tac) (by scalar_tac))
  simp only [kulisch.separated, sub, bind_tc_ok, ← diff]
  rfl

private theorem order (a b : Term) (ha : Bounded a) (hb : Bounded b) :
    ∃ hi lo, kulisch.order a b = ok (hi, lo) ∧ Bounded hi ∧ Bounded lo ∧
      hi.power.val = max a.power.val b.power.val ∧ lo.power.val = min a.power.val b.power.val ∧
      value hi + value lo = value a + value b := by
  unfold kulisch.order
  split
  · exact ⟨b, a, rfl, hb, ha, by scalar_tac, by scalar_tac, add_comm _ _⟩
  · exact ⟨a, b, rfl, ha, hb, by scalar_tac, by scalar_tac, rfl⟩

structure Sorted (a b c : Term) : Prop where
  first : Bounded a
  second : Bounded b
  third : Bounded c
  left : b.power.val ≤ a.power.val
  right : c.power.val ≤ b.power.val

theorem prepare (x y z : Rate) (hx : Normal x) (hy : Normal y) (hz : Normal z) :
    ∃ u v w h l j a b c,
      kulisch.weighted x = ok u ∧ kulisch.weighted y = ok v ∧
      kulisch.order u v = ok (h, l) ∧ kulisch.weighted z = ok w ∧
      kulisch.order l w = ok (j, c) ∧ kulisch.order h j = ok (a, b) ∧
      Sorted a b c ∧ value a + value b + value c = weighted x + weighted y + weighted z := by
  obtain ⟨u, one, hu, eu⟩ := spec_imp_exists (weighted_spec x hx)
  obtain ⟨v, two, hv, ev⟩ := spec_imp_exists (weighted_spec y hy)
  obtain ⟨w, three, hw, ew⟩ := spec_imp_exists (weighted_spec z hz)
  obtain ⟨h, l, first, hh, hl, high, low, e₁⟩ := order u v hu hv
  obtain ⟨j, c, second, hj, hc, mid, last, e₂⟩ := order l w hl hw
  obtain ⟨a, b, third, ha, hb, top, next, e₃⟩ := order h j hh hj
  refine ⟨u, v, w, h, l, j, a, b, c, one, two, first, three, second, third,
    ⟨ha, hb, hc, by omega, by omega⟩, ?_⟩
  rw [e₃, add_assoc, e₂, ← add_assoc, e₁, eu, ev, ew]

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.zero_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.zero_sign

/-- info: 'Navier.ExactSumCapture.Stage.separated_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.separated_spec

/-- info: 'Navier.ExactSumCapture.Stage.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.prepare

end
end Navier.ExactSumCapture
