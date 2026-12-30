import Navier.ExactSumCapture.Precision

/-! An opposing distant tail lowers the integer part by one, even
when that borrow propagates through the entire quotient workspace. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix prefix_bound)
open Navier.ExactRoundCapture (magnitude)

namespace Report

def unitWord := Array.to_slice (Array.make 1#usize [1#u64])

theorem borrow_one (xs : Words) (live : 0 < magnitude xs) :
    ∃ c ys, kulisch.accumulate xs unitWord 0#u64 true = ok (c, ys) ∧
      ys.val.length = xs.val.length ∧ magnitude ys + 1 = magnitude xs := by
  have len : unitWord.val.length ≤ xs.val.length := by
    change 1 ≤ _
    by_contra! empty
    simp [magnitude, show xs.val.length = 0 by omega, Navier.UnitSignCapture.value_zero] at live
  have low := extend_value unitWord 0#u64 (Or.inl rfl) len
  have digit : lowWords unitWord 0#u64 xs.val.length = 1 := by
    have one : signed unitWord 0#u64 = 1 := by decide
    simpa [one, sign] using low
  obtain ⟨⟨c, ys⟩, call, size, eq⟩ := spec_imp_exists
    (accumulate_spec xs unitWord 0#u64 true)
  refine ⟨c, ys, call, size, ?_⟩
  change ys.val.length = xs.val.length at size
  have upper : (magnitude ys : ℤ) < base ^ xs.val.length := by
    rw [← size]
    exact_mod_cast prefix_bound ys.val ys.val.length
  change (magnitude ys : ℤ) + direction true * c.toNat * base ^ xs.val.length =
      (magnitude xs : ℤ) + direction true * lowWords unitWord 0#u64 xs.val.length at eq
  rw [digit] at eq
  cases c <;> simp [direction] at eq upper <;> omega

def opposes (tail : I8) (neg : Bool) : Prop :=
  tail ≠ 0#i8 ∧ decide (tail < 0#i8) ≠ neg

def adjust (xs : Words) (t : I8) (neg : Bool) : Result Words :=
  if t != 0#i8 then
    if (t < 0#i8) != neg then do
      let s ← lift unitWord
      let (_, ys) ← kulisch.accumulate xs s 0#u64 true
      ok ys
    else ok xs
  else ok xs

/-- A fractional amount measured in units of the low limb.
The sign is relative to the retained magnitude. -/
structure Perturbation (t : I8) (neg : Bool) (x : ℝ) : Prop where
  small : |x| < 1
  absent : t = 0#i8 ↔ x = 0
  down : opposes t neg ↔ x < 0

theorem adjust_spec (xs : Words) (t : I8) (neg : Bool) (x : ℝ)
    (live : 2^128 ≤ magnitude xs) (pert : Perturbation t neg x) :
    ∃ ys u, adjust xs t neg = ok ys ∧ ys.val.length = xs.val.length ∧
      2^128 - 1 ≤ magnitude ys ∧ (0 : ℝ) ≤ u ∧ u < 1 ∧
      (t ≠ 0#i8 ↔ 0 < u) ∧ ↑(magnitude ys) + u = ↑(magnitude xs) + x := by
  obtain ⟨small, absent, down⟩ := pert
  obtain ⟨lo, hi⟩ := abs_lt.mp small
  by_cases lower : opposes t neg
  · have below := down.mp lower
    obtain ⟨nonzero, opposite⟩ := lower
    obtain ⟨c, ys, run, length, eq⟩ := borrow_one xs (by omega)
    have step : (magnitude ys : ℝ) + 1 = magnitude xs := by exact_mod_cast eq
    refine ⟨ys, 1 + x, ?_, length, by omega, by linarith, by linarith,
      iff_of_true nonzero (by linarith), by rw [← add_assoc, step]⟩
    simp! only [adjust, bne_iff_ne, if_pos nonzero, if_pos opposite, lift, run, bind_tc_ok]
  · have pos : 0 ≤ x := le_of_not_gt (mt down.mpr lower)
    refine ⟨xs, x, ?_, rfl, by omega, pos, hi, (not_congr absent).trans ?_, rfl⟩
    · simp only [adjust, bne_iff_ne]
      split
      · rename_i nz
        rw [if_neg (fun opposite => lower ⟨nz, opposite⟩)]
      · rfl
    · exact ⟨fun ne => pos.lt_of_ne (Ne.symm ne), ne_of_gt⟩

end Report

/-- info: 'Navier.ExactSumCapture.Report.borrow_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.borrow_one

/-- info: 'Navier.ExactSumCapture.Report.adjust_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.adjust_spec

end
end Navier.ExactSumCapture
