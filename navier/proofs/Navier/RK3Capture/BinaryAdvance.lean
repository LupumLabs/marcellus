import Navier.RK3Capture.Shares

/-! Finite-word interpretation of the extracted Stage::advance. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op cost addCost)

namespace Binary64

def cp : core.marker.Copy U64 := ⟨{ clone := ok }⟩
def byte : core.convert.From U64 U8 := ⟨fun i => ok (fromByte i)⟩
def add : core.ops.arith.Add U64 U64 U64 := ⟨fun x y => ok (Op.add.word x y)⟩
def sub : core.ops.arith.Sub U64 U64 U64 := ⟨fun x y => ok (Op.sub.word x y)⟩
def mul : core.ops.arith.Mul U64 U64 U64 := ⟨fun x y => ok (Op.mul.word x y)⟩
def div : core.ops.arith.Div U64 U64 U64 := ⟨fun x y => ok (Op.div.word x y)⟩

variable (s : Stage) (base current dt rate : U64)

def delta := Op.sub.word current base

def kick := Op.mul.word dt rate

def change := Op.add.word (delta base current) (kick dt rate)

def scaled := Op.mul.word (coefficient s) (change base current dt rate)

def increment : U64 :=
  match s with
  | .First => kick dt rate
  | .Second | .Third => scaled s base current dt rate

def lane := Op.add.word base (increment s base current dt rate)

theorem advance_word :
    Stage.advance cp byte add sub mul div s base current dt rate =
      ok (lane s base current dt rate) := by cases s <;> rfl

/-- The initial scratch value can be stale, even nonfinite. -/
theorem overwrite (other : U64) :
    lane .First base current dt rate = lane .First base other dt rate := rfl

/-- The multiplication of the share is separate from the addition
to the base. Only the last stage pays for rounding the share itself. -/
def scaledCost : ℝ :=
  let d := realValue (delta base current)
  let k := realValue (kick dt rate)
  let x := realValue (change base current dt rate)
  cost (realValue (coefficient s) * x) + (shortfall s * |x| +
    share s * (addCost d k + (cost (realValue current - realValue base) +
      cost (realValue dt * realValue rate))))

def allowance : ℝ :=
  addCost (realValue base) (realValue (increment s base current dt rate)) +
    match s with
    | .First => cost (realValue dt * realValue rate)
    | .Second | .Third => scaledCost s base current dt rate

variable {s base current dt rate}

theorem inputs (finite : exponent (lane s base current dt rate) < 2047) :
    exponent base < 2047 ∧ exponent dt < 2047 ∧ exponent rate < 2047 ∧
    (s = .First ∨ exponent current < 2047) := by
  obtain ⟨b, inc⟩ := Op.operands finite
  refine ⟨b, ?_⟩
  cases s with
  | First =>
    obtain ⟨t, r⟩ := Op.operands (show exponent (Op.mul.word dt rate) < 2047 from inc)
    exact ⟨t, r, Or.inl rfl⟩
  | Second | Third =>
    simp only [increment, scaled, change, delta, kick] at inc
    obtain ⟨d, k⟩ := Op.operands (Op.operands inc).2
    exact ⟨(Op.operands k).1, (Op.operands k).2, Or.inr (Op.operands d).1⟩

private theorem change_error (finite : exponent (change base current dt rate) < 2047) :
    |realValue (change base current dt rate) -
      (realValue current - realValue base + realValue dt * realValue rate)| ≤
        addCost (realValue (delta base current)) (realValue (kick dt rate)) +
          (cost (realValue current - realValue base) + cost (realValue dt * realValue rate)) := by
  obtain ⟨d, k⟩ := Op.operands finite
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (Op.add_error finite)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (Op.error d) (Op.error k))

private theorem scaled_error (finite : exponent (scaled s base current dt rate) < 2047) :
    |realValue (scaled s base current dt rate) -
      share s * (realValue current - realValue base + realValue dt * realValue rate)| ≤
        scaledCost s base current dt rate := by
  have ch := change_error (Op.operands finite).2
  have pos : 0 ≤ shortfall s := by cases s <;> norm_num [shortfall]
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (Op.error finite)
  rw [Op.exact, Op.eval, (coefficient_exact s).2,
    show ∀ a b x y : ℝ, (a - b) * x - a * y = -(b * x) + a * (x - y) by intros; ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg pos, abs_of_pos (share_pos s)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ch (share_pos s).le)

/-- A finite output controls every contributing instruction. The
comparison uses the exact update at the same stored inputs. -/
theorem error (finite : exponent (lane s base current dt rate) < 2047) :
    |realValue (lane s base current dt rate) -
      advance s (realValue base) (realValue current) (realValue dt) (realValue rate)| ≤
        allowance s base current dt rate := by
  have inc := (Op.operands finite).2
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (Op.add_error finite)
  cases s <;> rw [advance, add_sub_add_left_eq_sub]
  · exact Op.error inc
  · exact scaled_error (s := .Second) (current := current) (dt := dt) (rate := rate) inc
  · exact scaled_error (s := .Third) (current := current) (dt := dt) (rate := rate) inc

theorem observed {word : U64} (run : Stage.advance cp byte add sub mul div s
    base current dt rate = ok word) (finite : exponent word < 2047) :
    |realValue word -
      advance s (realValue base) (realValue current) (realValue dt) (realValue rate)| ≤
        allowance s base current dt rate := by
  rw [advance_word, Result.ok.injEq] at run
  subst word
  exact error finite

end Binary64

/-- info: 'Navier.RK3Capture.Binary64.advance_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.advance_word

/-- info: 'Navier.RK3Capture.Binary64.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.inputs

/-- info: 'Navier.RK3Capture.Binary64.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.error

/-- info: 'Navier.RK3Capture.Binary64.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.observed

end
end Navier.RK3Capture
