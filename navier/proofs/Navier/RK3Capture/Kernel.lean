import Navier.RowUpdate
import Navier.RK3Capture.Funs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! The same RK3 arithmetic advances scalar and velocity rows on either
execution path. The row invariant applies to the real and
binary64 instantiations of the extracted arithmetic traits. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3

set_option autoImplicit false
noncomputable section

def cp : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
def byte : core.convert.From ℝ U8 := ⟨fun i => ok (i.val : ℝ)⟩
def add : core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (x + y)⟩
def sub : core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun x y => ok (x - y)⟩
def mul : core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (x * y)⟩
def div : core.ops.arith.Div ℝ ℝ ℝ := ⟨fun x y => ok (x / y)⟩

theorem schedule :
    Stage.ORDER.val = [Stage.First, Stage.Second, Stage.Third] ∧
    Stage.weight .First = ok 1#u32 ∧ Stage.weight .Second = ok 1#u32 ∧
    Stage.weight .Third = ok 4#u32 ∧ Stage.DIVISOR = ok 6#u32 := by
  unfold Stage.ORDER Stage.DIVISOR
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def advance (s : Stage) (base current dt rate : ℝ) : ℝ :=
  match s with
  | .First => base + dt * rate
  | .Second => base + (1/4) * (current - base + dt * rate)
  | .Third => base + (2/3) * (current - base + dt * rate)

theorem advance_spec (s : Stage) (base current dt rate : ℝ) :
    Stage.advance cp byte add sub mul div s base current dt rate =
      ok (advance s base current dt rate) := by
  cases s with
  | First => rfl
  | Second =>
    change ok (base + (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (current - base + dt * rate)) = _
    simp only [Nat.cast_one, Nat.cast_ofNat, advance]
  | Third =>
    change ok (base + (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * (current - base + dt * rate)) = _
    simp only [Nat.cast_ofNat, advance]

namespace Row

variable {T : Type} [Inhabited T]

variable (copy : core.marker.Copy T) (fromByte : core.convert.From T U8)
  (plus : core.ops.arith.Add T T T) (minus : core.ops.arith.Sub T T T)
  (times : core.ops.arith.Mul T T T) (divide : core.ops.arith.Div T T T)
  (s : Stage) (dt : T) (lane : T → T → T → T)
  (law : ∀ b u r, Stage.advance copy fromByte plus minus times divide s b u dt r = ok (lane b u r))

include law

/-- The extracted row update is total for covering inputs, including the
longer suffix used for the committed scalar and the empty row. -/
theorem map (current base rate : Slice T)
    (covers : current.val.length ≤ base.val.length)
    (rates : current.val.length ≤ rate.val.length) :
    Stage.update copy fromByte plus minus times divide s dt current base rate ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = lane base.val[i]! current.val[i]! rate.val[i]! ⦄ := by
  refine RowUpdate.map (Stage.update_loop.body copy fromByte plus minus times divide s dt)
    lane ?_ ?_ current base rate covers rates
  · intro b r it next row call hb hi hr
    let val := lane b.val[it.start.val]! row.val[it.start.val]! r.val[it.start.val]!
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start val hi)
    unfold val at write
    simp! only [Stage.update_loop.body, call, RowUpdate.read b it.start hb,
      RowUpdate.read row it.start hi, RowUpdate.read r it.start hr, law, write, bind_tc_ok]
  · intro b r it next row call
    simp! only [Stage.update_loop.body, call, bind_tc_ok]

end Row

theorem update_spec (s : Stage) (dt : ℝ) (current base rate : Slice ℝ)
    (covers : current.val.length ≤ base.val.length)
    (rates : current.val.length ≤ rate.val.length) :
    Stage.update cp byte add sub mul div s dt current base rate ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = advance s base.val[i]! current.val[i]! dt rate.val[i]! ⦄ :=
  Row.map cp byte add sub mul div s dt _ (fun b u r => advance_spec s b u dt r)
    current base rate covers rates

end
/-- info: 'Navier.RK3Capture.Row.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.map

/-- info: 'Navier.RK3Capture.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule

/-- info: 'Navier.RK3Capture.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms update_spec

end Navier.RK3Capture
