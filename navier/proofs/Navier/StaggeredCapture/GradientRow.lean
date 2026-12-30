import Navier.RowUpdate
import Navier.StaggeredCapture.Row

/-! The pressure gradient reads two covering slices for each moving row. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace GradientRow

variable {T : Type} [Inhabited T]

def minus (sub : T → T → T) : core.ops.arith.Sub T T T := ⟨fun x y => ok (sub x y)⟩
def times (mul : T → T → T) : core.ops.arith.Mul T T T := ⟨fun x y => ok (mul x y)⟩

variable (copy : core.marker.Copy T) (sub mul : T → T → T) (g : T)

/-- The order of arguments matches the left, writable and right slices. -/
def lane (lo u hi : T) := sub u (mul g (sub hi lo))

theorem map (below own out : Slice T)
    (left : out.val.length ≤ below.val.length)
    (right : out.val.length ≤ own.val.length) :
    stencil.subtract_row copy (minus sub) (times mul) g below own out ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = lane sub mul g below.val[i]! out.val[i]! own.val[i]! ⦄ := by
  refine RowUpdate.map (stencil.subtract_row_loop.body (minus sub) (times mul) g)
    (lane sub mul g) ?_ ?_ out below own left right
  · intro a b it next row call ha hi hb
    let v := lane sub mul g a.val[it.start.val]! row.val[it.start.val]! b.val[it.start.val]!
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start v hi)
    unfold v lane at write
    simp! only [stencil.subtract_row_loop.body, call, RowUpdate.read row it.start hi,
      RowUpdate.read a it.start ha, RowUpdate.read b it.start hb, stencil.difference,
      minus, times, write, bind_tc_ok, lane]
  · intro a b it next row call
    simp! only [stencil.subtract_row_loop.body, call, bind_tc_ok]

theorem exact_row (factor : ℝ) (below own out : Slice ℝ)
    (left : out.val.length ≤ below.val.length)
    (right : out.val.length ≤ own.val.length) :
    stencil.subtract_row copyReal subReal mulReal factor below own out ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = out.val[i]! - difference factor below.val[i]! own.val[i]! ⦄ :=
  map copyReal (· - ·) (· * ·) factor below own out left right

end GradientRow

/-- info: 'Navier.StaggeredCapture.GradientRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GradientRow.map

/-- info: 'Navier.StaggeredCapture.GradientRow.exact_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GradientRow.exact_row

end
end Navier.StaggeredCapture
