import Navier.StaggeredCapture.DivergenceRow

/-! The captured diffusion fold followed by one additive write per position. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open DivergenceRow
open GradientRow (minus times)

namespace ViscosityRow

variable {T : Type} {d : Usize} (copy : core.marker.Copy T)
  (add sub mul : T → T → T) (zero : T)

def term (rate down u up : T) := mul rate (add (sub up u) (sub down u))

theorem term_eq (rate down u up : T) :
    stencil.diffusion copy (plus add) (minus sub) (times mul) rate
      (Std.Array.make 3#usize [down, u, up]) = ok (term add sub mul rate down u up) := by
  rfl

variable [Inhabited T] (own : Slice T) (rates : Std.Array T d) (lo hi : Rows T d)

def direction (x a : ℕ) :=
  term add sub mul rates.val[a]! (face lo x a) own.val[x]! (face hi x a)

def lane (x : ℕ) := partialSum add zero (direction add sub mul own rates lo hi x) d.val

theorem axes (x : Usize) (inside : x.val < own.val.length)
    (left : covers lo (x.val + 1)) (right : covers hi (x.val + 1)) :
    stencil.viscosity_row_loop0_loop0 copy (plus add) (minus sub) (times mul)
      (access T) ⟨0#usize, d⟩ own rates (read lo hi) x zero
        ⦃ y => y = lane add sub mul zero own rates lo hi x.val ⦄ := by
  unfold stencil.viscosity_row_loop0_loop0 lane
  apply accumulate add zero
  · intro it next sum call ha
    simp! only [stencil.viscosity_row_loop0_loop0.body, call, bind_tc_ok, access,
      BuiltinFn, read_pair lo hi _ x ha left right, DivergenceRow.index rates _ ha,
      RowUpdate.read own x inside, term_eq, direction]
    rfl
  · intro it next sum call
    simp! only [stencil.viscosity_row_loop0_loop0.body, call, bind_tc_ok]

/-- The running push already includes all convection terms. The
directional diffusion sum is added to it only once. -/
theorem map (byte : core.convert.From T U8) (init : byte.«from» 0#u8 = ok zero)
    (out : Slice T) (center : out.val.length ≤ own.val.length)
    (left : covers lo out.val.length) (right : covers hi out.val.length) :
    stencil.viscosity_row copy byte (plus add) (minus sub) (times mul)
      (access T) out own rates (read lo hi) ⦃ y =>
        y.val.length = out.val.length ∧ ∀ i < out.val.length,
          y.val[i]! = add out.val[i]! (lane add sub mul zero own rates lo hi i) ⦄ := by
  unfold stencil.viscosity_row stencil.viscosity_row_loop0
  refine RowUpdate.indexed _
    (fun i y => add y (lane add sub mul zero own rates lo hi i)) out ?_ ?_
  · intro it next row call base inside
    obtain ⟨_, sum, rfl⟩ := spec_imp_exists (axes copy add sub mul zero own rates lo hi
      it.start (base.trans_le center) (fun a ha => le_trans base (left a ha))
      (fun a ha => le_trans base (right a ha)))
    let v := add row.val[it.start.val]! (lane add sub mul zero own rates lo hi it.start.val)
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start v inside)
    unfold v at write
    simp! only [stencil.viscosity_row_loop0.body, call, bind_tc_ok, init, sum,
      RowUpdate.read row _ inside]
    simp only [plus, bind_tc_ok, write]
  · intro it next row call
    simp! only [stencil.viscosity_row_loop0.body, call, bind_tc_ok]

end ViscosityRow

/-- info: 'Navier.StaggeredCapture.ViscosityRow.term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ViscosityRow.term_eq

/-- info: 'Navier.StaggeredCapture.ViscosityRow.axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ViscosityRow.axes

/-- info: 'Navier.StaggeredCapture.ViscosityRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ViscosityRow.map

end
end Navier.StaggeredCapture
