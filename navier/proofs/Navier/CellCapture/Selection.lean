import Navier.CellCapture.Funs

/-! A row stores its lower faces. Only the upper side of the last
cell needs a boundary rule. No read at the row length is required. -/

namespace Navier.CellCapture

open Aeneas Aeneas.Std Result WP NavierCellCapture

set_option autoImplicit false

def edge {T : Type} (n : ℕ) (periodic : Bool) (wall : T) (u : ℕ → T) (i : ℕ) : T :=
  if i < n then u i else if periodic then u 0 else wall

theorem faces_spec {T R : Type} (reader : core.ops.function.Fn R Usize T)
    (r : R) (i n : Usize) (periodic : Bool) (wall : T) (u : ℕ → T)
    (valid : i.val < n.val)
    (read : ∀ j : Usize, j.val < n.val → reader.call r j = ok (u j.val)) :
    pair.faces reader i n periodic wall r =
      ok (Std.Array.make 2#usize [u i.val, edge n.val periodic wall u (i.val + 1)]) := by
  obtain ⟨j, add, eq⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have succ : j.val = i.val + 1 := by scalar_tac
  simp only [pair.faces, read i valid, add, bind_tc_ok]
  by_cases inside : j < n
  · have h : j.val < n.val := by scalar_tac
    rw [if_pos inside]
    simp only [read j h, bind_tc_ok, edge, if_pos (show i.val + 1 < n.val by omega), succ]
  · have last : ¬ i.val + 1 < n.val := by scalar_tac
    rw [if_neg inside]
    cases periodic <;> simp [edge, last, read 0#usize (by scalar_tac)]

/-- info: 'Navier.CellCapture.faces_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faces_spec

end Navier.CellCapture
