import Navier.StaggeredCapture.DivergenceRow

/-! The captured additive row, with seven possibly overlapping read slices. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open DivergenceRow (plus)
open GradientRow (minus times)

namespace ConvectionRow

/-- Three samples of the transported field and the two carriers
at each end of the control volume. Slices may coincide. -/
structure Samples (T : Type) where
  down : T
  own : T
  up : T
  lo₀ : T
  lo₁ : T
  hi₀ : T
  hi₁ : T

variable {T : Type}

def Samples.map {U : Type} (f : T → U) (s : Samples T) : Samples U :=
  ⟨f s.down, f s.own, f s.up, f s.lo₀, f s.lo₁, f s.hi₀, f s.hi₁⟩

abbrev Inputs (T : Type) := Std.Array T 3#usize × Std.Array T 2#usize × Std.Array T 2#usize

def Samples.arrays (s : Samples T) : Inputs T :=
  (⟨[s.down, s.own, s.up], by rfl⟩, ⟨[s.lo₀, s.lo₁], by rfl⟩, ⟨[s.hi₀, s.hi₁], by rfl⟩)

variable (rows : Samples (Slice T))

def read (x : Usize) : Result (Inputs T) := do
  let d ← Slice.index_usize rows.down x
  let u ← Slice.index_usize rows.own x
  let h ← Slice.index_usize rows.up x
  let a ← Slice.index_usize rows.lo₀ x
  let b ← Slice.index_usize rows.lo₁ x
  let c ← Slice.index_usize rows.hi₀ x
  let e ← Slice.index_usize rows.hi₁ x
  ok (Samples.arrays ⟨d, u, h, a, b, c, e⟩)

def covers (n : ℕ) : Prop :=
  n ≤ rows.down.val.length ∧ n ≤ rows.own.val.length ∧ n ≤ rows.up.val.length ∧
  n ≤ rows.lo₀.val.length ∧ n ≤ rows.lo₁.val.length ∧
  n ≤ rows.hi₀.val.length ∧ n ≤ rows.hi₁.val.length

def access (T : Type) := BuiltinFn Usize (Inputs T)

variable (copy : core.marker.Copy T) (add sub mul : T → T → T) (quarter : T)

def term (s : Samples T) :=
  mul quarter (sub (mul (add s.lo₀ s.lo₁) (add s.down s.own))
    (mul (add s.hi₀ s.hi₁) (add s.own s.up)))

theorem term_eq (s : Samples T) :
    stencil.convection copy (plus add) (minus sub) (times mul)
      s.arrays.1 s.arrays.2.1 s.arrays.2.2 quarter = ok (term add sub mul quarter s) := by
  rfl

variable [Inhabited T]

def sample (i : ℕ) := rows.map (fun row => row.val[i]!)

theorem read_at (x : Usize) {n : ℕ} (room : covers rows n) (inside : x.val < n) :
    read rows x = ok (sample rows x.val).arrays := by
  obtain ⟨d, u, h, a, b, c, e⟩ := room
  simp only [read, RowUpdate.read _ x (inside.trans_le d), RowUpdate.read _ x (inside.trans_le u),
    RowUpdate.read _ x (inside.trans_le h), RowUpdate.read _ x (inside.trans_le a),
    RowUpdate.read _ x (inside.trans_le b), RowUpdate.read _ x (inside.trans_le c),
    RowUpdate.read _ x (inside.trans_le e), bind_tc_ok, sample, Samples.map]

theorem map (out : Slice T) (room : covers rows out.val.length) :
    stencil.convection_row copy (plus add) (minus sub) (times mul)
      (access T) out quarter (read rows) ⦃ y =>
        y.val.length = out.val.length ∧ ∀ i < out.val.length,
          y.val[i]! = add out.val[i]! (term add sub mul quarter (sample rows i)) ⦄ := by
  unfold stencil.convection_row stencil.convection_row_loop
  refine RowUpdate.indexed _ (fun i y => add y (term add sub mul quarter (sample rows i))) out ?_ ?_
  · intro it next row call base inside
    let v := add row.val[it.start.val]! (term add sub mul quarter (sample rows it.start.val))
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start v inside)
    unfold v at write
    simp! only [stencil.convection_row_loop.body, call, bind_tc_ok, access, BuiltinFn,
      read_at rows _ room base, RowUpdate.read row _ inside, term_eq]
    simp only [plus, bind_tc_ok, write]
  · intro it next row call
    simp! only [stencil.convection_row_loop.body, call, bind_tc_ok]

end ConvectionRow

/-- info: 'Navier.StaggeredCapture.ConvectionRow.term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConvectionRow.term_eq

/-- info: 'Navier.StaggeredCapture.ConvectionRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConvectionRow.map

end
end Navier.StaggeredCapture
