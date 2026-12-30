import Navier.StaggeredCapture.ConvectionRow

/-! Sourced scalar rows select the adjacent wall, then add directly or call the corner sum. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open DivergenceRow (plus)

namespace InjectionRow

variable {T : Type} (zero : T) (same : T → T → Bool)
  (add : T → T → T) (corner : T → T → T → T)
  (lo hi : T) (common : Bool)

def edge : Std.Array T 2#usize := ⟨[lo, hi], by rfl⟩

def byte : core.convert.From T U8 := ⟨fun n => if n = 0#u8 then ok zero else fail .panic⟩

def compareWords : core.cmp.PartialEq T T where
  eq x y := ok (same x y)

def callback (p : T × T × T) := ok (corner p.1 p.2.1 p.2.2)

def side (i last : ℕ) : T :=
  if i = 0 then lo else if i = last then hi else zero

theorem select (i last : Usize) :
    stencil.end_flux (byte zero) i last lo hi = ok (side zero lo hi i.val last.val) := by
  have z : i = 0#usize ↔ i.val = 0 := by scalar_tac
  have e : i = last ↔ i.val = last.val := by scalar_tac
  simp only [stencil.end_flux, side, byte, z, e]
  split_ifs <;> rfl

def lane (cell source s : T) :=
  if common then corner cell source s
  else if same s zero then add cell source else corner cell source s

variable [Inhabited T]

private theorem sweep (out source : Slice T) (last : Usize)
    (fits : out.val.length = source.val.length) :
    stencil.inject_row_loop (byte zero) (compareWords same) (plus add) (BuiltinFn _ _)
      ⟨0#usize, out.len⟩ out (edge lo hi) common (callback corner) source last ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = lane zero same add corner common out.val[i]! source.val[i]!
          (side zero lo hi i last.val) ⦄ := by
  unfold stencil.inject_row_loop
  refine RowUpdate.indexed _ (fun i x =>
    lane zero same add corner common x source.val[i]! (side zero lo hi i last.val)) out ?_ ?_
  · intro it next row call base inside
    let s := side zero lo hi it.start.val last.val
    let v := lane zero same add corner common row.val[it.start.val]! source.val[it.start.val]! s
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start v inside)
    have lower : Std.Array.index_usize (edge lo hi) 0#usize = ok lo := rfl
    have upper : Std.Array.index_usize (edge lo hi) 1#usize = ok hi := rfl
    have read := RowUpdate.read source it.start (base.trans_le fits.le)
    simp! only [stencil.inject_row_loop.body, call, bind_tc_ok, lower, upper, select,
      RowUpdate.read row _ inside, read]
    unfold v s at write
    cases common <;> cases eq : same (side zero lo hi it.start.val last.val) zero <;>
      simp! only [lane, eq, BuiltinFn, callback, compareWords, byte, plus, bind_tc_ok,
        Bool.false_eq_true, ↓reduceIte] at write ⊢ <;> simp only [write, bind_tc_ok]
  · intro it next row call
    simp! only [stencil.inject_row_loop.body, call, bind_tc_ok]

/-- The whole mutable row is updated, including the two distinct
ends. The aligned source slice can be longer than the row. -/
theorem map (copy : core.marker.Copy T) (out source : Slice T)
    (positive : 0 < out.val.length) (fits : out.val.length ≤ source.val.length) :
    stencil.inject_row copy (byte zero) (compareWords same) (plus add) (BuiltinFn _ _)
      out source (edge lo hi) common (callback corner) ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = lane zero same add corner common out.val[i]! source.val[i]!
          (side zero lo hi i (out.val.length - 1)) ⦄ := by
  obtain ⟨a, ra, av, al⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨out.len⟩ source fits)
  obtain ⟨last, sub, lastVal, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := out.len) (y := 1#usize) positive)
  change last.val = out.val.length - 1 at lastVal
  change a.val = source.val.slice 0 out.val.length at av
  change a.val.length = out.val.length at al
  obtain ⟨y, run, len, value⟩ := spec_imp_exists
    (sweep zero same add corner lo hi common out a last al.symm)
  simp only [stencil.inject_row, core.slice.index.Slice.index,
    ra, sub, bind_tc_ok, run, spec_ok]
  refine ⟨len, fun i hi => ?_⟩
  rw [value i hi, lastVal, av, List.getElem!_slice 0 _ i _ ⟨fits, by simpa using hi⟩, zero_add]

end InjectionRow

/-- info: 'Navier.StaggeredCapture.InjectionRow.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InjectionRow.select

/-- info: 'Navier.StaggeredCapture.InjectionRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InjectionRow.map

end
end Navier.StaggeredCapture
