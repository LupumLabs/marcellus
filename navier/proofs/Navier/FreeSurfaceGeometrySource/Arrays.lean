import Navier.FreeSurfaceGeometrySource.Arithmetic
import Navier.FreeSurface.PhaseSource

/-! Exact bounded reads of the fixed three-mode source arrays. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Arrays

open Navier.FreeSurface.PhaseSource (arrayWord)

def at3 {α : Type} (values : Array α 3#usize) (index : Fin 3) : α :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

theorem read3 {α : Type} (values : Array α 3#usize) (index : Usize)
    (inside : index.val < 3) :
    Array.index_usize values index = ok (at3 values ⟨index.val, inside⟩) := by
  obtain ⟨value, called, meaning⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  simpa only [meaning, at3] using called

theorem read0 {α : Type} (values : Array α 2#usize) :
    Array.index_usize values 0#usize = ok (arrayWord values 0) := by
  simpa using Navier.FreeSurface.PhaseSource.array_read values 0#usize (by decide)

theorem read1 {α : Type} (values : Array α 2#usize) :
    Array.index_usize values 1#usize = ok (arrayWord values 1) := by
  simpa using Navier.FreeSurface.PhaseSource.array_read values 1#usize (by decide)

theorem read3_0 {α : Type} (values : Array α 3#usize) :
    Array.index_usize values 0#usize = ok (at3 values 0) := by
  simpa using read3 values 0#usize (by decide)

theorem read3_1 {α : Type} (values : Array α 3#usize) :
    Array.index_usize values 1#usize = ok (at3 values 1) := by
  simpa using read3 values 1#usize (by decide)

theorem read3_2 {α : Type} (values : Array α 3#usize) :
    Array.index_usize values 2#usize = ok (at3 values 2) := by
  simpa using read3 values 2#usize (by decide)

@[simp] theorem make0 {α : Type} (first second : α) :
    arrayWord (Array.make 2#usize [first, second]) 0 = first := by
  simp [arrayWord, Array.make]

@[simp] theorem make1 {α : Type} (first second : α) :
    arrayWord (Array.make 2#usize [first, second]) 1 = second := by
  simp [arrayWord, Array.make]

theorem waves_nonnegative (index : Fin 3) :
    0 ≤ (arrayWord (at3 free_surface.response.WAVES index) 0).val ∧
      0 ≤ (arrayWord (at3 free_surface.response.WAVES index) 1).val := by
  have alternatives : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases alternatives with zero | one | two <;>
    simp [at3, free_surface.response.WAVES, arrayWord, Array.make, *]

#print axioms read3
#print axioms waves_nonnegative

end Navier.FreeSurfaceGeometrySource.Arrays
