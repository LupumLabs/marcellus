import Navier.FreeSurfaceGeometrySource.State

/-! Value meanings of the actual fixed 25-slot stack reads and updates. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Stack

open free_surface.geometry

def entry (values : Array search.Node 25#usize) (index : Fin 25) : search.Node :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

theorem read (values : Array search.Node 25#usize) (index : Usize) (inside : index.val < 25) :
    Array.index_usize values index = ok (entry values ⟨index.val, inside⟩) := by
  obtain ⟨value, called, meaning⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  simpa only [meaning, entry] using called

theorem read_value {values : Array search.Node 25#usize} {index : Usize} {returned : search.Node}
    (inside : index.val < 25) (called : Array.index_usize values index = ok returned) :
    returned = entry values ⟨index.val, inside⟩ := by
  have exactCall := read values index inside
  rw [called] at exactCall
  exact Result.ok.inj exactCall

theorem update_value {values returned : Array search.Node 25#usize} {index : Usize} {value : search.Node}
    (inside : index.val < 25) (called : Array.update values index value = ok returned) :
    returned = values.set index value := by
  have specification := Array.update_spec values index value (by simpa using inside)
  simpa only [called, spec_ok] using specification

theorem set_same (values : Array search.Node 25#usize) (index : Usize) (value : search.Node)
    (inside : index.val < 25) : entry (values.set index value) ⟨index.val, inside⟩ = value := by
  simp [entry]

theorem set_other (values : Array search.Node 25#usize) (index : Usize) (value : search.Node)
    (other : Fin 25) (different : other.val ≠ index.val) :
    entry (values.set index value) other = entry values other := by
  simp [entry, Ne.symm different]

theorem update_entry {values returned : Array search.Node 25#usize} {index : Usize} {value : search.Node}
    (inside : index.val < 25) (called : Array.update values index value = ok returned) (other : Fin 25) :
    entry returned other = if other.val = index.val then value else entry values other := by
  rw [update_value inside called]
  by_cases equal : other.val = index.val
  · have same : other = (⟨index.val, inside⟩ : Fin 25) := Fin.ext equal
    rw [same, if_pos rfl]
    exact set_same values index value inside
  · rw [if_neg equal]
    exact set_other values index value other equal

#print axioms update_entry
#print axioms read_value
#print axioms update_value
#print axioms set_same
#print axioms set_other

end Navier.FreeSurfaceGeometrySource.Stack
