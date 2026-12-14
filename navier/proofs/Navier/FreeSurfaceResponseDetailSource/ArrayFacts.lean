import Navier.FreeSurfaceResponseDetailSource.Funs

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.ArrayFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def entry {T : Type} {size : Usize} (values : Array T size) (index : Fin size.val) : T :=
  values.val[index.val]'(by simpa only [values.property] using index.isLt)

theorem entry_call {T : Type} {size : Usize} (values : Array T size)
    (index : Usize) (inside : index.val < size.val) :
    Array.index_usize values index = ok (entry values ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa only [Array.length, values.property] using inside))
  have exact_read : read = entry values ⟨index.val, inside⟩ := same
  simpa only [exact_read] using called

theorem update_call {T : Type} {size : Usize} (values : Array T size)
    (index : Usize) (inside : index.val < size.val) (value : T) :
    Array.update values index value = ok (values.set index value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists
    (Array.update_spec values index value (by simpa only [Array.length, values.property] using inside))
  simpa only [same] using called

@[simp] theorem entry_set {T : Type} {size : Usize} (values : Array T size)
    (index : Usize) (value : T) (query : Fin size.val) :
    entry (values.set index value) query =
      if query.val = index.val then value else entry values query := by
  simp only [entry, Array.set_val_eq, List.getElem_set, eq_comm]

@[simp] theorem entry_repeat {T : Type} (size : Usize) (value : T) (query : Fin size.val) :
    entry (Array.repeat size value) query = value := by
  simp [entry]

theorem array_ext {T : Type} {size : Usize} {left right : Array T size}
    (same : ∀ index : Fin size.val, entry left index = entry right index) : left = right := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [left.property, right.property]
  · intro index hl hr
    exact same ⟨index, by simpa [left.property] using hl⟩

def small (value : ℕ) (bounded : value ≤ 8) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

@[simp] theorem small_val (value : ℕ) (bounded : value ≤ 8) : (small value bounded).val = value := rfl

theorem add_one (index : Usize) (inside : index.val < 8) :
    index + 1#usize = ok (small (index.val + 1) (by omega)) := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have same : next = small (index.val + 1) (by omega) := UScalar.eq_imp _ _ value
  simpa only [same] using called

end Navier.FreeSurfaceResponseDetailSource.ArrayFacts
