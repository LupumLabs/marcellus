import Navier.LayoutCapture.Digits

/-! Invert a component address with the extracted stride and coordinate calls. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP NavierLayoutCapture geometry

set_option autoImplicit false

variable {d : Usize} {c x : Axes d}

theorem accepted (limit : Usize) (fits : geometry.fits c.to_slice limit = ok true) :
    volume c.val ≤ Usize.max := by
  have checked := fits_spec c.to_slice limit
  rw [fits, spec_ok] at checked
  exact (checked.mp rfl).trans (room limit)

theorem checked_index (valid : geometry.contains c x = ok true) : Inside c x := by
  have check := contains_spec c x
  rw [valid, spec_ok] at check
  exact check.mp rfl

theorem coordinate_spec (admitted : volume c.val ≤ Usize.max)
    {a s n : Usize} {i : ℕ} (live : i < d.val) (data : Data c 1 a.val)
    (stride : s.val = suffix c (i+1)) (extent : n.val = digit c i) :
    coordinate a s n ⦃ y => y.val = digit (inverse data) i ⦄ := by
  have pos : 0 < s.val := stride.symm ▸ volume_pos _
  have width := (width_le c live).trans admitted
  rw [← extent] at width
  obtain ⟨q, divide, eq⟩ := spec_imp_exists (Usize.div_spec a (y := s) pos.ne')
  obtain ⟨w, add, ew⟩ := spec_imp_exists (Usize.add_spec (x := n) (y := 2#usize) width)
  change w.val = n.val + 2 at ew
  obtain ⟨r, rem, er⟩ := spec_imp_exists (Usize.rem_spec q (y := w) (by omega))
  have value : r.val = extract c 1 a.val i := by
    rw [er, eq, stride, ew, extent, extract, padded_places, radix]
  have low : 1 ≤ r.val := value.symm ▸ (data.2 i live).1
  obtain ⟨v, sub, hv, _⟩ := spec_imp_exists (Usize.sub_spec (x := r) (y := 1#usize) low)
  simp only [coordinate, divide, add, rem, sub, bind_tc_ok, spec_ok]
  rw [inverse_digit data _ live, hv, value]
  rfl

def axisIndex (c : Axes d) (a i : Usize) : Result Usize := do
  let first ← i + 1#usize
  let stride ← geometry.span c first
  let n ← Std.Array.index_usize c i
  geometry.coordinate a stride n

theorem round_trip (limit : Usize) (fits : geometry.fits c.to_slice limit = ok true)
    (valid : geometry.contains c x = ok true) :
    ∃ a, offset c x true = ok a ∧ a.val < volume c.val ∧
      ∀ i : Usize, i.val < d.val → ∃ y, axisIndex c a i = ok y ∧ y.val = digit x i.val := by
  have admitted := accepted limit fits
  have inside := checked_index valid
  obtain ⟨a, call, eq, below⟩ := spec_imp_exists (offset_spec admitted inside true)
  change a.val = rank c x 1 d.val at eq
  have data : Data c 1 a.val := eq.symm ▸ data_rank inside 1
  have same : inverse data = x :=
    rank_injective (inverse_inside data) inside ((rank_inverse data).trans eq)
  refine ⟨a, call, below, ?_⟩
  intro i hi
  obtain ⟨k, add, ek⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  change k.val = i.val + 1 at ek
  obtain ⟨s, stride, es⟩ := spec_imp_exists (span_spec c admitted k)
  rw [ek] at es
  obtain ⟨n, read, en⟩ := read c i hi
  obtain ⟨y, run, ey⟩ := spec_imp_exists (coordinate_spec admitted hi data es en)
  rw [same] at ey
  exact ⟨y, by simp only [axisIndex, add, stride, read, run, bind_tc_ok], ey⟩

end Navier.LayoutCapture
