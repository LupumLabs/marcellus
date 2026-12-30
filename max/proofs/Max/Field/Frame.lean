import Max.Generated.FieldFrameSource
import Mathlib.Data.List.Basic

/-! Version 1 tags and exact byte lengths, given the grid's per-axis field counts. -/

namespace Max.Field.Frame

open Aeneas Aeneas.Std Result WP
open MaxFieldFrameSource.field.domain
open MaxFieldFrameSource.field.io.checkpoint.frame

set_option autoImplicit false

theorem ends_roundtrip (e : Ends) :
    (do let w ← ends_word e; ends w) = ok (some e) := by
  cases e <;> rfl

theorem ends_exact (w : U64) :
    ends w = ok (if w = 0#u64 then some Ends.Periodic
      else if w = 1#u64 then some Ends.Conducting
      else if w = 2#u64 then some Ends.Open else none) := by
  unfold ends
  split <;> try rfl
  rename_i h0 h1 h2
  rw [if_neg (show w ≠ 0#u64 from h0), if_neg (show w ≠ 1#u64 from h1),
    if_neg (show w ≠ 2#u64 from h2)]

theorem step_roundtrip (s : StepWord) :
    (do let (k, bits) ← step_words s; step k bits) = ok (some s) := by
  cases s <;> rfl

theorem step_exact (k bits : U64) :
    step k bits = ok (if k = 0#u64 then some (StepWord.Fixed bits)
      else if k = 1#u64 then some (StepWord.Cfl bits) else none) := by
  unfold step
  split <;> try rfl
  rename_i h0 h1
  rw [if_neg (show k ≠ 0#u64 from h0), if_neg (show k ≠ 1#u64 from h1)]

def te := Array.make 3#usize [true, true, false]
def tm := Array.make 3#usize [false, false, true]
def full := Array.make 3#usize [true, true, true]

theorem modes_written :
    components te = ok 3#u64 ∧ components tm = ok 4#u64 ∧ components full = ok 7#u64 :=
  ⟨rfl, rfl, rfl⟩

theorem electric_exact (d : Usize) (w : U64) :
    electric d w = ok (if d.val = 2 ∧ w = 3#u64 then some te
      else if d.val = 2 ∧ w = 4#u64 then some tm
      else if d.val = 3 ∧ w = 7#u64 then some full else none) := by
  unfold electric
  split
  · rename_i hd
    rw [hd]
    split <;> try rfl
    rename_i h3 h4
    rw [if_neg (fun h => h3 h.2), if_neg (fun h => h4 h.2)]
    rfl
  · rename_i hd
    rw [hd]
    split <;> try rfl
    rename_i h7
    simp [show w ≠ 7#u64 from h7]
  · simp_all

private theorem size_bound (x : Usize) : x.val < 2^64 := by
  have h := x.hmax
  change x.val < 2 ^ System.Platform.numBits at h
  rcases System.Platform.numBits_eq with h32 | h64 <;> simp only [*] at h <;> omega

private theorem wide (x : Usize) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U128 x (by
    have := size_bound x
    change x.val < 2^128
    omega)

theorem media_exact (w : U64) (cells : Usize) :
    media_count w cells = ok (if w.val = 1 then some 1#usize
      else if w.val = cells.val then some cells else none) := by
  have hc := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 cells (size_bound cells)
  simp only [media_count, lift, bind_tc_ok, UScalar.eq_equiv, hc, apply_ite ok]
  rfl

def count (a : Array Usize 3#usize) := (a.val.map UScalar.val).sum

private theorem values_exact (a : Array Usize 3#usize) :
    ∃ n : U128, values a = ok n ∧ n.val = count a ∧ n.val < 3 * 2^64 := by
  obtain ⟨x,y,z,ha⟩ := List.length_eq_three.mp (show a.val.length = 3 by simp)
  have eq : a = Array.make 3#usize [x,y,z] := Subtype.ext ha
  subst a
  have hx := size_bound x
  have hy := size_bound y
  have hz := size_bound z
  have first : (UScalar.cast .U128 x).val + (UScalar.cast .U128 y).val ≤ U128.max := by
    rw [wide, wide, U128.max_eq]
    omega
  obtain ⟨xy, hxy, vxy⟩ := spec_imp_exists (U128.add_spec first)
  rw [wide, wide] at vxy
  have second : xy.val + (UScalar.cast .U128 z).val ≤ U128.max := by
    rw [wide, U128.max_eq]
    omega
  obtain ⟨n, hn, vn⟩ := spec_imp_exists (U128.add_spec second)
  rw [wide] at vn
  refine ⟨n, ?_, ?_, by omega⟩
  · change (do let pair ← UScalar.cast .U128 x + UScalar.cast .U128 y
               pair + UScalar.cast .U128 z) = ok n
    rw [hxy, bind_tc_ok, hn]
  · change n.val = x.val + (y.val + (z.val + 0))
    omega

/-- The header, materials and fields each end with one checksum. -/
def bytes (d media : Usize) (edges faces : Array Usize 3#usize) :=
  8 * ((9 + 3*d.val + 1) + (3*media.val + 1) + (count edges + count faces + 1))

/-- The length gate returns the exact requirement on refusal, even above 2^64. -/
theorem length_exact (d media : Usize) (edges faces : Array Usize 3#usize) (found : U64) :
    ∃ expected : U128, expected.val = bytes d media edges faces ∧
      length_mismatch d media edges faces found =
        ok (if bytes d media edges faces = found.val then none else some expected) := by
  obtain ⟨e, erun, ev, eb⟩ := values_exact edges
  obtain ⟨f, frun, fv, fb⟩ := values_exact faces
  have db := size_bound d
  have mb := size_bound media
  have three : (3#u128 : U128).val = 3 := rfl
  have triple (n : Usize) : ∃ t : U128,
      3#u128 * UScalar.cast .U128 n = ok t ∧ t.val = 3 * n.val := by
    have hn := size_bound n
    have fits : (3#u128 : U128).val * (UScalar.cast .U128 n).val ≤ U128.max := by
      rw [wide, U128.max_eq]
      change 3 * n.val ≤ _
      omega
    simpa only [wide, three] using spec_imp_exists (U128.mul_spec fits)
  obtain ⟨axes, arun, av⟩ := triple d
  obtain ⟨materials, mrun, mv⟩ := triple media
  have nine : (9#u128 : U128).val = 9 := rfl
  have eight : (8#u128 : U128).val = 8 := rfl
  have bound := U128.max_eq
  obtain ⟨header, hrun, hv⟩ := spec_imp_exists
    (U128.add_spec (x := 9#u128) (y := axes) (by omega))
  obtain ⟨params, prun, pv⟩ := spec_imp_exists
    (U128.add_spec (x := header) (y := materials) (by omega))
  obtain ⟨electric, xrun, xv⟩ := spec_imp_exists
    (U128.add_spec (x := params) (y := e) (by omega))
  obtain ⟨body, brun, bv⟩ := spec_imp_exists
    (U128.add_spec (x := electric) (y := f) (by omega))
  obtain ⟨words, wrun, wv⟩ := spec_imp_exists
    (U128.add_spec (x := body) (y := 3#u128) (by omega))
  obtain ⟨expected, run, val⟩ := spec_imp_exists
    (U128.mul_spec (x := 8#u128) (y := words) (by rw [eight]; omega))
  rw [eight] at val
  have exact_size : expected.val = bytes d media edges faces := by unfold bytes; omega
  refine ⟨expected, exact_size, ?_⟩
  simp only [length_mismatch, lift, bind_tc_ok, arun, hrun, mrun, prun, erun,
    xrun, frun, brun, wrun, run, UScalar.eq_equiv, exact_size, U64.cast_U128_val_eq,
    apply_ite ok]

theorem admits_iff (d media : Usize) (edges faces : Array Usize 3#usize) (found : U64) :
    length_mismatch d media edges faces found = ok none ↔
      bytes d media edges faces = found.val := by
  obtain ⟨_, _, run⟩ := length_exact d media edges faces found
  rw [run]
  split <;> simp_all

end Max.Field.Frame
