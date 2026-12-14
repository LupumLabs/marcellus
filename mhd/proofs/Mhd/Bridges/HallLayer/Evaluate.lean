import Mhd.Generated.HallPrimitive
import Mhd.Hall.Layer.Reciprocal

/-! Totality and exactness of the captured integer evaluator on a validated table. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallPrimitive
open Mhd.HallLayer

/-- Prefix sums refer to the unscaled heights. The width enters only at evaluation. -/
structure Table (bins : Slice Segment) (sum : U128) (h : ℕ → ℕ) : Prop where
  count : 1 ≤ bins.length
  size : bins.length ≤ 65535
  before : ∀ i : Fin bins.length, (bins.val.get i).before.val = ∑ j ∈ Finset.range i.val, h j
  height : ∀ i : Fin bins.length, (bins.val.get i).height.val = h i.val
  total : sum.val = ∑ j ∈ Finset.range bins.length, h j

theorem extend_spec (before : U128) (height : U64) (hb : before.val ≤ 2 ^ 80) :
    ∃ out, extend before height = ok out ∧ out.val = before.val + height.val := by
  have hh : height.val < 2 ^ 64 := height.hmax
  obtain ⟨out, run, val⟩ := spec_imp_exists (U128.add_spec (x := before)
    (y := UScalar.cast .U128 height) (by rw [U64.cast_U128_val_eq, U128.max_eq]; omega))
  exact ⟨out, run, by rw [val, U64.cast_U128_val_eq]⟩

variable {bins : Slice Segment} {sum : U128} {h : ℕ → ℕ} {width : U32} {t start length : U64}

/-- The final entry of the prefix sequence is stored separately. -/
def prefixAt (bins : Slice Segment) (sum : U128) (i : ℕ) : U128 :=
  if hi : i < bins.length then (bins.val.get ⟨i, hi⟩).before else sum

/-- Starting at zero, each captured addition determines the next prefix,
including the separately stored total after the final segment. -/
theorem table_of_extend (count : 1 ≤ bins.length) (size : bins.length ≤ 65535)
    (zero : (prefixAt bins sum 0).val = 0)
    (height : ∀ i : Fin bins.length, (bins.val.get i).height.val = h i.val)
    (step : ∀ i : Fin bins.length, extend (prefixAt bins sum i.val) (bins.val.get i).height =
      ok (prefixAt bins sum (i.val + 1))) : Table bins sum h := by
  have prefixes (n : ℕ) (hn : n ≤ bins.length) :
      (prefixAt bins sum n).val = ∑ j ∈ Finset.range n, h j ∧
        (prefixAt bins sum n).val ≤ n * 2 ^ 64 := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      obtain ⟨exactSum, bound⟩ := ih (by omega)
      let i : Fin bins.length := ⟨n, hn⟩
      obtain ⟨out, run, val⟩ :=
        extend_spec (prefixAt bins sum n) (bins.val.get i).height (by omega)
      have same : out = prefixAt bins sum (n + 1) := Result.ok.inj (run.symm.trans (step i))
      have hh : (bins.val.get i).height.val < 2 ^ 64 := (bins.val.get i).height.hmax
      rw [← same, val, Finset.sum_range_succ]
      exact ⟨by rw [exactSum, height i], by omega⟩
  refine ⟨count, size, ?_, height, ?_⟩
  · intro i
    simpa only [prefixAt, dif_pos i.isLt] using (prefixes i.val i.isLt.le).1
  · simpa [prefixAt] using (prefixes bins.length le_rfl).1

/-- Counting one height per tick bounds the complete expression independent
of how the endpoint splits into periods and bins. -/
private theorem fits (table : Table bins sum h) (hw : 0 < width.val) (ht : t.val < 2 ^ 51) :
    Reciprocal.primitive bins.length width.val h t.val ≤ U128.max := by
  rw [Reciprocal.primitive_eq_sum table.count hw]
  have bound (i : ℕ) : h (i / width.val % bins.length) ≤ 2 ^ 64 := by
    let j : Fin bins.length := ⟨_, Nat.mod_lt (i / width.val) table.count⟩
    change h j.val ≤ 2 ^ 64
    rw [← table.height j]
    exact Nat.le_of_lt (bins.val.get j).height.hmax
  calc
    _ ≤ ∑ _i ∈ Finset.range t.val, 2 ^ 64 := Finset.sum_le_sum fun i _ ↦ bound i
    _ = t.val * 2 ^ 64 := by simp
    _ ≤ 2 ^ 51 * 2 ^ 64 := Nat.mul_le_mul_right _ ht.le
    _ ≤ U128.max := by rw [U128.max_eq]; decide

private theorem read_bin (bins : Slice Segment) (idx : U64) (j : Fin bins.length)
    (hj : idx.val = j.val) :
    bins.index_usize (UScalar.cast .Usize idx) = ok (bins.val.get j) := by
  have hi : idx.val < bins.length := hj.symm ▸ j.isLt
  have cast : (UScalar.cast .Usize idx).val = idx.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have hlen : bins.length ≤ Usize.max := bins.length_ineq
    rw [Usize.max, Usize.numBits] at hlen
    omega
  obtain ⟨b, hb, rfl⟩ := spec_imp_exists
    (Slice.index_usize_spec bins (UScalar.cast .Usize idx) (cast.symm ▸ hi))
  rw [hb]
  simp [cast, hj]

/-- The positive width and nonnegative summands bound all intermediate
products and sums by the endpoint value. -/
private theorem compose (laps : U64) (sum : U128) (bin : Segment) (width tail : U64)
    (hw : 0 < width.val)
    (bound : (laps.val * sum.val + bin.before.val) * width.val +
      tail.val * bin.height.val ≤ U128.max) :
    ∃ out : U128, (do
      let a ← UScalar.cast .U128 laps * sum
      let b ← a + bin.before
      let c ← b * UScalar.cast .U128 width
      let d ← UScalar.cast .U128 tail * UScalar.cast .U128 bin.height
      c + d) = ok out ∧ out.val = (laps.val * sum.val + bin.before.val) * width.val +
        tail.val * bin.height.val := by
  have hm := Nat.le_mul_of_pos_right (laps.val * sum.val + bin.before.val) hw
  obtain ⟨a, ea, va⟩ := spec_imp_exists (U128.mul_spec (x := UScalar.cast .U128 laps) (y := sum)
    (by rw [U64.cast_U128_val_eq]; omega))
  rw [U64.cast_U128_val_eq] at va
  obtain ⟨b, eb, vb⟩ := spec_imp_exists (U128.add_spec (x := a) (y := bin.before) (by omega))
  rw [va] at vb
  obtain ⟨c, ec, vc⟩ := spec_imp_exists (U128.mul_spec (x := b) (y := UScalar.cast .U128 width)
    (by rw [vb, U64.cast_U128_val_eq]; omega))
  rw [vb, U64.cast_U128_val_eq] at vc
  obtain ⟨d, ed, vd⟩ := spec_imp_exists (U128.mul_spec (x := UScalar.cast .U128 tail)
    (y := UScalar.cast .U128 bin.height)
    (by rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq]; omega))
  rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq] at vd
  obtain ⟨out, run, val⟩ := spec_imp_exists (U128.add_spec (x := c) (y := d) (by rwa [vc, vd]))
  exact ⟨out, by simp only [ea, eb, ec, ed, bind_tc_ok, run], by rw [val, vc, vd]⟩

/-- On validated inputs the captured evaluator always returns the exact
periodic primitive, including at bin and period boundaries. -/
theorem primitive_spec (table : Table bins sum h) (hw : 3 ≤ width.val) (ht : t.val < 2 ^ 51) :
    ∃ out, primitive bins sum width t = ok out ∧
      out.val = Reciprocal.primitive bins.length width.val h t.val := by
  let w := UScalar.cast .U64 width
  let count := UScalar.cast .U64 bins.len
  have vw : w.val = width.val := U32.cast_U64_val_eq width
  have vc : count.val = bins.length := by
    unfold count
    rw [UScalar.cast_val_eq, Slice.len_val, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt table.size (by decide)
  have hw' : 0 < w.val := by omega
  have hc : 0 < count.val := vc.symm ▸ table.count
  obtain ⟨whole, ew, vwhole⟩ := spec_imp_exists (U64.div_spec t (y := w) hw'.ne')
  obtain ⟨laps, el, vl⟩ := spec_imp_exists (U64.div_spec whole (y := count) hc.ne')
  obtain ⟨idx, ei, vi⟩ := spec_imp_exists (U64.rem_spec whole (y := count) hc.ne')
  obtain ⟨tail, et, vt⟩ := spec_imp_exists (U64.rem_spec t (y := w) hw'.ne')
  rw [vwhole, vw, vc] at vi vl
  rw [vw] at vt
  let j : Fin bins.length := ⟨_, Nat.mod_lt (t.val / width.val) table.count⟩
  have lookup := read_bin bins idx j vi
  have formula : (laps.val * sum.val + (bins.val.get j).before.val) * w.val +
      tail.val * (bins.val.get j).height.val =
      Reciprocal.primitive bins.length width.val h t.val := by
    rw [vl, table.total, table.before, vw, vt, table.height, Nat.add_mul]
    rfl
  obtain ⟨out, run, val⟩ := compose laps sum (bins.val.get j) w tail hw'
    (formula.le.trans (fits table (by omega) ht))
  refine ⟨out, ?_, val.trans formula⟩
  unfold w at ew et
  unfold count at el ei
  simp only [primitive, lift, bind_tc_ok, ew, el, ei, lookup, et]
  exact run

/-- Both endpoints and their forward difference are representable, even
when the interval crosses several full periods or has zero length. -/
theorem integral_spec (table : Table bins sum h) (hw : 3 ≤ width.val)
    (ht : start.val + length.val < 2 ^ 51) :
    ∃ out, integral bins sum width start length = ok out ∧
      out.val = Reciprocal.primitive bins.length width.val h (start.val + length.val) -
        Reciprocal.primitive bins.length width.val h start.val := by
  obtain ⟨stop, es, vs⟩ := spec_imp_exists (U64.add_spec (x := start) (y := length)
    (by rw [U64.max_eq]; omega))
  obtain ⟨b, eb, vb⟩ := primitive_spec table hw (show stop.val < 2 ^ 51 by omega)
  obtain ⟨a, ea, va⟩ := primitive_spec table hw (show start.val < 2 ^ 51 by omega)
  rw [vs] at vb
  have hab : a.val ≤ b.val := by
    rw [va, vb]
    exact Reciprocal.primitive_mono table.count (by omega) h (Nat.le_add_right _ _)
  obtain ⟨out, run, val, _⟩ := spec_imp_exists (U128.sub_spec (x := b) (y := a) hab)
  exact ⟨out, by simp only [integral, es, eb, ea, bind_tc_ok, run], by rw [val, vb, va]⟩

end Mhd.LayerCertificate.Primitive
