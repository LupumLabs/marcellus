import Max.Arithmetic.CheckedRefinementVerdictEncoding
import Max.Generated.WhitneyVerdictSource

/-! The decoded prefix of the stack buffer used in the extracted adjoint pairing. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain.verdict

set_option autoImplicit false

private theorem take_set_next {α : Type} {xs : List α} {i : ℕ} (inside : i < xs.length)
    (x : α) : (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, List.take_set, List.getElem?_set, if_pos rfl, if_pos inside,
    Option.toList_some, List.set_eq_of_length_le (by simp)]

private theorem materialize_moments (raw : RawMoments) (target : Slice Rational)
    (receipt : raw.Encodes target) (fits : target.length ≤ 64)
    (moments : Std.Array Rational 64#usize) (row : Usize) (within : row.val ≤ target.length)
    (written : moments.val.take row.val = target.val.take row.val) :
    ∃ out, adjoint_tail_loop raw.numerators raw.denominator moments row = ok out ∧
      out.val.take target.length = target.val := by
  unfold adjoint_tail_loop
  rw [loop.eq_1]
  by_cases inside : row.val < target.length
  · have insideRaw : row.val < raw.numerators.length := by simpa only [receipt.count] using inside
    have index := read_slice raw.numerators row insideRaw
    have decode := receipt.word row.val inside
    have bound : row.val < moments.val.length := by
      rw [Array.length_eq]
      exact inside.trans_le fits
    obtain ⟨new, updated, rfl⟩ := WP.spec_imp_exists
      (Array.update_spec moments row target.val[row.val] bound)
    obtain ⟨next, advance, indexNext⟩ := nextIndex row inside target.property
    have newPrefix : (moments.set row target.val[row.val]).val.take next.val =
        target.val.take next.val := by
      rw [indexNext, Array.set_val_eq, take_set_next bound, written, List.take_add_one,
        List.getElem?_eq_getElem inside, Option.toList_some]
    obtain ⟨out, run, matchTarget⟩ := materialize_moments raw target receipt fits
      (moments.set row target.val[row.val]) next (by omega) newPrefix
    refine ⟨out, ?_, matchTarget⟩
    simp only [adjoint_tail_loop.body, UScalar.lt_equiv, Slice.len_val, insideRaw, if_true,
      index, bind_tc_ok, decode, updated, advance]
    exact run
  · have finished : row.val = target.length := by omega
    have outsideRaw : ¬ row.val < raw.numerators.length := by
      simpa only [receipt.count] using inside
    refine ⟨moments, ?_, ?_⟩
    · simp only [adjoint_tail_loop.body, UScalar.lt_equiv, Slice.len_val, outsideRaw, if_false]
    · simpa only [finished, Slice.length, List.take_length] using written
termination_by target.length - row.val
decreasing_by omega

/-- With the decoded covector length checked, the extracted adjoint's array prefix is
the receipt target in its original work-row order. -/
theorem adjoint_moments_eq (raw : RawMoments) (target y : Slice Rational)
    (receipt : raw.Encodes target) (fits : target.length ≤ 64) (shape : y.length = target.length) :
    (do
      let moments ← adjoint_tail_loop raw.numerators raw.denominator
        (Std.Array.repeat 64#usize Rational.ZERO) 0#usize
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Rational)) moments { «end» := y.len }) =
    ok target := by
  obtain ⟨out, run, written⟩ := materialize_moments raw target receipt fits
    (Std.Array.repeat 64#usize Rational.ZERO) 0#usize (by simp) (by simp)
  simp only [run, bind_tc_ok, Array.index_SliceIndexRangeToUsizeSlice]
  have bound : y.len.val ≤ (out.to_slice).length := by
    change y.len.val ≤ out.val.length
    rwa [Slice.len_val, shape, Array.length_eq]
  obtain ⟨read, result, value, _⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨y.len⟩ out.to_slice bound)
  rw [result, Result.ok.injEq]
  apply (Slice.eq_iff ..).mpr
  rw [value, List.slice_zero_j, Slice.len_val, shape]
  exact written

end Max.CheckedRefinementVerdict
