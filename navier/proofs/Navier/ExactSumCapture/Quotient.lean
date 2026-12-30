import Navier.ExactSumCapture.Factors

/-! The captured scaled-report adapter returns an exact signed quotient plus a fractional tail. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (signedBy Tail amount)
open Navier.SourceProofs.Word (exponent)

namespace Report

abbrev Scratch := Array U64 140#usize

structure RepresentsQuotient (x : ℝ) (neg : Bool) (q : kulisch.Quotient) : Prop where
  sign : q.negative = neg
  fits : Navier.ExactRoundCapture.Fits q.words q.base.val
  exact : ∃ r, Tail q.words r q.remainder ∧ signedBy q.negative (amount q.words q.base.val r) = x

theorem blank (buf : Scratch) (neg : Bool) :
    ∃ words, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) buf { «end» := 0#usize } = ok words ∧
      RepresentsQuotient 0 neg ⟨words, 0#i64, neg, false⟩ := by
  obtain ⟨words, pick, _, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      buf.to_slice (by change 0 ≤ buf.val.length; omega))
  have empty : words.val.length = 0 := size
  refine ⟨words, by rwa [Array.index_SliceIndexRangeToUsizeSlice], rfl, ?_,
    0, ⟨by norm_num, by simp, fun h => (lt_irrefl _ h).elim⟩, ?_⟩
  · simp [Navier.ExactRoundCapture.Fits, empty]
  · simp [signedBy, amount, Navier.ExactRoundCapture.magnitude, empty,
      Navier.UnitSignCapture.value_zero]

theorem workspace (buf : Scratch) (words : Words) (width : words.val.length ≤ 135) :
    ∃ len out back, words.len + 4#usize = ok len ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) buf { «end» := len } = ok (out, back) ∧
      out.val.length = words.val.length + 4 := by
  obtain ⟨len, add, hl⟩ := spec_imp_exists
    (Usize.add_spec (x := words.len) (y := 4#usize) (by scalar_tac))
  change len.val = words.val.length + 4 at hl
  obtain ⟨⟨out, back⟩, pick, _, size, _⟩ := spec_imp_exists
    (Array.index_mut_SliceIndexRangeToUsizeSlice buf ⟨len⟩ (by scalar_tac))
  exact ⟨len, out, back, add, pick, size.trans hl⟩

theorem scaled_spec (xs : Storage) (w : Window) (a b : U64) (d : U32) (buf : Scratch)
    (good : Valid xs w) (ha : exponent a < 2047) (hb : exponent b < 2047) (pos : 0 < d.val) :
    kulisch.scaled xs w a b d buf ⦃ out =>
      RepresentsQuotient ((stored xs w : ℝ) / 2^4352 * realValue a * realValue b / d.val)
        (Worker.neg w ^^ negative a ^^ negative b) out.1 ⦄ := by
  obtain ⟨left, highA, signA⟩ := sign_bit a
  obtain ⟨right, highB, signB⟩ := sign_bit b
  obtain ⟨ma, ea, readA, fa⟩ := factor_spec a ha
  obtain ⟨mb, eb, readB, fb⟩ := factor_spec b hb
  obtain ⟨zero, emptyWords, zeroEq⟩ := blank buf (Worker.neg w ^^ negative a ^^ negative b)
  simp! only [kulisch.scaled, highA, highB, signA, signB, readA, readB, bind_tc_ok,
    ← show Worker.neg w = (w.sign_ext != 0#u64) from rfl]
  by_cases za : ma = 0#u64
  · simp only [if_pos za, emptyWords, bind_tc_ok, spec_ok, fa.zero za, mul_zero, zero_mul,
      zero_div]
    exact zeroEq
  by_cases zb : mb = 0#u64
  · simp only [if_neg za, if_pos zb, emptyWords, bind_tc_ok, spec_ok, fb.zero zb, mul_zero,
      zero_div]
    exact zeroEq
  rcases good.1.active with rfl | active
  · have emptyState : kulisch.Window.is_empty empty = ok true := by
      simp [kulisch.Window.is_empty, empty]
    simp only [if_neg za, if_neg zb, emptyState, bind_tc_ok, ↓reduceIte, emptyWords, spec_ok,
      empty_value good.1, Int.cast_zero, zero_div, zero_mul]
    exact zeroEq
  have live : kulisch.Window.is_empty w = ok false := by
    have := active.1
    simp [kulisch.Window.is_empty, show ¬w.lo > w.hi by scalar_tac]
  obtain ⟨⟨m, _⟩, mag, rep⟩ := spec_imp_exists
    (magnitude_spec xs w (Array.repeat 136#usize 0#u64) good)
  change Represents _ _ m at rep
  obtain ⟨len, out, back, size, pick, width⟩ := workspace buf m.words rep.width
  obtain ⟨product, ys, sticky, r, mul, div, digits, tail, exactEq⟩ :=
    quotient_spec m.words ma mb out d width pos
  obtain ⟨x, y, z, first, second, sub, hz, bounds⟩ := adjusted m.base ea eb rep.bit fa.bounds fb.bounds
  simp! only [if_neg za, if_neg zb, live, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, mag,
    size, pick, mul, div, lift, first, second, sub, spec_ok]
  refine ⟨rfl, ?_, r, tail, ?_⟩
  · change Navier.ExactRoundCapture.Fits ys z.val
    have := rep.width
    unfold Navier.ExactRoundCapture.Fits
    omega
  · dsimp only
    rw [hz, exactEq, combined rep fa fb]

end Report

/-- info: 'Navier.ExactSumCapture.Report.scaled_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.scaled_spec

end
end Navier.ExactSumCapture
