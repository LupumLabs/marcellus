import Navier.ExactSumCapture.TailDivision
import Navier.ExactSumCapture.Quotient

/-! Scale and convert a nonzero extended-exponent head with a
distant signed remainder. No minimum exponent is required for the tail. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (magnitude signedBy amount Correct binary64_correct)
open Navier.SourceProofs.Word (exponent)

namespace Report

/-- Remainder in low-word units. Its sign is relative to the retained
magnitude, so a negative value calls for a borrow. -/
structure Distant (tail : I8) (neg : Bool) (ε : ℝ) : Prop where
  tiny : |ε| * 2^181 < 1
  absent : tail = 0#i8 ↔ ε = 0
  down : opposes tail neg ↔ ε < 0

theorem Distant.scaled {tail : I8} {neg : Bool} {ε : ℝ}
    (h : Distant tail neg ε) (a : U64) (nz : 0 < a.val) (width : a.val < 2^53) :
    Perturbation tail neg (ε * a.val * 2^128) := by
  have pos : (0 : ℝ) < a.val := by exact_mod_cast nz
  have bound : (a.val : ℝ) < 2^53 := by exact_mod_cast width
  have pad : (0 : ℝ) < 2^128 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_pos pos, abs_of_pos pad, mul_assoc]
    apply lt_of_le_of_lt _ h.tiny
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show (181 : ℕ) = 53 + 128 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right bound.le pad.le
  · simp only [mul_eq_zero, pad.ne', pos.ne', or_false, h.absent]
  · have lower {u v : ℝ} (hv : 0 < v) : u * v < 0 ↔ u < 0 := by
      exact ⟨fun lt => lt_of_not_ge fun h => lt.not_ge (mul_nonneg h hv.le),
        fun hu => mul_neg_of_neg_of_pos hu hv⟩
    rw [lower pad, lower pos, h.down]

structure Head (m : kulisch.SignedMagnitude) (t : I8) (value : ℝ) : Prop where
  width : m.words.val.length ≤ 135
  live : 0 < magnitude m.words
  bit : -(2^22) ≤ m.base.val ∧ m.base.val ≤ 2^22
  exact : ∃ ε, Distant t m.negative ε ∧
    signedBy m.negative (amount m.words m.base.val ε) = value

private theorem oriented (neg : Bool) (x : ℝ) :
    signedBy neg x = (direction neg : ℝ) * x := by
  cases neg <;> simp [signedBy, direction]

theorem scaled_wide_spec (m : kulisch.SignedMagnitude) (t : I8) (x : ℝ)
    (a : U64) (d : U32) (buf : Scratch) (h : Head m t x)
    (ha : exponent a < 2047) (nonzero : realValue a ≠ 0) (pos : 0 < d.val) :
    kulisch.scaled_wide m t a d buf ⦃ out =>
      RepresentsQuotient (x * realValue a / d.val) (m.negative ^^ negative a) out.1 ⦄ := by
  obtain ⟨ε, distant, head⟩ := h.exact
  obtain ⟨top, shift, sign⟩ := sign_bit a
  obtain ⟨ma, ea, read, factor⟩ := factor_spec a ha
  have widthA : ma.val < 2^53 := by
    obtain ⟨_, _, read', bound, _⟩ := unpack_spec a ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (read.symm.trans read'))
    exact bound
  have nz : 0 < ma.val := Nat.pos_of_ne_zero fun z => nonzero (factor.zero (UScalar.eq_of_val_eq z))
  obtain ⟨len, out, back, size, pick, width⟩ := workspace buf m.words h.width
  obtain ⟨product, num, ys, sticky, r, mul, adjustEq, div, digits, tail, exactEq⟩ :=
    padded_divide m.words ma out t m.negative ε d width h.live nz (distant.scaled ma nz widthA) pos
  have hb := h.bit
  have he := factor.bounds
  have hc := core.convert.num.FromI64I32.from_val_eq ea
  obtain ⟨p, add, hp⟩ := spec_imp_exists (I64.add_spec
    (x := m.base) (y := core.convert.num.FromI64I32.from ea) (by scalar_tac) (by scalar_tac))
  obtain ⟨q, sub, hq⟩ := spec_imp_exists
    (I64.sub_spec (x := p) (y := 128#i64) (by scalar_tac) (by scalar_tac))
  change q.val = p.val - 128 at hq
  have bit : q.val = m.base.val + ea.val - 128 := by omega
  have result : RepresentsQuotient (x * realValue a / d.val) (m.negative ^^ negative a)
      ⟨ys, q, m.negative ^^ negative a, sticky || t != 0#i8⟩ := by
    refine ⟨rfl, ?_, r, tail, ?_⟩
    · have hw := h.width
      change Navier.ExactRoundCapture.Fits ys q.val
      unfold Navier.ExactRoundCapture.Fits
      omega
    · dsimp only
      rw [bit, exactEq, ← head, factor.exact, amount]
      simp only [oriented, sign_product, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  simp! only [adjust, unitWord, lift, bind_tc_ok] at adjustEq
  simp! only [kulisch.scaled_wide, read, size, pick, mul, adjustEq, div, lift, add, sub,
    shift, sign, bind_tc_ok]
  cases sticky <;> simpa only [↓reduceIte, Bool.false_eq_true, spec_ok, Bool.true_or,
    Bool.false_or] using result

def roundRate (m : kulisch.SignedMagnitude) (t : I8) (a : U64) (d : U32) (buf : Scratch) :
    Result U64 := do
  let (q, _) ← kulisch.scaled_wide m t a d buf
  NavierExactRoundCapture.rounding.binary64 q.words q.base q.negative q.remainder

theorem round_rate (m : kulisch.SignedMagnitude) (t : I8) (x : ℝ)
    (a : U64) (d : U32) (buf : Scratch) (h : Head m t x)
    (ha : exponent a < 2047) (nonzero : realValue a ≠ 0) (pos : 0 < d.val) :
    roundRate m t a d buf ⦃ word =>
      Correct (x * realValue a / d.val) (m.negative ^^ negative a) word ⦄ := by
  obtain ⟨⟨q, _⟩, call, rep⟩ := spec_imp_exists (scaled_wide_spec m t x a d buf h ha nonzero pos)
  obtain ⟨r, tail, eq⟩ := rep.exact
  obtain ⟨word, convert, correct⟩ := spec_imp_exists
    (binary64_correct q.words q.base q.negative q.remainder r tail rep.fits)
  change signedBy q.negative (amount q.words q.base.val r) = _ at eq
  rw [eq, rep.sign] at correct
  simp! only [roundRate, call, convert, bind_tc_ok, spec_ok]
  exact correct

end Report

/-- info: 'Navier.ExactSumCapture.Report.Distant.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.Distant.scaled

/-- info: 'Navier.ExactSumCapture.Report.scaled_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.scaled_wide_spec

/-- info: 'Navier.ExactSumCapture.Report.round_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.round_rate

end
end Navier.ExactSumCapture
