import Navier.ExactSumCapture.RateHead
import Navier.ExactRoundCapture.Unique

/-! From the captured three-rate quotient to the final binary64 encoding. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Rate)
open Report (Factor RepresentsQuotient Scratch)
open Navier.ExactRoundCapture (signedBy binary64_correct Correct)
open Navier.SourceProofs.Word (exponent)

namespace Stage

private theorem nonzero {a m : U64} {e : I32} (f : Factor a m e)
    (nz : m ≠ 0#u64) : realValue a ≠ 0 := by
  have pos : 0 < m.val := Nat.pos_of_ne_zero fun h => nz (UScalar.eq_of_val_eq h)
  have mag := mul_pos (show (0 : ℝ) < m.val by exact_mod_cast pos)
    (show (0 : ℝ) < 2^e.val from zpow_pos (by norm_num) _)
  rw [f.exact]
  cases negative a <;> simp [signedBy, mag.ne']

def scaled (x y z : Rate) (a : U64) (d : U32) : ℝ := total x y z * realValue a / d.val

def productSign (x y z : Rate) (a : U64) : Bool := totalSign x y z ^^ negative a

/-- The normalized inputs may be signed zeros, and every weight may
vanish. The scratch buffer is arbitrary, including on the zero paths. -/
theorem scaled_rates (x y z : Rate) (a : U64) (d : U32) (buf : Scratch)
    (hx : Normal x) (hy : Normal y) (hz : Normal z)
    (ha : exponent a < 2047) (pos : 0 < d.val) :
    kulisch.scaled_rates x y z a d buf ⦃ out =>
      RepresentsQuotient (scaled x y z a d) (productSign x y z a) out.1 ⦄ := by
  obtain ⟨⟨sum, xs⟩, call, shape⟩ := spec_imp_exists (stage_sum_spec x y z hx hy hz)
  obtain ⟨top, shiftSign, sign⟩ := sign_bit a
  obtain ⟨empty, pick, blank⟩ := Report.blank buf (productSign x y z a)
  unfold zeroWords at call
  simp! only [kulisch.scaled_rates, call, bind_tc_ok]
  cases sum with
  | Zero neg =>
    obtain ⟨zero, rfl⟩ : total x y z = 0 ∧ neg = zeroSign x y z := shape
    simp! only [pick, shiftSign, sign, bind_tc_ok, spec_ok, scaled, zero, zero_mul, zero_div]
    simpa only [productSign, totalSign, if_pos zero] using blank
  | Live w shift t =>
    change Live (total x y z) w xs shift t at shape
    obtain ⟨m, e, read, f⟩ := Report.factor_spec a ha
    have bit : productSign x y z a = (Worker.neg w ^^ negative a) := by
      rw [productSign, totalSign, if_neg shape.nonzero, shape.sign]
    by_cases zero : m = 0#u64
    · simp! only [read, bne_iff_ne, ne_eq, zero, not_true_eq_false,
        Bool.false_eq_true, ↓reduceIte, pick, shiftSign, sign, bind_tc_ok, spec_ok,
        scaled, f.zero zero, mul_zero, zero_div]
      rw [bit] at blank ⊢
      exact blank
    obtain ⟨⟨mag, _⟩, get, rep⟩ := spec_imp_exists
      (magnitude_spec xs w (Array.repeat 136#usize 0#u64) shape.valid)
    change Represents _ _ mag at rep
    obtain ⟨b, add, head⟩ := shape.head mag rep
    have run := Report.scaled_wide_spec _ t _ a d buf head ha (nonzero f zero) pos
    simp! only [read, bne_iff_ne, if_pos zero, bind_tc_ok, get, lift, add]
    rw [bit, ← rep.sign]
    exact run

def report (x y z : Rate) (a : U64) (d : U32) (buf : Scratch) : Result U64 := do
  let (q, _) ← kulisch.scaled_rates x y z a d buf
  NavierExactRoundCapture.rounding.binary64 q.words q.base q.negative q.remainder

/-- One global nearest-even rounding, including underflow and overflow. -/
theorem weighted_total (x y z : Rate) (a : U64) (d : U32) (buf : Scratch)
    (hx : Normal x) (hy : Normal y) (hz : Normal z)
    (ha : exponent a < 2047) (pos : 0 < d.val) :
    report x y z a d buf ⦃ word =>
      Correct (scaled x y z a d) (productSign x y z a) word ⦄ := by
  obtain ⟨⟨q, _⟩, run, rep⟩ := spec_imp_exists (scaled_rates x y z a d buf hx hy hz ha pos)
  obtain ⟨r, tail, eq⟩ := rep.exact
  obtain ⟨word, convert, correct⟩ := spec_imp_exists
    (binary64_correct q.words q.base q.negative q.remainder r tail rep.fits)
  change signedBy q.negative (Navier.ExactRoundCapture.amount q.words q.base.val r) = _ at eq
  rw [eq, rep.sign] at correct
  simp! only [report, run, convert, bind_tc_ok, spec_ok]
  exact correct

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.scaled_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.scaled_rates

/-- info: 'Navier.ExactSumCapture.Stage.weighted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.weighted_total

end
end Navier.ExactSumCapture
