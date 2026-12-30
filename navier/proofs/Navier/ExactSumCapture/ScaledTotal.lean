import Navier.ExactSumCapture.Quotient

/-! Single-rounding theorem for ExactSum::scaled_total_div. All words, including zero factors, retain the product sign. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct binary64_correct)
open Navier.SourceProofs.Word (exponent)
open Worker (Acc Good)

namespace Report

def productSign (x : ℝ) (a b : U64) : Bool :=
  decide (x < 0) ^^ negative a ^^ negative b

def scaledTotal (acc : Acc) (a b : U64) (d : U32) (scratch : Scratch) : Result U64 := do
  let (q, _) ← kulisch.scaled acc.2 acc.1 a b d scratch
  NavierExactRoundCapture.rounding.binary64 q.words q.base q.negative q.remainder

theorem scaled_total_div (acc : Acc) (a b : U64) (d : U32) (scratch : Scratch)
    (good : Good acc) (ha : exponent a < 2047) (hb : exponent b < 2047) (pos : 0 < d.val) :
    let x := Worker.amount acc / 2^4352
    scaledTotal acc a b d scratch
      ⦃ word => Correct (x * realValue a * realValue b / d.val) (productSign x a b) word ⦄ := by
  obtain ⟨⟨q, _⟩, call, rep⟩ := spec_imp_exists
    (scaled_spec acc.2 acc.1 a b d scratch good ha hb pos)
  obtain ⟨r, tail, eq⟩ := rep.exact
  obtain ⟨word, convert, correct⟩ := spec_imp_exists
    (binary64_correct q.words q.base q.negative q.remainder r tail rep.fits)
  change Navier.ExactRoundCapture.signedBy q.negative
    (Navier.ExactRoundCapture.amount q.words q.base.val r) = _ at eq
  have sign : q.negative = productSign (Worker.amount acc / 2^4352) a b := by
    rw [productSign, Worker.amount, ← sign_of_stored]
    exact rep.sign
  rw [eq, sign] at correct
  simp! only [scaledTotal, call, convert, bind_tc_ok, spec_ok]
  exact correct

def scaled (run : Result Acc) (a b : U64) (d : U32) (scratch : Scratch) : Result U64 := do
  let acc ← run
  scaledTotal acc a b d scratch

/-- The reported word depends only on the exact sum and the signed
scale factors, including when the real product is zero. -/
def SameScaled (left right : Result Acc) (a b : U64) (d : U32) (x : ℝ) : Prop :=
  ∃ word, Correct (x * realValue a * realValue b / d.val) (productSign x a b) word ∧
    ∀ scratch, scaled left a b d scratch = ok word ∧ scaled right a b d scratch = ok word

theorem same_scaled {left right : Result Acc} {acc : Acc} {x : ℝ}
    (lhs : left = ok acc) (rhs : right = ok acc) (good : Good acc)
    (eq : Worker.amount acc / 2^4352 = x)
    (a b : U64) (d : U32) (ha : exponent a < 2047) (hb : exponent b < 2047) (pos : 0 < d.val) :
    SameScaled left right a b d x := by
  subst left right x
  obtain ⟨word, _, correct⟩ := spec_imp_exists
    (scaled_total_div acc a b d (Array.repeat 140#usize 0#u64) good ha hb pos)
  refine ⟨word, correct, ?_⟩
  intro scratch
  obtain ⟨other, run, spec⟩ := spec_imp_exists (scaled_total_div acc a b d scratch good ha hb pos)
  rw [spec.unique correct] at run
  exact ⟨run, run⟩

theorem partition_scaled (xs : List U64) (blocks : List (List U64))
    (finite : FiniteInputs xs) (count : xs.length < 2^192) (perm : xs.Perm blocks.flatten)
    (a b : U64) (d : U32) (ha : exponent a < 2047) (hb : exponent b < 2047) (pos : 0 < d.val) :
    SameScaled (serial xs).run (batched blocks).run a b d (xs.map realValue).sum := by
  obtain ⟨w, xs, left, right, valid, eq⟩ := partition_invariant xs blocks finite count perm
  exact same_scaled left right valid eq a b d ha hb pos

/-- Covers individual force, buoyancy and drag work. The two scales
are the time step and cell volume. -/
theorem work (p q : Worker.Ledger) (count : p.items.length < 2^64)
    (perm : p.items.Perm q.items) (dt volume : U64)
    (ht : exponent dt < 2047) (hv : exponent volume < 2047) :
    SameScaled p.run q.run dt volume 6#u32 p.power := by
  obtain ⟨acc, left, right, good, eq⟩ := p.permutation q count perm
  exact same_scaled left right good eq dt volume _ ht hv (by decide)

end Report

/-- info: 'Navier.ExactSumCapture.Report.scaled_total_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.scaled_total_div

/-- info: 'Navier.ExactSumCapture.Report.partition_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.partition_scaled

/-- info: 'Navier.ExactSumCapture.Report.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.work

end
end Navier.ExactSumCapture
