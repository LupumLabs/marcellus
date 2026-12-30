import Navier.ExactSumCapture.SignedMagnitude
import Navier.ExactSumCapture.FaceWork
import Navier.ExactRoundCapture.Unique

/-! Finite branch of ExactSum::total, through the final word passed to f64::from_bits. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct Tail binary64_correct)
open Navier.SourceProofs.Word (exponent)
open Worker (Acc Good)

/-- A canonical exact zero has no sign. A negative exact value smaller
than half a subnormal still produces a negative result. -/
theorem sign_of_stored (xs : Storage) (w : Window) :
    Worker.neg w = decide ((stored xs w : ℝ) / 2^4352 < 0) := by
  have lt : (Navier.UnitSignCapture.value xs.val (w.hi.val + 1) : ℤ) < base^(w.hi.val+1) := by
    exact_mod_cast Navier.UnitSignCapture.prefix_bound xs.val (w.hi.val+1)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, div_lt_iff₀ (by positivity), zero_mul, Int.cast_lt_zero,
    stored, atWidth, Worker.neg, bne_iff_ne, sign]
  split <;> simp_all

def total (acc : Acc) (scratch : Storage) : Result U64 := do
  let (m, _) ← kulisch.magnitude acc.2 acc.1 scratch
  NavierExactRoundCapture.rounding.binary64 m.words m.base m.negative false

theorem total_spec (acc : Acc) (scratch : Storage) (good : Good acc) :
    total acc scratch ⦃ word => Correct (Worker.amount acc / 2^4352)
      (decide (Worker.amount acc / 2^4352 < 0)) word ⦄ := by
  obtain ⟨⟨m, ys⟩, call, spec⟩ := spec_imp_exists (magnitude_spec acc.2 acc.1 scratch good)
  change Represents _ _ m at spec
  have tail : Tail m.words 0 false := ⟨by norm_num, by simp, fun h => (lt_irrefl _ h).elim⟩
  have fits : Navier.ExactRoundCapture.Fits m.words m.base.val := by
    have bounds := spec.bit
    have width := spec.width
    unfold Navier.ExactRoundCapture.Fits
    omega
  obtain ⟨word, convert, correct⟩ := spec_imp_exists
    (binary64_correct m.words m.base m.negative false 0 tail fits)
  simp! only [total, call, bind_tc_ok, convert, spec_ok]
  rw [spec.exact, spec.sign, sign_of_stored] at correct
  exact correct

def report (run : Result Acc) (scratch : Storage) : Result U64 := do
  let acc ← run
  total acc scratch

/-- The report is fixed even if the two evaluations start with different
scratch contents. Only the signed real result is compared. -/
def SameTotal (left right : Result Acc) (x : ℝ) : Prop :=
  ∃ word, Correct x (decide (x < 0)) word ∧
    ∀ scratch, report left scratch = ok word ∧ report right scratch = ok word

theorem same_total {left right : Result Acc} {acc : Acc} {x : ℝ}
    (lhs : left = ok acc) (rhs : right = ok acc) (good : Good acc)
    (eq : Worker.amount acc / 2^4352 = x) : SameTotal left right x := by
  subst left right x
  obtain ⟨word, _, correct⟩ := spec_imp_exists (total_spec acc zeroWords good)
  refine ⟨word, correct, ?_⟩
  intro scratch
  obtain ⟨other, run, spec⟩ := spec_imp_exists (total_spec acc scratch good)
  rw [spec.unique correct] at run
  exact ⟨run, run⟩

/-- Rounding follows the last merge. Every tree within its absolute
budget has the same report as any other tree denoting the same value. -/
theorem Plan.total_eq (p q : Plan) (hp : p.admitted) (hq : q.admitted)
    (pf : WithinCapacity p.terms) (qf : WithinCapacity q.terms)
    (same : p.real = q.real) : SameTotal p.run q.run p.real := by
  obtain ⟨w, xs, run, valid, eq⟩ := p.exact_sum hp pf
  exact same_total run ((p.same_real q hp hq pf qf same).symm.trans run) valid
    (by change (stored xs w : ℝ) / 2^4352 = _; rw [eq, p.denotes hp])

/-- All finite binary64 inputs over every addressable partition, including
cancellation to zero and a real sum above the last finite midpoint. -/
theorem partition_total (xs : List U64) (blocks : List (List U64))
    (finite : FiniteInputs xs) (count : xs.length < 2^192) (perm : xs.Perm blocks.flatten) :
    SameTotal (serial xs).run (batched blocks).run (xs.map realValue).sum := by
  obtain ⟨w, a, left, right, valid, eq⟩ := partition_invariant xs blocks finite count perm
  exact same_total left right valid eq

namespace Worker

theorem partition_total (initial a b : U64) (entries : List Entry) (blocks : List (List Entry))
    (hi : exponent initial < 2047) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (finite : Finite entries) (count : entries.length < 2^64) (perm : entries.Perm blocks.flatten) :
    SameTotal (fromWord initial a b [entries]) (fromWord initial b a blocks)
      (realValue initial + realValue a * score entries * realValue b) := by
  obtain ⟨acc, left, right, good, eq⟩ :=
    partition_invariant initial a b entries blocks hi ha hb finite count perm
  exact same_total left right good eq

theorem Ledger.total_eq (p q : Ledger) (count : p.items.length < 2^64)
    (perm : p.items.Perm q.items) : SameTotal p.run q.run p.power := by
  obtain ⟨acc, left, right, good, eq⟩ := p.permutation q count perm
  exact same_total left right good eq

end Worker

/-- info: 'Navier.ExactSumCapture.total_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms total_spec

/-- info: 'Navier.ExactSumCapture.Plan.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.total_eq

/-- info: 'Navier.ExactSumCapture.partition_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partition_total

/-- info: 'Navier.ExactSumCapture.Worker.partition_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.partition_total

/-- info: 'Navier.ExactSumCapture.Worker.Ledger.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Ledger.total_eq

end
end Navier.ExactSumCapture
