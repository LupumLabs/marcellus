import Navier.ExactSumCapture.Partition

/-! A worker can mix direct entries, averages, triple products and
merged partials. The real ledger is independent of the reduction tree. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Plan

def real : Plan → ℝ
  | zero => 0
  | partialSum w xs => (stored xs w : ℝ) / 2 ^ 4352
  | add p bits => p.real + realValue bits
  | product p t => p.real + t.real
  | merge a b => a.real + b.real

theorem denotes (p : Plan) (hp : p.admitted) :
    (p.terms.sum : ℝ) / 2 ^ 4352 = p.real := by
  induction p with
  | zero => simp [terms, real]
  | partialSum w xs => simp [terms, real]
  | add p bits ih =>
    rw [terms, List.sum_append, List.sum_singleton, Int.cast_add,
      add_div, ih hp.1, units_real, real]
  | product p t ih =>
    obtain ⟨_, _, _, _, h⟩ := spec_imp_exists (t.add_spec zeroWords empty initial hp.2)
    rw [terms, List.sum_append, List.sum_singleton, Int.cast_add,
      add_div, ih hp.1, h, real]
  | merge a b iha ihb =>
    rw [terms, List.sum_append, Int.cast_add, add_div, iha hp.1, ihb hp.2, real]

/-- A scaled partial may contain many terms, so account for its
actual magnitude. Single inputs and direct products fit automatically. -/
def smallPartials : Plan → Prop
  | zero => True
  | partialSum w xs => (stored xs w).natAbs ≤ 2 ^ 8448
  | add p _ | product p _ => p.smallPartials
  | merge a b => a.smallPartials ∧ b.smallPartials

theorem bound (p : Plan) (hp : p.admitted) (hs : p.smallPartials) :
    (p.terms.map Int.natAbs).sum ≤ p.terms.length * 2 ^ 8448 := by
  induction p with
  | zero => simp [terms]
  | partialSum w xs => simpa only [terms, List.map_singleton, List.sum_singleton, List.length_singleton,
      one_mul, smallPartials] using hs
  | add p bits ih =>
    have single := product_bound [bits] (by simp) (by simpa using hp.2)
    rw [product_singleton] at single
    simp only [terms, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.length_append, List.length_singleton, Nat.succ_mul]
    exact Nat.add_le_add (ih hp.1 hs) single
  | product p t ih =>
    simp only [terms, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.length_append, List.length_singleton, Nat.succ_mul]
    exact Nat.add_le_add (ih hp.1 hs) (t.bound hp.2)
  | merge a b iha ihb =>
    rw [terms, List.map_append, List.sum_append, List.length_append, Nat.add_mul]
    exact Nat.add_le_add (iha hp.1 hs.1) (ihb hp.2 hs.2)

theorem capacity (p : Plan) (hp : p.admitted) (hs : p.smallPartials)
    (count : p.terms.length < 2 ^ 192) : WithinCapacity p.terms := by
  apply lt_of_le_of_lt (p.bound hp hs)
  calc
    _ < 2 ^ 192 * 2 ^ 8448 := Nat.mul_lt_mul_of_pos_right count (Nat.two_pow_pos _)
    _ = radix ^ 135 := by rw [← pow_add, ← pow_mul]

/-- Identical real ledgers suffice even when different algebraic
groupings give different lists of integer contributions. -/
theorem same_real (p q : Plan) (hp : p.admitted) (hq : q.admitted)
    (pf : WithinCapacity p.terms) (qf : WithinCapacity q.terms)
    (same : p.real = q.real) : p.run = q.run := by
  rw [← p.denotes hp, ← q.denotes hq] at same
  have ints := (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp same
  exact p.same_result q hp hq pf qf (by exact_mod_cast ints)

theorem ledger (p q : Plan) (hp : p.admitted) (hq : q.admitted)
    (hs : p.smallPartials) (count : p.terms.length < 2 ^ 192) (perm : p.terms.Perm q.terms) :
    ∃ w a, p.run = ok (w, a) ∧ q.run = ok (w, a) ∧
      Valid a w ∧ (stored a w : ℝ) / 2 ^ 4352 = p.real := by
  have budget := p.capacity hp hs count
  obtain ⟨w, a, run, valid, eq⟩ := p.exact_sum hp budget
  exact ⟨w, a, run, (p.permuted q hp hq budget perm).symm.trans run,
    valid, by rw [eq, p.denotes hp]⟩

end Plan
end
/-- info: 'Navier.ExactSumCapture.Plan.denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.denotes

/-- info: 'Navier.ExactSumCapture.Plan.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.capacity

/-- info: 'Navier.ExactSumCapture.Plan.same_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.same_real

/-- info: 'Navier.ExactSumCapture.Plan.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.ledger

end Navier.ExactSumCapture
