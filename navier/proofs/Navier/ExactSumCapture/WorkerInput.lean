import Navier.ExactSumCapture.WorkerBounds

/-! Direct inputs and the full or half products of a face ledger.
Each finite term is a multiple of word 34 and below word 100. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

theorem real_bound (x : U64) (finite : exponent x < 2047) :
    |realValue x| ≤ 2 ^ 1024 := by
  have h : (signedWord x).natAbs ≤ 2 ^ 2098 := by
    have mag := (Navier.SourceProofs.Word.magnitude_bound x finite).le
    unfold signedWord
    split <;> simpa using mag
  have un : |(signedWord x : ℝ)| ≤ 2 ^ 2098 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  rw [← units_real, units, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_div, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^3278), abs_of_pos (by positivity : (0:ℝ) < 2^4352),
    div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right un (by positivity : (0:ℝ) ≤ 2^3278)).trans
  rw [← pow_add, ← pow_add]

theorem scale_bound (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    |realValue a * realValue b| ≤ 2 ^ 2048 := by
  rw [abs_mul, show (2048:ℕ) = 1024 + 1024 by decide, pow_add]
  exact mul_le_mul (real_bound a ha) (real_bound b hb) (abs_nonneg _) (by positivity)

inductive Entry
  | word (x : U64)
  | pair (x y : U64) (weight : kulisch.Weight)

namespace Entry

def finite : Entry → Prop
  | .word x => exponent x < 2047
  | .pair x y weight => (Contribution.pair x y weight).finite

def integer : Entry → ℤ
  | .word x => units x
  | .pair x y weight => (Contribution.pair x y weight).integer

def real : Entry → ℝ
  | .word x => realValue x
  | .pair x y weight => (Contribution.pair x y weight).real

def push (p : Plan) : Entry → Plan
  | .word x => p.add x
  | .pair x y weight => p.product (.pair x y weight)

theorem on_grid (e : Entry) (h : e.finite) : base ^ 34 ∣ e.integer := by
  have grid : base ^ 34 = 2 ^ 2176 := by decide
  rw [grid]
  cases e with
  | word x => exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (by decide : 2176 ≤ 3278)) _
  | pair x y weight =>
    obtain ⟨p, _, lo, _, eq⟩ := spec_imp_exists (pair_encoded x y weight h.1 h.2)
    rw [integer, Contribution.integer, ← eq, Int.mul_ediv_cancel _ (by positivity), encoded]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold position; omega)) _

theorem represents (e : Entry) (h : e.finite) : (e.integer : ℝ) / 2^4352 = e.real := by
  cases e with
  | word x => exact units_real x
  | pair x y weight =>
    obtain ⟨_, _, _, _, value⟩ := spec_imp_exists
      ((Contribution.pair x y weight).add_spec zeroWords empty initial h)
    exact value

theorem bound (e : Entry) (h : e.finite) : e.integer.natAbs ≤ 2 ^ 6400 := by
  have small : |e.real| ≤ 2 ^ 2048 := by
    cases e with
    | word x => exact (real_bound x h).trans (pow_le_pow_right₀ (by norm_num) (by decide))
    | pair x y weight =>
      rw [real, Contribution.real, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^discount weight)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (scale_bound x y h.1 h.2)
  rw [← e.represents h, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^4352),
    div_le_iff₀ (by positivity), ← pow_add, ← Int.cast_abs, ← Int.natCast_natAbs] at small
  exact_mod_cast small

end Entry


def Finite (xs : List Entry) : Prop := ∀ x ∈ xs, x.finite

def score (xs : List Entry) : ℝ := (xs.map Entry.real).sum

def batch (xs : List Entry) : Plan := xs.foldl Entry.push .zero

private theorem append_entries (xs : List Entry) (hf : Finite xs) (p : Plan) (hp : p.admitted) :
    let r := xs.foldl Entry.push p
    r.admitted ∧ r.terms = p.terms ++ xs.map Entry.integer ∧ r.real = p.real + score xs := by
  induction xs generalizing p with
  | nil => simp [hp, score]
  | cons x xs ih =>
    have head := hf x (by simp)
    have tail : Finite xs := fun y h => hf y (by simp [h])
    have ok : (x.push p).admitted := by cases x <;> exact ⟨hp, head⟩
    obtain ⟨admit, terms, value⟩ := ih tail (x.push p) ok
    refine ⟨admit, ?_, ?_⟩
    · rw [List.foldl_cons, terms]
      cases x <;> simp [Entry.push, Plan.terms, Entry.integer]
    · rw [List.foldl_cons, value]
      cases x <;> simp [Entry.push, Plan.real, Entry.real, score, add_assoc]

private theorem budget (xs : List Entry) (hf : Finite xs) :
    let zs := xs.map Entry.integer
    (zs.map Int.natAbs).sum ≤ xs.length * 2^6400 ∧ zs.sum.natAbs ≤ xs.length * 2^6400 ∧
    base^34 ∣ zs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := hf x (by simp)
    have hb := x.bound head
    obtain ⟨all, net, grid⟩ := ih (fun y h => hf y (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (xs.length * _)]
    exact ⟨Nat.add_le_add hb all, (Int.natAbs_add_le _ _).trans (Nat.add_le_add hb net),
      dvd_add (x.on_grid head) grid⟩

/-- The count alone suffices even for the least subnormal and largest
finite operands in the same batch. Empty and cancelling batches are valid. -/
theorem batch_spec (xs : List Entry) (hf : Finite xs) (count : xs.length < 2 ^ 64) :
    ∃ r, (batch xs).run = ok r ∧ Good r ∧ Interior r ∧
      amount r / 2^4352 = score xs ∧ |amount r| ≤ (xs.length : ℝ) * 2 ^ 6400 := by
  obtain ⟨adm, terms, val⟩ : (batch xs).admitted ∧ (batch xs).terms = xs.map Entry.integer ∧
      (batch xs).real = score xs := by
    simpa only [batch, Plan.terms, Plan.real, List.nil_append, zero_add] using
      append_entries xs hf .zero trivial
  obtain ⟨all, net, grid⟩ := budget xs hf
  have bound : xs.length * 2^6400 < 2^6464 := by
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right count (Nat.two_pow_pos _))
    rw [← pow_add]
  have safe : WithinCapacity (batch xs).terms := by
    rw [terms, WithinCapacity]
    exact all.trans_lt (bound.trans_le (by decide))
  obtain ⟨w, a, run, valid, eq⟩ := (batch xs).exact_sum adm safe
  have repr : (stored a w : ℝ) / 2^4352 = score xs := by
    rw [eq, Plan.denotes _ adm, val]
  rw [terms] at eq
  refine ⟨(w, a), run, valid, interior_of_amount _ valid ?_ ?_, repr, ?_⟩
  · exact eq.symm ▸ grid
  · exact eq.symm ▸ net.trans_lt bound
  · change |(stored a w : ℝ)| ≤ _
    rw [eq, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast net

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.scale_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.scale_bound

/-- info: 'Navier.ExactSumCapture.Worker.Entry.on_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Entry.on_grid

/-- info: 'Navier.ExactSumCapture.Worker.Entry.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Entry.bound

/-- info: 'Navier.ExactSumCapture.Worker.batch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.batch_spec

end Navier.ExactSumCapture
