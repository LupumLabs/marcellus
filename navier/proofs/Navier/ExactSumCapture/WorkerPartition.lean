import Navier.ExactSumCapture.WorkerInput

/-! Automatic placement and capacity for two-scale face ledgers.
The budget counts entries across all workers, including empty blocks. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

def produce : List (List Entry) → Result (List Acc)
  | [] => ok []
  | block :: rest => do
    let part ← (batch block).run
    let parts ← produce rest
    ok (part :: parts)

def reduce (a b : U64) (dst : Acc) (blocks : List (List Entry)) : Result Acc := do
  let xs ← produce blocks
  collect a b dst xs

private theorem scale_cost (f : ℝ) (hf : |f| ≤ 2 ^ 2048)
    (x : Acc) (n : ℕ) (small : |amount x| ≤ (n : ℝ) * 2 ^ 6400) :
    |f * amount x| ≤ (n : ℝ) * 2 ^ 8448 := by
  rw [abs_mul]
  apply (mul_le_mul hf small (abs_nonneg _) (by positivity)).trans
  rw [mul_left_comm, ← pow_add]

/-- Account for the term magnitudes once, including the sum of the
absolute values of all workers that are still to run. -/
theorem blocks_spec (f : ℝ) (hf : |f| ≤ 2^2048) (z : ℝ) (blocks : List (List Entry))
    (finite : Finite blocks.flatten) (count : blocks.flatten.length < 2^64)
    (budget : |z| + (blocks.flatten.length : ℝ) * 2^8448 < (base : ℝ)^135) :
    ∃ xs, produce blocks = ok xs ∧ Admissible f z xs ∧ sum xs / 2^4352 = score blocks.flatten := by
  induction blocks generalizing z with
  | nil => exact ⟨[], rfl, trivial, by simp [sum, score]⟩
  | cons block rest ih =>
    rw [List.flatten_cons] at finite count budget ⊢
    rw [List.length_append] at count
    rw [List.length_append, Nat.cast_add, add_mul, ← add_assoc] at budget
    have here : Finite block := fun x h => finite x (List.mem_append_left _ h)
    have there : Finite rest.flatten := fun x h => finite x (List.mem_append_right _ h)
    obtain ⟨x, call, good, inside, eq, small⟩ := batch_spec block here (by omega)
    have cost := scale_cost f hf x block.length small
    have now : |z| + |f * amount x| < (base : ℝ)^135 := by
      apply lt_of_le_of_lt _ budget
      exact (add_le_add_right cost _).trans (le_add_of_nonneg_right (by positivity))
    have next : |z + f * amount x| + (rest.flatten.length : ℝ) * 2^8448 < (base : ℝ)^135 := by
      apply lt_of_le_of_lt _ budget
      exact add_le_add_left ((abs_add_le _ _).trans (add_le_add_right cost _)) _
    obtain ⟨xs, calls, valid, value⟩ := ih (z + f * amount x) there (by omega) next
    refine ⟨x :: xs, by simp only [produce, call, calls, bind_tc_ok],
      ⟨good, inside, lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) now,
        lt_of_le_of_lt (abs_add_le _ _) now, valid⟩, ?_⟩
    rw [sum, List.map_cons, List.sum_cons, add_div, eq]
    rw [sum] at value
    simp only [value, score, List.map_append, List.sum_append]

private theorem enough (dst : Acc) (small : |amount dst| ≤ 2^8512)
    (n : ℕ) (count : n < 2^64) :
    |amount dst| + (n : ℝ) * 2^8448 < (base : ℝ)^135 := by
  have size : (n : ℝ) < 2^64 := by exact_mod_cast count
  apply lt_of_lt_of_le (add_lt_add_of_le_of_lt small
    (mul_lt_mul_of_pos_right size (by positivity : (0:ℝ) < 2^8448)))
  rw [← pow_add, show (64 + 8448 : ℕ) = 8512 by decide, ← two_mul, ← pow_succ']
  have top : (base : ℝ) ^ 135 = 2 ^ 8640 := by
    unfold base radix
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [top]
  exact pow_le_pow_right₀ (by norm_num) (by decide)


theorem reduce_spec (a b : U64) (dst : Acc) (blocks : List (List Entry))
    (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hd : Good dst) (small : |amount dst| ≤ 2^8512)
    (finite : Finite blocks.flatten) (count : blocks.flatten.length < 2^64) :
    reduce a b dst blocks ⦃ r => Good r ∧ amount r / 2^4352 =
      amount dst / 2^4352 + realValue a * score blocks.flatten * realValue b ⦄ := by
  obtain ⟨xs, parts, valid, eq⟩ := blocks_spec _ (scale_bound a b ha hb) _ blocks finite count
    (enough dst small _ count)
  obtain ⟨r, call, good, value⟩ := spec_imp_exists (collect_spec a b dst xs ha hb hd valid)
  simp only [reduce, parts, bind_tc_ok, call, spec_ok]
  refine ⟨good, ?_⟩
  rw [value, add_div, ← eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  ac_rfl

def fromWord (initial a b : U64) (blocks : List (List Entry)) : Result Acc := do
  let dst ← (batch [.word initial]).run
  reduce a b dst blocks

theorem fromWord_spec (initial a b : U64) (blocks : List (List Entry))
    (hi : exponent initial < 2047) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (finite : Finite blocks.flatten) (count : blocks.flatten.length < 2^64) :
    fromWord initial a b blocks ⦃ r => Good r ∧ amount r / 2^4352 =
      realValue initial + realValue a * score blocks.flatten * realValue b ⦄ := by
  have one : Finite [.word initial] := by
    intro x h
    rw [List.mem_singleton] at h
    subst x
    exact hi
  obtain ⟨dst, start, hd, _, repr, small⟩ := batch_spec _ one (by rw [List.length_singleton]; decide)
  simp only [List.length_singleton, Nat.cast_one, one_mul] at small
  simp only [score, List.map_singleton, List.sum_singleton, Entry.real] at repr
  have spec := reduce_spec a b dst blocks ha hb hd
    (small.trans (pow_le_pow_right₀ (by norm_num) (by decide))) finite count
  rw [repr] at spec
  simp only [fromWord, start, bind_tc_ok]
  exact spec

/-- One serial batch or any permutation and partition, with the two
scale factors in either order. There is no per-worker fit hypothesis. -/
theorem partition_invariant (initial a b : U64) (entries : List Entry) (blocks : List (List Entry))
    (hi : exponent initial < 2047) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (finite : Finite entries) (count : entries.length < 2^64) (perm : entries.Perm blocks.flatten) :
    ∃ r, fromWord initial a b [entries] = ok r ∧ fromWord initial b a blocks = ok r ∧
      Good r ∧ amount r / 2^4352 =
        realValue initial + realValue a * score entries * realValue b := by
  obtain ⟨r, left, valid, lhs⟩ := spec_imp_exists (fromWord_spec initial a b [entries]
    hi ha hb (by simpa using finite) (by simpa using count))
  obtain ⟨s, right, good, rhs⟩ := spec_imp_exists (fromWord_spec initial b a blocks hi hb ha
    (fun x hx => finite x (perm.mem_iff.mpr hx)) (by rw [← perm.length_eq]; exact count))
  have equal : score entries = score blocks.flatten := (perm.map Entry.real).sum_eq
  simp only [List.flatten_singleton] at lhs
  have repr : amount r / 2^4352 = amount s / 2^4352 := by
    rw [lhs, rhs, equal]
    congr 1
    ac_rfl
  have amounts : amount r = amount s := (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp repr
  obtain ⟨words, window⟩ := canonical_unique valid.1 good.1 (Int.cast_injective (α := ℝ) amounts)
  exact ⟨r, left, right.trans (congrArg ok (Prod.ext window words).symm), valid, lhs⟩

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.blocks_spec

/-- info: 'Navier.ExactSumCapture.Worker.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.reduce_spec

/-- info: 'Navier.ExactSumCapture.Worker.fromWord_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.fromWord_spec

/-- info: 'Navier.ExactSumCapture.Worker.partition_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.partition_invariant

end Navier.ExactSumCapture
