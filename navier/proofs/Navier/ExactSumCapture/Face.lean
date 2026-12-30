import Navier.ExactSumCapture.WorkerPartition

/-! One source for a spatial work term. A signed merge can remove
a common walled offset formed from another face. The budget counts
both inputs even when they cancel. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

def integer (x : Acc) : ℤ := stored x.2 x.1

/-- A partial built from at most `n` words or full or half pairs. -/
structure Prepared (x : Acc) (n : ℕ) : Prop where
  good : Good x
  grid : base^34 ∣ integer x
  size : (integer x).natAbs ≤ n * 2^6400

private theorem score_units (xs : List Entry) (finite : Finite xs) :
    (((xs.map Entry.integer).sum : ℤ) : ℝ) / 2^4352 = score xs := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    have tail := ih (fun y h => finite y (by simp [h]))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, x.represents (finite x (by simp)),
      tail, score]

theorem prepare (xs : List Entry) (finite : Finite xs) (count : xs.length < 2^64) :
    (batch xs).run ⦃ r => Prepared r xs.length ∧ amount r / 2^4352 = score xs ⦄ := by
  obtain ⟨r, run, ok, _, repr, small⟩ := batch_spec xs finite count
  have eq : integer r = (xs.map Entry.integer).sum := by
    apply Int.cast_injective (α := ℝ)
    apply (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp
    exact repr.trans (score_units xs finite).symm
  rw [run, spec_ok]
  refine ⟨⟨ok, ?_, ?_⟩, repr⟩
  · rw [eq]
    exact List.dvd_sum (fun z hz => by
      obtain ⟨x, h, rfl⟩ := List.mem_map.mp hz
      exact x.on_grid (finite x h))
  · change |(integer r : ℝ)| ≤ _ at small
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at small
    exact_mod_cast small

theorem source_bound {x : Acc} {n : ℕ} (p : Prepared x n) (small : n < 2^64) :
    (integer x).natAbs < 2^6464 := by
  refine p.size.trans_lt ?_
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _))
  rw [← pow_add]

/-- The combined acceleration may use a different pressure reference
from the individual works. In both cases the same grid suffices. -/
theorem combine {x y : Acc} {m n : ℕ} (left : Prepared x m) (right : Prepared y n)
    (small : m + n < 2^64) (subtract : Bool) :
    kulisch.merge x.2 x.1 y.2 y.1 subtract ⦃ r => Prepared r (m+n) ∧
      amount r = amount x + (direction subtract : ℝ) * amount y ⦄ := by
  obtain ⟨r, run, canon, eq⟩ := spec_imp_exists (merge_spec _ _ _ _ subtract left.good right.good)
  change integer r = integer x + direction subtract * integer y at eq
  have size : (integer r).natAbs ≤ (m+n) * 2^6400 := by
    rw [eq, Nat.add_mul]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, show (direction subtract).natAbs = 1 by cases subtract <;> decide, one_mul]
    exact Nat.add_le_add left.size right.size
  have fits : Fits (integer r) := by
    apply size.trans_lt
    exact (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)).trans_le (by decide)
  rw [run, spec_ok]
  refine ⟨⟨⟨canon, (guard_iff _ _ canon).mpr fits⟩, ?_, size⟩, ?_⟩
  · rw [eq]
    exact dvd_add left.grid (dvd_mul_of_dvd_right right.grid _)
  · change (integer r : ℝ) = (integer x : ℝ) + _ * (integer y : ℝ)
    rw [eq, Int.cast_add, Int.cast_mul]


/-- `push_exact` builds the three work terms independently. Its total
can merge them and remove a fourth term formed from another face. -/
inductive Face where
  | entries (xs : List Entry)
  | merge (x y : Face) (subtract : Bool)

namespace Face

def size : Face → ℕ
  | entries xs => xs.length
  | merge x y _ => x.size + y.size

def finite : Face → Prop
  | entries xs => Finite xs
  | merge x y _ => x.finite ∧ y.finite

def acceleration : Face → ℝ
  | entries xs => score xs
  | merge x y subtract => x.acceleration + (direction subtract : ℝ) * y.acceleration

def run : Face → Result Acc
  | entries xs => (batch xs).run
  | merge x y subtract => do
    let a ← x.run
    let b ← y.run
    kulisch.merge a.2 a.1 b.2 b.1 subtract

theorem prepare_spec (x : Face) (hf : x.finite) (count : x.size < 2^64) :
    x.run ⦃ r => Prepared r x.size ∧ amount r / 2^4352 = x.acceleration ⦄ := by
  induction x with
  | entries xs => exact prepare xs hf count
  | merge x y subtract ihx ihy =>
    rw [size] at count
    obtain ⟨u, left, hx, ex⟩ := spec_imp_exists (ihx hf.1 (by omega))
    obtain ⟨v, right, hy, ey⟩ := spec_imp_exists (ihy hf.2 (by omega))
    obtain ⟨r, call, ok, eq⟩ := spec_imp_exists (combine hx hy count subtract)
    simp only [run, size, left, right, bind_tc_ok, call, spec_ok, acceleration]
    exact ⟨ok, by rw [eq, add_div, ex, mul_div_assoc, ey]⟩

theorem face_spec (x : Face) (hf : x.finite) (count : x.size < 2^64) :
    x.run ⦃ r => Good r ∧ Interior r ∧ |amount r| ≤ 2^6464 ∧
      amount r / 2^4352 = x.acceleration ⦄ := by
  obtain ⟨r, call, ok, eq⟩ := spec_imp_exists (x.prepare_spec hf count)
  have small := source_bound ok count
  rw [call, spec_ok]
  refine ⟨ok.good, interior_of_amount r ok.good ok.grid small, ?_, eq⟩
  change |(integer r : ℝ)| ≤ _
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast small.le

end Face

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.prepare

/-- info: 'Navier.ExactSumCapture.Worker.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.combine

/-- info: 'Navier.ExactSumCapture.Worker.Face.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.prepare_spec

/-- info: 'Navier.ExactSumCapture.Worker.Face.face_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.face_spec

end Navier.ExactSumCapture
