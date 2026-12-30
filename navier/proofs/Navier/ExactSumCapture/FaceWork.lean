import Navier.ExactSumCapture.Face

/-! A work term can have its own face velocity and its own RK weight.
The limits on terms per face and faces per ledger imply every
intermediate capacity bound, even for a very unbalanced worker tree. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

structure Work where
  face : Face
  weight : U64
  speed : U64
  terms : face.size < 2^64
  finite : face.finite
  weightFinite : exponent weight < 2047
  speedFinite : exponent speed < 2047

namespace Work

def power (w : Work) : ℝ :=
  realValue w.weight * w.face.acceleration * realValue w.speed

def apply (w : Work) (dst : Acc) : Result Acc := do
  let source ← w.face.run
  scaleAdd w.weight w.speed source dst

theorem budget {z : ℝ} {n : ℕ} (count : n < 2^64)
    (bound : |z| ≤ (n : ℝ) * 2^8512) : Room z := by
  have hn : (n : ℝ) < 2^64 := by exact_mod_cast count
  have top : (base : ℝ) ^ 135 = 2 ^ 8640 := by
    unfold base radix
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [Room, top]
  apply bound.trans_lt
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hn (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem apply_spec (w : Work) (dst : Acc) (ok : Good dst) {n : ℕ}
    (count : n + 1 < 2^64) (bound : |amount dst| ≤ (n : ℝ) * 2^8512) :
    w.apply dst ⦃ r => Good r ∧ |amount r| ≤ ((n + 1 : ℕ) : ℝ) * 2^8512 ∧
      amount r / 2^4352 = amount dst / 2^4352 + w.power ⦄ := by
  obtain ⟨x, run, good, interior, small, value⟩ :=
    spec_imp_exists (w.face.face_spec w.finite w.terms)
  let v := realValue w.weight * realValue w.speed * amount x
  have single : |v| ≤ 2^8512 := by
    unfold v
    rw [abs_mul]
    apply (mul_le_mul (scale_bound _ _ w.weightFinite w.speedFinite)
      small (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
  have size : |amount dst + v| ≤ ((n + 1 : ℕ) : ℝ) * 2^8512 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add bound single)
  have room : Room v := budget (n := 1) (by decide) (by simpa using single)
  obtain ⟨r, call, valid, eq⟩ := spec_imp_exists (scaleAdd_spec w.weight w.speed x dst
    w.weightFinite w.speedFinite good ok interior room (budget count size))
  simp only [apply, run, bind_tc_ok, call, spec_ok]
  rw [eq, add_div, mul_div_assoc, value, power]
  exact ⟨valid, size, by ac_rfl⟩

end Work

/-- A serial visit appends to a worker. Pool reductions combine
disjoint visits in any order, including empty workers. -/
inductive Ledger where
  | zero
  | add (p : Ledger) (w : Work)
  | merge (p q : Ledger)

namespace Ledger

def items : Ledger → List Work
  | zero => []
  | add p w => p.items ++ [w]
  | merge p q => p.items ++ q.items

def run : Ledger → Result Acc
  | zero => ok (empty, zeroWords)
  | add p w => do
    let r ← p.run
    w.apply r
  | merge p q => do
    let x ← p.run
    let y ← q.run
    kulisch.merge x.2 x.1 y.2 y.1 false

def power (p : Ledger) : ℝ := (p.items.map Work.power).sum

theorem ledger (p : Ledger) (count : p.items.length < 2^64) :
    p.run ⦃ r => Good r ∧ |amount r| ≤ (p.items.length : ℝ) * 2^8512 ∧
      amount r / 2^4352 = p.power ⦄ := by
  induction p with
  | zero =>
    rw [run, spec_ok]
    refine ⟨initial, ?_⟩
    simp [power, items, amount, empty_value initial.1]
  | add p w ih =>
    rw [items, List.length_append, List.length_singleton] at count
    obtain ⟨x, run, good, size, eq⟩ := spec_imp_exists (ih (by omega))
    obtain ⟨r, call, ok, bound, val⟩ := spec_imp_exists (w.apply_spec x good count size)
    rw [eq] at val
    simp only [Ledger.run, run, bind_tc_ok, call, spec_ok, items, List.length_append,
      List.length_singleton, power, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    exact ⟨ok, bound, val⟩
  | merge p q ihp ihq =>
    rw [items, List.length_append] at count
    obtain ⟨x, left, gx, bx, ex⟩ := spec_imp_exists (ihp (by omega))
    obtain ⟨y, right, gy, by', ey⟩ := spec_imp_exists (ihq (by omega))
    have cost : |amount x + amount y| ≤ ((p.items.length + q.items.length : ℕ) : ℝ) * 2^8512 := by
      rw [Nat.cast_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add bx by')
    obtain ⟨r, call, ok, eq⟩ := spec_imp_exists (merge_amount x y gx gy (Work.budget count cost))
    simp only [sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    simp only [run, left, right, bind_tc_ok, call, spec_ok, items, List.length_append,
      eq, add_div, ex, ey, power, List.map_append, List.sum_append]
    exact ⟨ok, cost, trivial⟩

/-- A change of worker count, visit order, or grouping cannot affect
even the window metadata. Exact equality of the real work suffices. -/
theorem agree (p q : Ledger) (hp : p.items.length < 2^64) (hq : q.items.length < 2^64)
    (same : p.power = q.power) :
    ∃ r, p.run = ok r ∧ q.run = ok r ∧ Good r ∧ amount r / 2^4352 = p.power := by
  obtain ⟨x, left, gx, _, ex⟩ := spec_imp_exists (p.ledger hp)
  obtain ⟨y, right, gy, _, ey⟩ := spec_imp_exists (q.ledger hq)
  have value : amount x = amount y := (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp
    (ex.trans (same.trans ey.symm))
  obtain ⟨words, window⟩ := canonical_unique gx.1 gy.1 (Int.cast_injective (α := ℝ) value)
  exact ⟨x, left, right.trans (congrArg ok (Prod.ext window words).symm), gx, ex⟩

theorem permutation (p q : Ledger) (count : p.items.length < 2^64)
    (perm : p.items.Perm q.items) :
    ∃ r, p.run = ok r ∧ q.run = ok r ∧ Good r ∧ amount r / 2^4352 = p.power :=
  agree p q count (perm.length_eq ▸ count) (perm.map Work.power).sum_eq

end Ledger

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.Work.apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Work.apply_spec

/-- info: 'Navier.ExactSumCapture.Worker.Ledger.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Ledger.ledger

/-- info: 'Navier.ExactSumCapture.Worker.Ledger.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Ledger.agree

/-- info: 'Navier.ExactSumCapture.Worker.Ledger.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Ledger.permutation

end Navier.ExactSumCapture
