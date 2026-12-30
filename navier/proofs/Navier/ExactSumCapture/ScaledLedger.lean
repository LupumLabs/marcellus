import Navier.ExactSumCapture.ScaledLoop

/-! Scaling a list of finite worker results into a common destination.
The bound covers both the staged product and the running total. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

abbrev Acc := Window × Storage

def Good (x : Acc) : Prop := Valid x.2 x.1

def amount (x : Acc) : ℝ := (stored x.2 x.1 : ℝ)

def Interior (x : Acc) : Prop := 34 ≤ x.1.lo.val ∧ x.1.hi.val ≤ 101

/-- The finite adapter skips both signs of zero, as does the Rust method. -/
def scaleAdd (a b : U64) (x dst : Acc) : Result Acc := do
  if realValue a = 0 ∨ realValue b = 0 then ok dst
  else
    let s ← kulisch.pair a b .Full
    applyScale s x.2 x.1 dst.2 dst.1

theorem scaleAdd_ready (a b : U64) (x dst : Acc)
    (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hx : Good x) (hd : Good dst)
    (place : ∀ s, kulisch.pair a b .Full = ok s → bounded s → Ready s x.2 x.1)
    (staged : Room (realValue a * realValue b * amount x))
    (fits : Room (amount dst + realValue a * realValue b * amount x)) :
    scaleAdd a b x dst ⦃ r => Good r ∧
      amount r = amount dst + realValue a * realValue b * amount x ⦄ := by
  rw [scaleAdd]
  split
  next zero =>
    rw [spec_ok]
    refine ⟨hd, ?_⟩
    rcases zero with h | h <;> simp [h]
  next =>
    obtain ⟨s, run, hs, eq⟩ := spec_imp_exists (factor_pair a b ha hb)
    have prepared := place s run hs
    simp only [run, bind_tc_ok]
    rw [← eq] at staged fits ⊢
    exact apply_spec s x.2 x.1 dst.2 dst.1 hs hx hd prepared staged fits

theorem scaleAdd_spec (a b : U64) (x dst : Acc)
    (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hx : Good x) (hd : Good dst) (inside : Interior x)
    (staged : Room (realValue a * realValue b * amount x))
    (fits : Room (amount dst + realValue a * realValue b * amount x)) :
    scaleAdd a b x dst ⦃ r => Good r ∧
      amount r = amount dst + realValue a * realValue b * amount x ⦄ := by
  apply scaleAdd_ready a b x dst ha hb hx hd _ staged fits
  intro s _ hs
  exact ready s x.2 x.1 hs hx
    (by have := hs.1; have := inside.1; omega)
    (by have := hs.2; have := inside.2; omega)

def Admissible (f : ℝ) : ℝ → List Acc → Prop
  | _, [] => True
  | z, x :: xs => Good x ∧ Interior x ∧ Room (f * amount x) ∧
      Room (z + f * amount x) ∧ Admissible f (z + f * amount x) xs

def collect (a b : U64) : Acc → List Acc → Result Acc
  | dst, [] => ok dst
  | dst, x :: xs => do
    let next ← scaleAdd a b x dst
    collect a b next xs

def sum (xs : List Acc) : ℝ := (xs.map amount).sum

theorem collect_spec (a b : U64) (dst : Acc) (xs : List Acc)
    (ha : exponent a < 2047) (hb : exponent b < 2047) (hd : Good dst)
    (okList : Admissible (realValue a * realValue b) (amount dst) xs) :
    collect a b dst xs ⦃ r => Good r ∧
      amount r = amount dst + realValue a * realValue b * sum xs ⦄ := by
  induction xs generalizing dst with
  | nil => simpa [collect, sum] using hd
  | cons x xs ih =>
    obtain ⟨hx, inside, staged, fits, tail⟩ := okList
    obtain ⟨next, call, valid, eq⟩ := spec_imp_exists
      (scaleAdd_spec a b x dst ha hb hx hd inside staged fits)
    have spec := ih next valid (eq.symm ▸ tail)
    rw [eq] at spec
    simp only [collect, call, bind_tc_ok, sum, List.map_cons, List.sum_cons, mul_add, ← add_assoc]
    exact spec


/-- Different partitions and orders may have different staged values.
Once both fit, equality holds for the entire array and window. -/
theorem regroup (a b : U64) (dst : Acc) (xs ys : List Acc)
    (ha : exponent a < 2047) (hb : exponent b < 2047) (hd : Good dst)
    (left : Admissible (realValue a * realValue b) (amount dst) xs)
    (right : Admissible (realValue a * realValue b) (amount dst) ys)
    (eq : sum xs = sum ys) :
    ∃ r, collect a b dst xs = ok r ∧ collect a b dst ys = ok r ∧ Good r ∧
      amount r / 2^4352 = amount dst / 2^4352 + realValue a * (sum xs / 2^4352) * realValue b := by
  obtain ⟨r, l, hr, er⟩ := spec_imp_exists (collect_spec a b dst xs ha hb hd left)
  obtain ⟨s, u, hs, es⟩ := spec_imp_exists (collect_spec a b dst ys ha hb hd right)
  have same : amount r = amount s := by rw [er, es, eq]
  have equal : r = s := by
    obtain ⟨words, window⟩ := canonical_unique hr.1 hs.1 (Int.cast_injective (α := ℝ) same)
    exact Prod.ext window words
  refine ⟨r, l, u.trans (congrArg ok equal.symm), hr, ?_⟩
  rw [er, add_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  ac_rfl

theorem merge_amount (x y : Acc) (hx : Good x) (hy : Good y)
    (room : Room (amount x + amount y)) :
    kulisch.merge x.2 x.1 y.2 y.1 false ⦃ r => Good r ∧ sum [r] = sum [x, y] ⦄ := by
  obtain ⟨r, call, canon, eq⟩ :=
    spec_imp_exists (merge_spec x.2 y.2 x.1 y.1 false hx hy)
  have adds : amount r = amount x + amount y := by
    simp only [amount, eq, show direction false = 1 by rfl, one_mul, Int.cast_add]
  rw [← adds] at room
  rw [call, spec_ok]
  exact ⟨⟨canon, (guard_iff _ _ canon).mpr ((room_iff _).mp room)⟩, by simp [sum, adds]⟩

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.scaleAdd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.scaleAdd_spec

/-- info: 'Navier.ExactSumCapture.Worker.collect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.collect_spec

/-- info: 'Navier.ExactSumCapture.Worker.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.regroup

/-- info: 'Navier.ExactSumCapture.Worker.merge_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.merge_amount

end Navier.ExactSumCapture
