import Navier.ExactSumCapture.RateOrder
import Navier.ExactSumCapture.Order

/-! Exact insertion of a weighted significand relative to the
smallest power in the retained group. The upper and lower range
errors of the general insertion kernel are unreachable here. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Term)
open Navier.UnitSignCapture (radix)

namespace Stage

def spacing (p : I32) : ℝ := 2^(p.val - 52)

theorem spacing_pos (p : I32) : 0 < spacing p := zpow_pos (by norm_num) _

/-- The stored quantity is an integer number of group units, including
after cancellation. The bound covers each intermediate sum. -/
structure Holds (r : Window × Storage) (p : I32) (x : ℝ) (n : ℕ) : Prop where
  good : Valid r.2 r.1
  exact : ∃ z : ℤ, stored r.2 r.1 = z * 2^4352 ∧ z.natAbs ≤ n * 2^725 ∧ x = z * spacing p

theorem start (p : I32) : Holds (empty, zeroWords) p 0 0 :=
  ⟨initial, 0, by simpa using empty_value initial.1, by simp, by simp⟩

theorem Holds.is_empty {r : Window × Storage} {p : I32} {x : ℝ} {n : ℕ}
    (h : Holds r p x n) :
    kulisch.Window.is_empty r.1 = ok (decide (x = 0)) := by
  obtain ⟨z, eq, _, real⟩ := h.exact
  have iff : r.1.lo > r.1.hi ↔ x = 0 := by
    rw [← stored_zero h.good.1, eq, real]
    simp [mul_eq_zero, (spacing_pos p).ne']
  simp only [kulisch.Window.is_empty, iff]

theorem Holds.cleared {r : Window × Storage} {p : I32} {n : ℕ} (h : Holds r p 0 n) :
    r = (empty, zeroWords) := by
  obtain ⟨z, eq, _, real⟩ := h.exact
  have zero : z = 0 := by simpa [(spacing_pos p).ne'] using real.symm
  have same : stored r.2 r.1 = stored zeroWords empty := by
    rw [eq, zero, zero_mul, empty_value initial.1]
  obtain ⟨words, window⟩ := canonical_unique h.good.1 initial.1 same
  exact Prod.ext window words

theorem units_abs (t : Term) : (units t).natAbs = t.units.val := by
  unfold units direction
  split <;> simp

private theorem inserted (r : Window × Storage) (valid : Valid r.2 r.1)
    (t : Term) (p : I32) (le : p.val ≤ t.power.val) (gap : t.power.val - p.val ≤ 640) :
    kulisch.add_term r.2 r.1 t p ⦃ v => Canonical v.2 v.1 ∧
      stored v.2 v.1 = stored r.2 r.1 + units t * 2^(t.power.val - p.val).toNat * 2^4352 ⦄ := by
  obtain ⟨hi, shift, _, cast, split⟩ := halves t.units
  obtain ⟨e, sub, diff⟩ := spec_imp_exists
    (I32.sub_spec (x := t.power) (y := p) (by scalar_tac) (by scalar_tac))
  let product : kulisch.Product 2#usize :=
    ⟨Array.make 2#usize [UScalar.cast .U64 t.units, UScalar.cast .U64 hi], e, t.negative⟩
  have exactDigits : digits product = t.units.val := by
    change 0 + (UScalar.cast .U64 t.units).val * radix^0 +
      (UScalar.cast .U64 hi).val * radix^1 = _
    simpa [cast] using split
  have range : 0 ≤ product.exponent.val ∧ product.exponent.val ≤ 640 := by
    change 0 ≤ e.val ∧ e.val ≤ 640
    omega
  obtain ⟨⟨tag, xs⟩, run, w, result, canonical, eq⟩ :=
    spec_imp_exists (insert_spec r.2 r.1 product valid (by decide) (by omega)
      (by change position product.exponent / 64 + 3 ≤ 135; unfold position; omega))
  change tag = .Stored w at result
  subst tag
  have call : kulisch.add_term r.2 r.1 t p = ok (w, xs) := by
    simp only [placed, product] at run
    simp! only [kulisch.add_term, lift, shift, sub, run, bind_tc_ok]
  rw [call, spec_ok]
  refine ⟨canonical, ?_⟩
  have pos : position product.exponent = (t.power.val - p.val).toNat + 4352 := by
    change (e.val + 4352).toNat = _
    omega
  rw [eq, encoded, coefficient, exactDigits, pos, pow_add, ← mul_assoc]
  rfl

theorem add_term {r : Window × Storage} {p : I32} {x : ℝ} {n : ℕ}
    (h : Holds r p x n) (count : n < 3) (t : Term) (ht : Bounded t)
    (le : p.val ≤ t.power.val) (gap : t.power.val - p.val ≤ 640) :
    kulisch.add_term r.2 r.1 t p ⦃ v => Holds v p (x + value t) (n + 1) ⦄ := by
  obtain ⟨z, eq, bound, real⟩ := h.exact
  obtain ⟨v, run, canonical, valueEq⟩ := spec_imp_exists (inserted r h.good t p le gap)
  let shift := (t.power.val - p.val).toNat
  let add := units t * 2^shift
  have size : add.natAbs ≤ 2^725 := by
    unfold add
    rw [Int.natAbs_mul, units_abs, Int.natAbs_pow, show (725 : ℕ) = 85 + 640 by rfl, pow_add]
    exact Nat.mul_le_mul ht.small.le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show shift ≤ 640 by unfold shift; omega))
  have small : (z + add).natAbs ≤ (n+1) * 2^725 := by
    rw [Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add bound size)
  have total : stored v.2 v.1 = (z + add) * 2^4352 := by
    rw [valueEq, eq, add_mul]
  rw [run, spec_ok]
  refine ⟨⟨canonical, (guard_iff _ _ canonical).mpr ?_⟩, z + add, total, small, ?_⟩
  · rw [Fits, total, Int.natAbs_mul, Int.natAbs_pow]
    have limit : (z + add).natAbs ≤ 3 * 2^725 := small.trans (Nat.mul_le_mul_right _ count)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ limit) (by decide)
  · rw [real, Int.cast_add, add_mul]
    congr 1
    simp only [add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, value, spacing,
      ← zpow_natCast, shift, Int.toNat_of_nonneg (sub_nonneg.mpr le)]
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    omega

theorem pair_at {a b : Term} (p : I32) (ha : Bounded a) (hb : Bounded b)
    (order : b.power.val ≤ a.power.val) (le : p.val ≤ b.power.val)
    (gap : a.power.val - p.val ≤ 640) :
    kulisch.pair_at zeroWords a b p ⦃ v => Holds v p (value a + value b) 2 ⦄ := by
  obtain ⟨⟨w, xs⟩, first, h⟩ := spec_imp_exists
    (add_term (start p) (by decide) a ha (by omega) gap)
  obtain ⟨v, second, h'⟩ := spec_imp_exists (add_term h (by decide) b hb le (by omega))
  dsimp only at first second
  simp! only [kulisch.pair_at, empty_call, first, second, bind_tc_ok, spec_ok]
  rwa [zero_add] at h'

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.Holds.cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.Holds.cleared

/-- info: 'Navier.ExactSumCapture.Stage.add_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.add_term

/-- info: 'Navier.ExactSumCapture.Stage.pair_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.pair_at

end
end Navier.ExactSumCapture
