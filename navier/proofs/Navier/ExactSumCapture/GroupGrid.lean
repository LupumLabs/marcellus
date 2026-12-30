import Navier.ExactSumCapture.FaceWork

/-! Placement of a grouped partial at its next scale. Even after
the third binary64 factor, the restricted RK weights leave ample room. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

def Represents (run : Result Acc) (x : ℝ) : Prop :=
  run ⦃ r => Good r ∧ amount r / 2^4352 = x ⦄

theorem Represents.agree {p q : Result Acc} {x : ℝ} (left : Represents p x)
    (right : Represents q x) :
    ∃ r, p = ok r ∧ q = ok r ∧ Good r ∧ amount r / 2^4352 = x := by
  obtain ⟨r, l, hr, er⟩ := spec_imp_exists left
  obtain ⟨s, u, hs, es⟩ := spec_imp_exists right
  have eq : amount r = amount s :=
    (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp (er.trans es.symm)
  obtain ⟨words, window⟩ := canonical_unique hr.1 hs.1 (Int.cast_injective (α := ℝ) eq)
  exact ⟨r, l, u.trans (congrArg ok (Prod.ext window words).symm), hr, er⟩

/-- A value on the grid of multiples of `2^(-n)`. -/
def OnGrid (n : ℕ) (x : ℝ) : Prop := ∃ k : ℤ, x * 2^n = k

namespace OnGrid

variable {x y : ℝ} {m n : ℕ}

theorem word (u : U64) : OnGrid 1074 (realValue u) := by
  refine ⟨signedWord u, ?_⟩
  simp only [realValue, rationalWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  exact div_mul_cancel₀ _ (by positivity)

theorem zero (n : ℕ) : OnGrid n 0 := ⟨0, by simp⟩

theorem add (hx : OnGrid n x) (hy : OnGrid n y) : OnGrid n (x+y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i+j, by rw [add_mul, hi, hj, Int.cast_add]⟩

theorem neg (hx : OnGrid n x) : OnGrid n (-x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨-i, by rw [neg_mul, hi, Int.cast_neg]⟩

theorem mul (hx : OnGrid m x) (hy : OnGrid n y) : OnGrid (m+n) (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i*j, by rw [Int.cast_mul, ← hi, ← hj, pow_add]; ac_rfl⟩

theorem sum {α : Type} (xs : List α) (f : α → ℝ) (hf : ∀ a, OnGrid n (f a)) :
    OnGrid n (xs.map f).sum := by
  induction xs with
  | nil => simpa using zero n
  | cons a xs ih => simpa only [List.map_cons, List.sum_cons] using (hf a).add ih

theorem divides {r : Acc} {k : ℕ} (hx : OnGrid n x)
    (eq : amount r / 2^4352 = x) (le : 64*k + n ≤ 4352) :
    base^k ∣ stored r.2 r.1 := by
  obtain ⟨i, hi⟩ := hx
  have repr : stored r.2 r.1 = i * 2^(4352-n) := by
    apply Int.cast_injective (α := ℝ)
    change amount r = _
    rw [(div_eq_iff (by positivity : (2:ℝ)^4352 ≠ 0)).mp eq, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, ← hi, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [repr, show base = (2:ℤ)^64 by decide, ← pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

end OnGrid

/-- The scale determines how much of the source may be occupied. -/
def Margin (a b : U64) (x : ℝ) : Prop :=
  ∀ s, kulisch.pair a b .Full = ok s → bounded s →
    ∃ m n lo hi : ℕ, OnGrid m x ∧ |x| ≤ 2^n ∧
      64*lo + m ≤ 4352 ∧ n + 4352 < 64*(hi+1) ∧
      0 ≤ s.exponent.val + 64 * (lo : ℤ) ∧ s.exponent.val + 64 * (hi : ℤ) ≤ 8447

theorem Margin.general {a b : U64} {x : ℝ} {m n : ℕ}
    (grid : OnGrid m x) (size : |x| ≤ 2^n) (low : m ≤ 2176) (high : n < 2176) :
    Margin a b x := by
  intro s _ hs
  obtain ⟨l, h⟩ := hs
  exact ⟨m, n, 34, 101, grid, size, by omega, by omega, by omega, by omega⟩

private theorem upper {r : Acc} {x : ℝ} {n hi : ℕ} (good : Good r)
    (live : r.1.lo.val ≤ r.1.hi.val) (eq : amount r / 2^4352 = x)
    (size : |x| ≤ 2^n) (high : n + 4352 < 64*(hi+1)) : r.1.hi.val ≤ hi := by
  have above : |amount r| < (base : ℝ)^(hi+1) := by
    rw [(div_eq_iff (by positivity : (2:ℝ)^4352 ≠ 0)).mp eq, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2^4352), show base = (2:ℤ)^64 by decide,
      Int.cast_pow, Int.cast_ofNat, ← pow_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right size (by positivity))
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) high
  have lower : (base:ℝ)^r.1.hi.val ≤ |amount r| := by
    unfold amount
    exact_mod_cast high_bound _ _ good.1 live
  by_contra! gt
  exact (not_le_of_gt (lower.trans_lt above))
    (pow_le_pow_right₀ (by unfold base; norm_num [Navier.UnitSignCapture.radix]) gt)

theorem scale_group (a b : U64) (x dst : Acc) (ha : exponent a < 2047)
    (hb : exponent b < 2047) (hx : Good x) (hd : Good dst)
    (margin : Margin a b (amount x / 2^4352))
    (staged : Room (realValue a * realValue b * amount x))
    (fits : Room (amount dst + realValue a * realValue b * amount x)) :
    scaleAdd a b x dst ⦃ r => Good r ∧
      amount r = amount dst + realValue a * realValue b * amount x ⦄ := by
  apply scaleAdd_ready a b x dst ha hb hx hd _ staged fits
  intro s run hs
  rcases hx.1.active with blank | live
  · intro i low high
    rw [blank] at low high
    have : empty.hi.val < empty.lo.val := by decide
    omega
  obtain ⟨m, n, lo, hi, grid, size, low, high, l, h⟩ := margin s run hs
  have left := low_bound _ _ hx.1 live.1 lo (grid.divides (r := x) rfl low)
  have right := upper hx live.1 rfl size high
  exact ready s x.2 x.1 hs hx (by omega) (by omega)

end Worker

/-- info: 'Navier.ExactSumCapture.Worker.Represents.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Represents.agree

/-- info: 'Navier.ExactSumCapture.Worker.OnGrid.divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.OnGrid.divides

/-- info: 'Navier.ExactSumCapture.Worker.Margin.general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Margin.general

/-- info: 'Navier.ExactSumCapture.Worker.scale_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.scale_group

end
end Navier.ExactSumCapture
