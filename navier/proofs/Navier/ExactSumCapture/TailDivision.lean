import Navier.ExactSumCapture.Borrow

/-! The exact fractional dividend survives high-to-low division.
A sticky output includes both the Euclidean and sub-unit remainders. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (magnitude Tail amount)
open Navier.UnitSignCapture (radix)

namespace Report

private theorem enough (q r d : ℕ) (small : d < 2^32) (rem : r < d)
    (large : 2^128 - 1 ≤ d*q+r) : radix ≤ q := by
  by_contra! lt
  have upper := Nat.mul_le_mul small.le (show q+1 ≤ radix from lt)
  rw [Nat.mul_succ] at upper
  unfold radix at upper
  omega

theorem fractional_divide (xs : Words) (t : I8) (u : ℝ) (d : U32)
    (large : 2^128 - 1 ≤ magnitude xs) (lo : 0 ≤ u) (hi : u < 1)
    (mark : t ≠ 0#i8 ↔ 0 < u) (pos : 0 < d.val) :
    ∃ ys sticky r, kulisch.divide xs d = ok (sticky, ys) ∧
      ys.val.length = xs.val.length ∧ Tail ys r (sticky || t != 0#i8) ∧
      (magnitude ys : ℝ) + r = (magnitude xs + u) / d.val := by
  obtain ⟨⟨sticky, ys⟩, call, width, n, rem, eq, hit⟩ := spec_imp_exists (divide_spec xs d pos)
  dsimp only at width eq hit
  have dp : (0 : ℝ) < d.val := by exact_mod_cast pos
  have room : (n : ℝ) + 1 ≤ d.val := by exact_mod_cast rem
  have ne : 0 < (n + u) / (d.val : ℝ) ↔ 0 < n ∨ 0 < u := by
    rw [lt_div_iff₀ dp, zero_mul, ← Nat.cast_pos (α := ℝ)]
    have : (0 : ℝ) ≤ n := by positivity
    constructor
    · exact fun h => or_iff_not_imp_left.mpr fun hn => by linarith
    · rintro (h | h) <;> linarith
  refine ⟨ys, sticky, (n + u) / (d.val : ℝ), call, width,
    ⟨⟨by positivity, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ dp, one_mul]
    linarith
  · rw [Bool.or_eq_true, bne_iff_ne, hit, mark, ne]
  · intro _
    exact enough _ n d.val d.hBounds rem (eq.symm ▸ large)
  · have value : (d.val : ℝ) * magnitude ys + n = magnitude xs := by exact_mod_cast eq
    rw [eq_div_iff dp.ne', add_mul, div_mul_cancel₀ _ dp.ne', ← value]
    ring

private theorem unpad (n m d : ℕ) (x q : ℝ) (e : ℤ)
    (eq : q = (((n : ℝ) * m * (radix : ℝ)^2) + x * m * 2^128) / d) :
    q * 2^(e - 128) = (n + x) * m * 2^e / d := by
  have unit : (radix : ℝ)^2 = 2^128 := by
    rw [radix, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [eq, unit, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (2 : ℝ)^(128 : ℤ) = 2^128 by norm_num]
  ring

theorem padded_divide (xs : Words) (a : U64) (out : Words) (t : I8) (neg : Bool) (x : ℝ) (d : U32)
    (room : out.val.length = xs.val.length + 4) (live : 0 < magnitude xs) (nz : 0 < a.val)
    (pert : Perturbation t neg (x * a.val * 2^128)) (pos : 0 < d.val) :
    ∃ product num ys sticky r, kulisch.padded_product xs a 1#u64 out = ok product ∧
      adjust product t neg = ok num ∧ kulisch.divide num d = ok (sticky, ys) ∧
      ys.val.length = xs.val.length + 4 ∧ Tail ys r (sticky || t != 0#i8) ∧
      ∀ shift : ℤ, amount ys (shift - 128) r =
        (magnitude xs + x) * a.val * 2^shift / d.val := by
  obtain ⟨product, mul, len, eq⟩ := spec_imp_exists (product_spec xs a 1#u64 out room)
  rw [show (1#u64).val = 1 by rfl, mul_one] at eq
  have big : 2^128 ≤ magnitude product := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos live nz)
  obtain ⟨num, u, step, size, large, low, high, mark, exactEq⟩ :=
    adjust_spec product t neg _ big pert
  obtain ⟨ys, extra, r, div, width, tail, value⟩ := fractional_divide num t u d large low high mark pos
  refine ⟨product, num, ys, extra, r, mul, step, div, width.trans (size.trans len), tail, ?_⟩
  intro shift
  rw [exactEq, eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at value
  exact unpad _ _ _ x _ shift value

end Report

/-- info: 'Navier.ExactSumCapture.Report.fractional_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.fractional_divide

/-- info: 'Navier.ExactSumCapture.Report.padded_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.padded_divide

end
end Navier.ExactSumCapture
