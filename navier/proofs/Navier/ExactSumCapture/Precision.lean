import Navier.ExactSumCapture.PaddedProduct
import Navier.ExactSumCapture.Divide
import Navier.ExactRoundCapture.Limbs

/-! The padded quotient has enough significant bits for the single binary64 conversion. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix)
open Navier.ExactRoundCapture (magnitude amount Tail)

namespace Report

/-- A nonzero product shifted two words left and divided by any
nonzero u32 leaves at least 97 significant bits. -/
theorem deep (n q r d : ℕ) (small : d < 2^32) (rem : r < d)
    (eq : d * q + r = n * radix^2) (pos : 0 < n) : 2^96 ≤ q := by
  have lo : radix^2 ≤ n * radix^2 := Nat.le_mul_of_pos_left _ pos
  have hi : n * radix^2 < d * (q+1) := by
    rw [← eq, Nat.mul_succ]
    exact Nat.add_lt_add_left rem _
  by_contra! lt
  have bound := Nat.mul_le_mul small.le (show q + 1 ≤ 2^96 from lt)
  exact (lo.trans_lt hi).not_ge (bound.trans (by unfold radix; decide))

private theorem fraction (n r d : ℕ) (ys : Words) (small : d < 2^32) (rem : r < d)
    (eq : d * magnitude ys + r = n * radix^2) (mark : Bool) (sticky : mark = true ↔ 0 < r) :
    Tail ys ((r : ℝ) / d) mark := by
  have pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have iff : 0 < (r : ℝ) / d ↔ 0 < r := by
    rw [lt_div_iff₀ pos, zero_mul, Nat.cast_pos]
  refine ⟨⟨by positivity, (div_lt_iff₀ pos).mpr ?_⟩, sticky.trans iff.symm, ?_⟩
  · rw [one_mul]
    exact_mod_cast rem
  · intro lt
    have nonzero : 0 < n := by
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, zero_mul] at eq
      have := iff.mp lt
      omega
    exact le_trans (by unfold radix; decide) (deep n _ r d small rem eq nonzero)

private theorem scale (n q r d : ℕ) (pos : 0 < d)
    (eq : d * q + r = n * radix^2) (shift : ℤ) :
    ((q : ℝ) + r / (d : ℝ)) * 2^(shift - 128) = (n : ℝ) * 2^shift / d := by
  have nz : (d : ℝ) ≠ 0 := by positivity
  have exactEq : (d : ℝ) * q + r = (n : ℝ) * (radix : ℝ)^2 := by exact_mod_cast eq
  have pad : (2 : ℝ)^(128 : ℤ) = (radix : ℝ)^2 := by
    rw [show (128 : ℤ) = ↑(128 : ℕ) by rfl, zpow_natCast, radix, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), pad, eq_div_iff nz,
    mul_right_comm, add_mul, div_mul_cancel₀ _ nz, mul_comm _ (d : ℝ), exactEq,
    mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem quotient_spec (xs : Words) (a b : U64) (out : Words) (d : U32)
    (room : out.val.length = xs.val.length + 4) (pos : 0 < d.val) :
    ∃ product ys sticky r, kulisch.padded_product xs a b out = ok product ∧
      kulisch.divide product d = ok (sticky, ys) ∧ ys.val.length = xs.val.length + 4 ∧
      Tail ys r sticky ∧ ∀ shift : ℤ, amount ys (shift - 128) r =
        (magnitude xs : ℝ) * a.val * b.val * 2^shift / d.val := by
  obtain ⟨product, mul, len, eq⟩ := spec_imp_exists (product_spec xs a b out room)
  obtain ⟨⟨sticky, ys⟩, div, width, r, rem, value, mark⟩ := spec_imp_exists (divide_spec product d pos)
  dsimp only at width value mark
  rw [eq] at value
  refine ⟨product, ys, sticky, (r : ℝ) / d.val, mul, div, width.trans len,
    fraction _ _ _ ys d.hBounds rem value sticky mark, ?_⟩
  intro shift
  simpa only [amount, Nat.cast_mul] using scale _ _ _ _ pos value shift

end Report

/-- info: 'Navier.ExactSumCapture.Report.deep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.deep

/-- info: 'Navier.ExactSumCapture.Report.quotient_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.quotient_spec

end
end Navier.ExactSumCapture
