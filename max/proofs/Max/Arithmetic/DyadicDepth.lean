import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-! Dyadic valuation on integers, including an infinite depth for zero. -/

namespace Max.Arithmetic.DyadicExchange

set_option autoImplicit false

/-- Depth of zero is infinite. -/
def depth (x : ℤ) : ℕ∞ := if x = 0 then ⊤ else padicValNat 2 x.natAbs

theorem depth_eq (x : ℤ) : depth x = emultiplicity (2 : ℤ) x := by
  by_cases h : x = 0
  · simp [depth, h]
  · rw [depth, if_neg h, padicValNat_eq_emultiplicity (Int.natAbs_ne_zero.mpr h),
      Int.emultiplicity_natAbs, Nat.cast_ofNat]

theorem depth_le_iff {x y : ℤ} :
    depth x ≤ depth y ↔ ∀ k : ℕ, (2 : ℤ) ^ k ∣ x → (2 : ℤ) ^ k ∣ y := by
  rw [depth_eq, depth_eq, emultiplicity_le_emultiplicity_iff]

theorem finite_depth {x : ℤ} : depth x ≠ ⊤ ↔ x ≠ 0 := by
  by_cases hx : x = 0 <;> simp [depth, hx]

theorem depth_mul (x y : ℤ) : depth (x * y) = depth x + depth y := by
  simp only [depth_eq, emultiplicity_mul Int.prime_two]

theorem depth_sub (x y : ℤ) : min (depth x) (depth y) ≤ depth (x - y) := by
  simp only [depth_eq, sub_eq_add_neg]
  simpa only [emultiplicity_neg] using
    (min_le_emultiplicity_add (p := (2 : ℤ)) (a := x) (b := -y))

theorem depth_zero_iff (x : ℤ) : depth x = 0 ↔ Odd x := by
  rw [depth_eq, emultiplicity_eq_zero, ← even_iff_two_dvd, Int.not_even_iff_odd]

/-- A finite depth is equivalent to an odd residual factor. -/
theorem depth_iff (d : ℤ) (k : ℕ) :
    depth d = k ↔ ∃ a : ℤ, Odd a ∧ d = 2 ^ k * a := by
  rw [depth_eq, emultiplicity_eq_coe, pow_succ]
  have hn : (2 : ℤ) ^ k ≠ 0 := by positivity
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    rw [Int.mul_dvd_mul_iff_left hn, ← even_iff_two_dvd, Int.not_even_iff_odd] at ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [Int.mul_dvd_mul_iff_left hn, ← even_iff_two_dvd, Int.not_even_iff_odd]
    exact ⟨dvd_mul_right _ _, ha⟩

theorem depth_of_modEq {a b : ℤ} {k : ℕ} (h : a ≡ b [ZMOD 2 ^ (k + 1)])
    (hb : depth b = k) : depth a = k := by
  obtain ⟨c, hc, he⟩ := (depth_iff _ _).mp hb
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
  rw [pow_succ] at hm
  apply (depth_iff _ _).mpr
  refine ⟨c - 2 * m, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hc
    exact ⟨w - m, by rw [hw]; ring⟩
  · linear_combination he - hm

end Max.Arithmetic.DyadicExchange
