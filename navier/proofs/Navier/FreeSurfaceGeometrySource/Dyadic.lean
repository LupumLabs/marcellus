import Navier.FreeSurfaceGeometrySource.DecodeWords
import Navier.FreeSurfaceGeometrySource.Arithmetic

/-! Exact scaling identities for stored finite binary64 magnitudes. These are
ordinary real/integer facts; actual machine shifts/casts are checked separately. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Navier.FreeSurfaceGeometrySource.Dyadic

open Arithmetic

noncomputable def scaled (significand shift : ℕ) : ℝ :=
  (significand : ℝ) * 2^shift / 2^1026

theorem scale_binary64 (significand shift : ℕ) :
    (((significand * 2^shift : ℕ) : ℝ) / 2^1074) * scale = scaled significand shift := by
  have power : (2 : ℝ)^1074 = 2^1026 * 2^48 := by rw [← pow_add]
  have unit : scale = (2 : ℝ)^48 := by norm_num [scale]
  rw [power, unit, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
  simp only [scaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem high (significand shift : ℕ) (large : 1026 ≤ shift) :
    scaled significand shift = (significand : ℝ) * 2^(shift-1026) := by
  have power : (2 : ℝ)^shift = 2^(shift-1026) * 2^1026 := by
    rw [← pow_add, Nat.sub_add_cancel large]
  unfold scaled
  rw [power, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

theorem low (significand shift : ℕ) (small : shift ≤ 1026) :
    scaled significand shift = (significand : ℝ) / 2^(1026-shift) := by
  have power : (2 : ℝ)^1026 = 2^(1026-shift) * 2^shift := by
    rw [← pow_add, Nat.sub_add_cancel small]
  unfold scaled
  rw [power, mul_div_mul_right _ _ (by positivity)]

theorem tiny {significand right : ℕ} (bounded : significand < 2^53) (far : 64 ≤ right) :
    0 ≤ (significand : ℝ)/2^right ∧ (significand : ℝ)/2^right ≤ 1 := by
  have positive : (0 : ℝ) < 2^right := by positivity
  have order : (2 : ℝ)^53 ≤ 2^right :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have sigBound : (significand : ℝ) ≤ (2 : ℝ)^53 := by exact_mod_cast bounded.le
  exact ⟨div_nonneg (Nat.cast_nonneg _) positive.le,
    (div_le_one positive).mpr (sigBound.trans order)⟩

theorem quotient_bounds (significand right : ℕ) :
    ((significand / 2^right : ℕ) : ℝ) ≤ (significand : ℝ)/2^right ∧
      (significand : ℝ)/2^right ≤
        if significand % 2^right = 0 then (significand / 2^right : ℕ)
        else (significand / 2^right : ℕ)+1 := by
  have identity := Nat.mod_add_div significand (2^right)
  rw [Nat.mul_comm] at identity
  have remainder := Nat.mod_lt significand (Nat.two_pow_pos right)
  have positive : (0 : ℝ) < 2^right := by positivity
  constructor
  · apply (le_div_iff₀ positive).mpr
    exact_mod_cast (Nat.div_mul_le_self significand (2^right))
  · split_ifs with exact
    · apply (div_le_iff₀ positive).mpr
      have same : significand = (significand / 2^right) * 2^right := by omega
      exact_mod_cast same.le
    · apply (div_le_iff₀ positive).mpr
      have upper : significand ≤ (significand / 2^right + 1) * 2^right := by nlinarith
      exact_mod_cast upper

#print axioms scale_binary64
#print axioms high
#print axioms low
#print axioms tiny
#print axioms quotient_bounds

end Navier.FreeSurfaceGeometrySource.Dyadic
