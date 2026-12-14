import Max.Arithmetic.DyadicJetHankel
import Max.Arithmetic.DyadicJetDifferences

/-!. The attaining corner for even reverse index `m`, hence odd order.
A difference in each direction reveals one term of strictly least valuation. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicExchange

set_option autoImplicit false

private lemma first_dvd (m : ℕ) (hm : 0 < m) (he : m % 2 = 0) :
    (2 : ℤ) ^ ((Nat.digits 2 m).sum + 2) ∣ entry m 0 := by
  rw [entry, if_pos (Nat.zero_le _), pow_dvd_iff_le_emultiplicity, ← depth_eq,
    scaled_depth _ _ (numerator_pos _ _), Nat.sub_zero, last_valuation _ hm,
    ENat.coe_le_coe]
  omega

private lemma second_difference_depth (m : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) :
    depth (81 * entry m 4 - 288 * entry m 3 + 256 * entry m 2) =
      (((Nat.digits 2 m).sum + padicValNat 2 m + 16 : ℕ) : ℕ∞) := by
  rw [twice_difference _ hm, scaled_depth _ _ (shifted_pos _),
    shifted_valuation _ (by omega) (by omega)]
  have h₁ := bits_pred m (by omega)
  have h₂ := bits_pred (m - 1) (by omega)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ m - 1),
    show m - 1 - 1 = m - 2 by omega] at h₂
  congr 1
  omega

lemma three_factors {a b c : ℤ} {i j k t : ℕ}
    (ha : (2 : ℤ) ^ i ∣ a) (hb : (2 : ℤ) ^ j ∣ b) (hc : (2 : ℤ) ^ k ∣ c)
    (ht : t ≤ i + j + k) : (2 : ℤ) ^ t ∣ a * b * c := by
  apply (pow_dvd_pow _ ht).trans
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul ha hb) hc

private lemma transformed_depth {p h : ℕ} {a b c d e f : ℤ} (hh : 1 ≤ h)
    (ha : (2 : ℤ) ^ (p + 2) ∣ a)
    (hb : depth b = ((p + 3 : ℕ) : ℕ∞))
    (hc : (2 : ℤ) ^ (p + h + 8) ∣ c)
    (hd : (2 : ℤ) ^ (p + 7) ∣ d)
    (he : (2 : ℤ) ^ (p + h + 10) ∣ e)
    (hf : depth f = ((p + h + 16 : ℕ) : ℕ∞)) :
    depth (det3 a b c b d e c e f) = ((3 * p + 22 + h : ℕ) : ℕ∞) := by
  have hb' : (2 : ℤ) ^ (p + 3) ∣ b := by
    rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, hb]
  have hf' : (2 : ℤ) ^ (p + h + 16) ∣ f := by
    rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, hf]
  apply depth_of_modEq (b := -(b * b * f))
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,
      show det3 a b c b d e c e f - -(b * b * f) =
        a * d * f + 2 * b * c * e - c * d * c - a * e * e by unfold det3; ring]
    refine dvd_sub (dvd_sub (dvd_add (three_factors ha hd hf' (by omega)) ?_)
      (three_factors hc hd hc (by omega))) (three_factors ha he he (by omega))
    have h₂ := mul_dvd_mul (dvd_refl (2 : ℤ)) hb'
    rw [← pow_succ'] at h₂
    exact three_factors h₂ hc he (by omega)
  · rw [depth_eq, emultiplicity_neg, ← depth_eq, depth_mul, depth_mul, hb, hf,
      ← ENat.coe_add, ← ENat.coe_add]
    congr 1
    omega

private lemma transform (m : ℕ) :
    81 * minor m 0 1 2 0 1 2 =
      det3 (entry m 0) (entry m 1) (9 * entry m 2 - 16 * entry m 1)
        (entry m 1) (entry m 2) (9 * entry m 3 - 16 * entry m 2)
        (9 * entry m 2 - 16 * entry m 1) (9 * entry m 3 - 16 * entry m 2)
        (81 * entry m 4 - 288 * entry m 3 + 256 * entry m 2) := by
  norm_num [minor, det3]
  ring

/-- Differencing the last row and column multiplies this minor by 81,
preserving its dyadic depth. The square of the neighbor times the second
difference is the unique term of least valuation. -/
theorem corner_depth (m : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) :
    depth (minor m 0 1 2 0 1 2) =
      ((3 * (Nat.digits 2 m).sum + 22 + padicValNat 2 m : ℕ) : ℕ∞) := by
  have hh : 1 ≤ padicValNat 2 m := by
    rw [← padicValNat_dvd_iff_le (by omega : m ≠ 0), pow_one]
    exact Nat.dvd_of_mod_eq_zero he
  have ho : depth 81 = 0 := (depth_zero_iff _).mpr (by decide)
  rw [← zero_add (depth _), ← ho, ← depth_mul, transform]
  exact transformed_depth hh (first_dvd m (by omega) he) (neighbor_depth m (by omega))
    (difference_dvd m 1 hm he le_rfl) (third_dvd m (by omega))
    (difference_dvd m 2 hm he (by decide)) (second_difference_depth m hm he)

end Max.Arithmetic.DyadicJetEndpoint
