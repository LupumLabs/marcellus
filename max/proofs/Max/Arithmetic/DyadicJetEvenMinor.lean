import Max.Arithmetic.DyadicJetCorner

/-!. The sharp third determinantal divisor at even orders `m + 1 ≥ 4`.
The distance-three coefficient controls the first three rows and columns. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicExchange

set_option autoImplicit false

/-- For odd `m`, the digit sum of `2m - 3` exceeds that of `m - 3` by two.
This gives the exact valuation of the initial summand. -/
private lemma initial_valuation (m : ℕ) (hm : 3 ≤ m) (he : m % 2 = 1) :
    padicValNat 2 (summand m (m - 3) 0) + 2 = (Nat.digits 2 m).sum := by
  have h := choose_bits m (m - 3)
  have hb : (Nat.digits 2 (m + (m - 3))).sum = 1 + (Nat.digits 2 (m - 2)).sum := by
    rw [show m + (m - 3) = 1 + 2 * (m - 2) by omega,
      Nat.digits_add 2 (by decide) _ _ (by decide) (Or.inl (by decide)), List.sum_cons]
  rw [hb] at h
  have hp := bits_pred (m - 2) (by omega)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ m - 2),
    show m - 2 - 1 = m - 3 by omega] at hp
  simp [summand_valuation]
  omega

/-- The other summands each have at least the full central valuation,
since the digit sum of `r + 3` is at most `r` for positive `r`. -/
private lemma distance_three (m : ℕ) (hm : 3 ≤ m) (he : m % 2 = 1) :
    padicValNat 2 (numerator m (m - 3)) + 2 = (Nat.digits 2 m).sum := by
  have hz := initial_valuation m hm he
  rw [numerator, Finset.sum_range_succ', add_comm _ (summand _ _ 0), ← hz]
  congr 1
  refine valuation_add (summand_pos _ _ _) rfl ?_
  refine (Nat.pow_dvd_pow _ (show _ ≤ (Nat.digits 2 m).sum by omega)).trans ?_
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_range] at hr
  rw [padicValNat_dvd_iff_le (summand_pos _ _ _).ne', summand_valuation]
  have h := bits_add (2 * (m - 3 - (r + 1))) (r + 4)
  rw [show 2 * (m - 3 - (r + 1)) + (r + 4) = m + (m - 3 - (r + 1)) by omega,
    bits_double] at h
  have h₄ : 3 ≤ padicValNat 2 (r + 4).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
    exact Nat.dvd_trans (by decide : 2 ^ 3 ∣ Nat.factorial 4)
      (Nat.factorial_dvd_factorial (by omega))
  have := factorial_bits (r + 4)
  have := choose_bits m (m - 3 - (r + 1))
  omega

private lemma fourth_depth (m : ℕ) (hm : 3 ≤ m) (he : m % 2 = 1) :
    depth (entry m 3) = (((Nat.digits 2 m).sum + 10 : ℕ) : ℕ∞) := by
  rw [entry, if_pos hm, scaled_depth _ _ (numerator_pos _ _), ← distance_three m hm he]
  congr 1
  omega

private lemma fifth_dvd (m : ℕ) :
    (2 : ℤ) ^ ((Nat.digits 2 m).sum + 15) ∣ entry m 4 := by
  rw [entry]
  split
  · rename_i hm
    rw [pow_dvd_iff_le_emultiplicity, ← depth_eq,
      scaled_depth _ _ (numerator_pos _ _), ENat.coe_le_coe]
    have h := carry_bound m (m - 4) (by omega)
    rw [show m - (m - 4) = 4 by omega, show (Nat.digits 2 4).sum = 1 by decide] at h
    omega
  · exact dvd_zero _

/-- The term `-entry₀ * entry₃²` is the only one at the minimum depth.
At order four the zero extension at distance four gives the same bound. -/
theorem even_corner_depth (m : ℕ) (hm : 3 ≤ m) (he : m % 2 = 1) :
    depth (minor m 0 1 2 0 1 2) = ((3 * (Nat.digits 2 m).sum + 20 : ℕ) : ℕ∞) := by
  have h₀ : depth (entry m 0) = ((Nat.digits 2 m).sum : ℕ∞) := by
    rw [entry, if_pos (Nat.zero_le _), scaled_depth _ _ (numerator_pos _ _),
      Nat.sub_zero, last_valuation _ (by omega), show (m + 1) % 2 = 0 by omega]
    simp
  have h₃ := fourth_depth m hm he
  apply depth_of_modEq (b := -(entry m 0 * entry m 3 * entry m 3))
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,
      show minor m 0 1 2 0 1 2 - -(entry m 0 * entry m 3 * entry m 3) =
        entry m 0 * entry m 2 * entry m 4 + 2 * entry m 1 * entry m 2 * entry m 3 -
        entry m 2 * entry m 2 * entry m 2 - entry m 1 * entry m 1 * entry m 4 by
          norm_num [minor, det3]
          ring]
    have h₁ := entry_dvd m 1
    have h₂ := third_dvd m (by omega)
    have h₄ := fifth_dvd m
    have hd : (2 : ℤ) ^ ((Nat.digits 2 m).sum + 10) ∣ entry m 3 := by
      rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, h₃]
    have hb := mul_dvd_mul (dvd_refl (2 : ℤ)) h₁
    rw [← pow_succ'] at hb
    exact dvd_sub (dvd_sub (dvd_add (three_factors (entry_dvd ..) h₂ h₄ (by omega))
      (three_factors hb h₂ hd (by omega))) (three_factors h₂ h₂ h₂ (by omega)))
      (three_factors h₁ h₁ h₄ (by omega))
  · rw [depth_eq, emultiplicity_neg, ← depth_eq, depth_mul, depth_mul, h₀, h₃,
      ← ENat.coe_add, ← ENat.coe_add]
    congr 1
    omega

private lemma outside_corner (m i j k x y z : ℕ) (ht : 7 ≤ i+j+k+x+y+z) :
    (2 : ℤ) ^ (3 * (Nat.digits 2 m).sum + 21) ∣ minor m i j k x y z := by
  rw [minor, det3]
  refine dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact three_factors (entry_dvd ..) (entry_dvd ..) (entry_dvd ..) (by omega)

/-- Every minor outside the first corner has total reverse distance at
least seven, and so gains at least 21 bits over its common content. -/
theorem even_third_minor_dvd (m i j k x y z : ℕ) (hm : 3 ≤ m) (he : m % 2 = 1)
    (hij : i < j) (hjk : j < k) (hxy : x < y) (hyz : y < z) :
    (2 : ℤ) ^ (3 * (Nat.digits 2 m).sum + 20) ∣ minor m i j k x y z := by
  by_cases ht : 7 ≤ i+j+k+x+y+z
  · exact (pow_dvd_pow _ (Nat.le_succ _)).trans (outside_corner m i j k x y z ht)
  rw [show i = 0 by omega, show j = 1 by omega, show k = 2 by omega,
    show x = 0 by omega, show y = 1 by omega, show z = 2 by omega,
    pow_dvd_iff_le_emultiplicity, ← depth_eq, even_corner_depth m hm he]

end Max.Arithmetic.DyadicJetEndpoint
