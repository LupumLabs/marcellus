import Max.Arithmetic.DyadicJetNumerator
import Max.Arithmetic.DyadicDepth

/-! Three-row minors after reversing the rows of the reciprocal Toeplitz block. -/

namespace Max.Arithmetic.DyadicJetEndpoint

set_option autoImplicit false

def det3 (a b c d e f g h i : ℤ) : ℤ :=
  a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h

def minor (m i j k x y z : ℕ) : ℤ :=
  det3 (entry m (i+x)) (entry m (i+y)) (entry m (i+z))
    (entry m (j+x)) (entry m (j+y)) (entry m (j+z))
    (entry m (k+x)) (entry m (k+y)) (entry m (k+z))

open DyadicExchange

/-- At distance one the initial term has one fewer factor of two than the
central binomial coefficient. Every later term has at least as many as
the central binomial coefficient. -/
theorem neighbor_valuation (m : ℕ) (hm : 0 < m) :
    padicValNat 2 (numerator m (m - 1)) + 1 = (Nat.digits 2 m).sum := by
  have hz : padicValNat 2 (summand m (m - 1) 0) + 1 = (Nat.digits 2 m).sum := by
    have h := choose_bits m (m - 1)
    have hb : (Nat.digits 2 (m + (m - 1))).sum = 1 + (Nat.digits 2 (m - 1)).sum := by
      rw [show m + (m - 1) = 1 + 2 * (m - 1) by omega,
        Nat.digits_add 2 (by decide) _ _ (by decide) (Or.inl (by decide)), List.sum_cons]
    rw [hb] at h
    simp [summand_valuation]
    omega
  rw [numerator, Finset.sum_range_succ', add_comm _ (summand _ _ 0), ← hz]
  congr 1
  refine valuation_add (summand_pos _ _ _) rfl ?_
  rw [hz]
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_range] at hr
  rw [padicValNat_dvd_iff_le (summand_pos _ _ _).ne', summand_valuation]
  have h := bits_add (2 * (m - 1 - (r + 1))) (r + 2)
  rw [show 2 * (m - 1 - (r + 1)) + (r + 2) = m + (m - 1 - (r + 1)) by omega,
    bits_double] at h
  have h₂ : 1 ≤ padicValNat 2 (r + 2).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
    exact Nat.dvd_trans (by decide : 2 ^ 1 ∣ Nat.factorial 2)
      (Nat.factorial_dvd_factorial (by omega))
  have := factorial_bits (r + 2)
  have := choose_bits m (m - 1 - (r + 1))
  omega

lemma scaled_depth (n t : ℕ) (hn : 0 < n) :
    depth (16 ^ t * (n : ℤ)) = ((4 * t + padicValNat 2 n : ℕ) : ℕ∞) := by
  have h : depth ((16 : ℤ) ^ t) = ((4 * t : ℕ) : ℕ∞) := by
    apply (depth_iff _ _).mpr
    exact ⟨1, odd_one, by rw [pow_mul, mul_one]; rfl⟩
  rw [depth_mul, h, ENat.coe_add]
  simp [depth, hn.ne']

theorem neighbor_depth (m : ℕ) (hm : 0 < m) :
    depth (entry m 1) = (((Nat.digits 2 m).sum + 3 : ℕ) : ℕ∞) := by
  rw [entry, if_pos (show 1 ≤ m from hm), scaled_depth _ _ (numerator_pos _ _),
    ← neighbor_valuation m hm]
  congr 1
  omega

theorem entry_dvd (m t : ℕ) :
    (2 : ℤ) ^ ((Nat.digits 2 m).sum + 3 * t) ∣ entry m t := by
  rw [entry]
  split
  · rename_i ht
    rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, scaled_depth _ _ (numerator_pos _ _),
      ENat.coe_le_coe]
    have := carry_bound m (m - t) (by omega)
    have := Nat.digit_sum_le 2 (m - (m - t))
    omega
  · exact dvd_zero _

lemma third_dvd (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℤ) ^ ((Nat.digits 2 m).sum + 7) ∣ entry m 2 := by
  rw [entry, if_pos hm, pow_dvd_iff_le_emultiplicity, ← depth_eq,
    scaled_depth _ _ (numerator_pos _ _), ENat.coe_le_coe]
  have h := carry_bound m (m - 2) (by omega)
  rw [show m - (m - 2) = 2 by omega, show (Nat.digits 2 2).sum = 1 by decide] at h
  omega

end Max.Arithmetic.DyadicJetEndpoint
