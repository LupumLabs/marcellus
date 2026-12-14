import Max.Arithmetic.DyadicJetShifted

/-!. Differences of consecutive entries of the reversed last projector.
Each difference lowers the exponent of the factor at nine by one. -/

namespace Max.Arithmetic.DyadicJetEndpoint

set_option autoImplicit false

private def mixed (a b j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (j + 1), mixedTerm a b j r

private lemma mixed_step (a b j : ℕ) :
    mixed (a + 1) b (j + 1) = 9 * mixed (a + 1) b j + mixed a b (j + 1) := by
  unfold mixed
  rw [Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ (mixedTerm a b (j + 1)),
    ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mixedTerm, mixedTerm, mixedTerm, show j + 1 - r = j - r + 1 by omega,
      show a + 1 + (j - r + 1) = a + 1 + (j - r) + 1 by omega,
      Nat.choose_succ_succ', show a + 1 + (j - r) = a + (j - r + 1) by omega, pow_succ]
    ring
  · simp [mixedTerm]

private lemma first_difference (m t : ℕ) (hm : 0 < m) (ht : t ≤ m) :
    9 * entry m (t + 1) - 16 * entry m t =
      -(16 ^ (t + 1) * (mixed (m - 1) m (m - t) : ℤ)) := by
  rw [entry, entry, if_pos ht]
  split
  · rename_i h
    have hs := mixed_step (m - 1) m (m - (t + 1))
    rw [Nat.sub_add_cancel hm, show m - (t + 1) + 1 = m - t by omega] at hs
    change numerator m (m - t) = 9 * numerator m (m - (t + 1)) + mixed _ _ _ at hs
    rw [hs, pow_succ]
    push_cast
    ring
  · have : t = m := by omega
    subst t
    simp [numerator, summand, mixed, mixedTerm, pow_succ]
    ring

/-- Two successive differences at reverse distance two leave a diagonal
coefficient with the first order lowered by two. -/
theorem twice_difference (m : ℕ) (hm : 4 ≤ m) :
    81 * entry m 4 - 288 * entry m 3 + 256 * entry m 2 =
      16 ^ 4 * (shifted (m - 2) : ℤ) := by
  have hs := mixed_step (m - 2) m (m - 3)
  rw [show m - 2 + 1 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] at hs
  have hshift : mixed (m - 2) m (m - 2) = shifted (m - 2) := by
    unfold shifted shiftedTerm
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m)]
    rfl
  calc
    _ = 9 * (9 * entry m (3 + 1) - 16 * entry m 3) -
        16 * (9 * entry m (2 + 1) - 16 * entry m 2) := by ring
    _ = _ := by
      rw [first_difference _ _ (by omega) (by omega), first_difference _ _ (by omega) (by omega),
        hs, hshift]
      push_cast
      ring

lemma bits_pred (m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 (m - 1)).sum + 1 = (Nat.digits 2 m).sum + padicValNat 2 m := by
  have hp := factorial_bits (m - 1)
  have h := factorial_bits m
  rw [show m.factorial = m * (m - 1).factorial by
      simpa [Nat.sub_add_cancel hm] using Nat.factorial_succ (m - 1),
    padicValNat.mul hm.ne' (Nat.factorial_ne_zero _)] at h
  omega

private lemma mixed_bound (m t : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0)
    (ht : 1 ≤ t) (htm : t ≤ m) :
    2 ^ ((Nat.digits 2 m).sum + padicValNat 2 m + (if t = 1 then 1 else 0) - t) ∣
      mixed (m - 1) m (m - t) := by
  have hp := bits_pred m (by omega)
  unfold mixed
  by_cases h : t = 1
  · subst t
    have hn := Finset.sum_pos (s := Finset.range (m - 1 + 1))
      (fun r _ => mixedTerm_pos (m - 1) m (m - 1) r) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    rw [padicValNat_dvd_iff_le hn.ne', diagonal_valuation _ _ (by omega), if_pos rfl]
    omega
  · apply Finset.dvd_sum
    intro r hr
    have hc := mixedTerm_carry_bound (m - 1) m (m - t) r (by omega)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have := Nat.digit_sum_le 2 (m - 1 - (m - t))
    rw [padicValNat_dvd_iff_le (mixedTerm_pos _ _ _ _).ne', if_neg h]
    omega

/-- The first difference gains the valuation of the order parameter `m`.
At distance one the mixed coefficient is diagonal and gives an extra bit. -/
theorem difference_dvd (m t : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) (ht : 1 ≤ t) :
    (2 : ℤ) ^ ((Nat.digits 2 m).sum + padicValNat 2 m + 3 * t + 4 +
      (if t = 1 then 1 else 0)) ∣ 9 * entry m (t + 1) - 16 * entry m t := by
  by_cases htm : t ≤ m
  · rw [first_difference _ _ (by omega) htm, dvd_neg,
      show (16 : ℤ) = 2 ^ 4 by decide, ← pow_mul]
    have hd := Nat.cast_dvd_cast (α := ℤ) (mixed_bound m t hm he ht htm)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hd
    have hp := mul_dvd_mul (dvd_refl ((2 : ℤ) ^ (4 * (t + 1)))) hd
    rw [← pow_add] at hp
    exact (pow_dvd_pow _ (by omega)).trans hp
  · simp [entry, htm, show ¬t + 1 ≤ m by omega]

end Max.Arithmetic.DyadicJetEndpoint
