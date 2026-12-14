import Max.Arithmetic.DyadicJetHankel

/-!, H4. The first two determinantal divisors of the integer block
after row reversal. The depth of a zero entry or minor is infinite. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicExchange

set_option autoImplicit false

def pairMinor (m i j x y : ℕ) : ℤ :=
  entry m (i + x) * entry m (j + y) - entry m (i + y) * entry m (j + x)

/-- The sum of reverse distances is the same for both products. -/
theorem pairMinor_distance_dvd (m i j x y : ℕ) :
    (2 : ℤ) ^ (2 * (Nat.digits 2 m).sum + 3 * (i + j + x + y)) ∣ pairMinor m i j x y := by
  have product (s t : ℕ) (h : s + t = i + j + x + y) :
      (2 : ℤ) ^ (2 * (Nat.digits 2 m).sum + 3 * (i + j + x + y)) ∣ entry m s * entry m t := by
    have hd := mul_dvd_mul (entry_dvd m s) (entry_dvd m t)
    rw [← pow_add] at hd
    convert hd using 2
    congr 1
    omega
  exact dvd_sub (product _ _ (by omega)) (product _ _ (by omega))

theorem pairMinor_dvd (m i j x y : ℕ) (hij : i < j) (hxy : x < y) :
    (2 : ℤ) ^ (2 * (Nat.digits 2 m).sum + 6) ∣ pairMinor m i j x y :=
  (pow_dvd_pow _ (by omega)).trans (pairMinor_distance_dvd m i j x y)

/-- The product on the main diagonal vanishes at `m = 1`.
Otherwise it is at least one bit deeper than the square of the neighbor. -/
theorem pairCorner_depth (m : ℕ) (hm : 0 < m) :
    depth (pairMinor m 0 1 0 1) = ((2 * (Nat.digits 2 m).sum + 6 : ℕ) : ℕ∞) := by
  change depth (entry m 0 * entry m 2 - entry m 1 * entry m 1) = _
  apply depth_of_modEq (b := -(entry m 1 * entry m 1))
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add, sub_add_cancel]
    by_cases h : 2 ≤ m
    · have hd := mul_dvd_mul (entry_dvd m 0) (third_dvd m h)
      rw [← pow_add] at hd
      exact (pow_dvd_pow _ (by omega)).trans hd
    · rw [show entry m 2 = 0 by rw [entry, if_neg h], mul_zero]
      exact dvd_zero _
  · rw [depth_eq, emultiplicity_neg, ← depth_eq, depth_mul, neighbor_depth m hm, ← ENat.coe_add]
    congr 1
    omega

def entryDepths (m : ℕ) : Set ℕ∞ :=
  {d | ∃ i x : ℕ, i ≤ m ∧ x ≤ m ∧ depth (entry m (i + x)) = d}

def pairDepths (m : ℕ) : Set ℕ∞ :=
  {d | ∃ i j x y : ℕ, i < j ∧ j ≤ m ∧ x < y ∧ y ≤ m ∧ depth (pairMinor m i j x y) = d}

theorem entry_least (m : ℕ) (hm : 0 < m) :
    IsLeast (entryDepths m) (((Nat.digits 2 m).sum + 2 * ((m + 1) % 2) : ℕ) : ℕ∞) := by
  have h₀ : depth (entry m 0) = (((Nat.digits 2 m).sum + 2 * ((m + 1) % 2) : ℕ) : ℕ∞) := by
    rw [entry, if_pos (Nat.zero_le _), scaled_depth _ _ (numerator_pos _ _), Nat.sub_zero,
      last_valuation _ hm, mul_zero, zero_add]
  refine ⟨⟨0, 0, Nat.zero_le _, Nat.zero_le _, h₀⟩, ?_⟩
  rintro _ ⟨i, x, _, _, rfl⟩
  by_cases h : i + x = 0
  · exact (h.symm ▸ h₀).ge
  rw [depth_eq, ← pow_dvd_iff_le_emultiplicity]
  exact (pow_dvd_pow _ (by omega)).trans (entry_dvd m (i + x))

theorem pair_least (m : ℕ) (hm : 0 < m) :
    IsLeast (pairDepths m) ((2 * (Nat.digits 2 m).sum + 6 : ℕ) : ℕ∞) := by
  refine ⟨⟨0, 1, 0, 1, by decide, hm, by decide, hm, pairCorner_depth m hm⟩, ?_⟩
  rintro _ ⟨i, j, x, y, hij, _, hxy, _, rfl⟩
  rw [depth_eq, ← pow_dvd_iff_le_emultiplicity]
  exact pairMinor_dvd m i j x y hij hxy

/-- The second determinantal depth is twice the first plus the gap
between the first two successive exponents in this integer block. -/
theorem pair_gap (m : ℕ) (hm : 0 < m) :
    ∃ d : ℕ, IsLeast (entryDepths m) (d : ℕ∞) ∧
      IsLeast (pairDepths m) ((2 * d + (6 - 4 * ((m + 1) % 2)) : ℕ) : ℕ∞) := by
  refine ⟨_, entry_least m hm, ?_⟩
  rw [show 2 * ((Nat.digits 2 m).sum + 2 * ((m + 1) % 2)) + (6 - 4 * ((m + 1) % 2)) =
      2 * (Nat.digits 2 m).sum + 6 by omega]
  exact pair_least m hm

end Max.Arithmetic.DyadicJetEndpoint
