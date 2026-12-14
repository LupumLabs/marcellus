import Max.Arithmetic.DyadicJetEvenMinor
import Max.Arithmetic.DyadicJetPairMinor
import Max.Arithmetic.DyadicJetThirdMinor
import Max.Arithmetic.DyadicJetEndpoint

/-! The first three determinantal depths of the integer reciprocal block.
The gap from the first to the third exponent remembers the trailing zeros of m. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicExchange

set_option autoImplicit false

def tripleDepths (m : ℕ) : Set ℕ∞ :=
  {d | ∃ i j k x y z : ℕ, i < j ∧ j < k ∧ k ≤ m ∧ x < y ∧ y < z ∧ z ≤ m ∧
    depth (minor m i j k x y z) = d}

/-- If the first two minima are a and b, the third is b + a + 14 + ν₂(m).
This is a statement about the last projector before adding the middle one. -/
theorem third_gap (m : ℕ) (hm : 3 ≤ m) :
    ∃ a b : ℕ, IsLeast (entryDepths m) (a : ℕ∞) ∧ IsLeast (pairDepths m) (b : ℕ∞) ∧
      IsLeast (tripleDepths m) ((b + a + 14 + padicValNat 2 m : ℕ) : ℕ∞) := by
  refine ⟨_, _, entry_least m (by omega), pair_least m (by omega), ?_⟩
  by_cases he : m % 2 = 0
  · rw [show 2 * (Nat.digits 2 m).sum + 6 + ((Nat.digits 2 m).sum + 2 * ((m+1)%2)) + 14 =
      3 * (Nat.digits 2 m).sum + 22 by omega]
    refine ⟨⟨0, 1, 2, 0, 1, 2, by decide, by decide, by omega, by decide, by decide,
      by omega, corner_depth m (by omega) he⟩, ?_⟩
    rintro _ ⟨i, j, k, x, y, z, hij, hjk, _, hxy, hyz, _, rfl⟩
    rw [depth_eq, ← pow_dvd_iff_le_emultiplicity]
    exact third_minor_dvd m i j k x y z (by omega) he hij hjk hxy hyz
  · rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ m),
      show 2 * (Nat.digits 2 m).sum + 6 + ((Nat.digits 2 m).sum + 2 * ((m+1)%2)) + 14 + 0 =
        3 * (Nat.digits 2 m).sum + 20 by omega]
    refine ⟨⟨0, 1, 2, 0, 1, 2, by decide, by decide, by omega, by decide, by decide,
      by omega, even_corner_depth m hm (by omega)⟩, ?_⟩
    rintro _ ⟨i, j, k, x, y, z, hij, hjk, _, hxy, hyz, _, rfl⟩
    rw [depth_eq, ← pow_dvd_iff_le_emultiplicity]
    exact even_third_minor_dvd m i j k x y z hm (by omega) hij hjk hxy hyz

/-- The middle projector bound is strictly below the predicted third
exponent from order eleven on. -/
theorem third_separated {n : ℕ} (hn : 11 ≤ n) :
    9 * n - 3 + (14 + padicValNat 2 (n-1)) < onset n := by
  have h := bits_pred (n-1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at h
  have hd : 7 ≤ padicValNat 2 (n-2).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
    exact Nat.dvd_trans (by decide : 2 ^ 7 ∣ Nat.factorial 9)
      (Nat.factorial_dvd_factorial (by omega))
  have := factorial_bits (n-2)
  rw [onset, if_neg (by omega)]
  omega

/-- At order three the projector corner has depth 24, two bits below
the proposed extension. The separate joint calculation is essential. -/
theorem order_three_obstruction :
    depth (minor 2 0 1 2 0 1 2) = 24 ∧ ¬ (2 : ℤ)^26 ∣ minor 2 0 1 2 0 1 2 := by
  constructor
  · exact (depth_iff _ 24).mpr ⟨-1, by decide, by decide⟩
  · decide

end Max.Arithmetic.DyadicJetEndpoint
