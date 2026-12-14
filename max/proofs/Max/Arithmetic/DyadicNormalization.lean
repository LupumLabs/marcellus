import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!. Finite cyclic normalization of three shared dyadic units. -/

namespace Max.Arithmetic.DyadicNormalization

set_option autoImplicit false

/-- The next undetermined bit of a principal unit is toggled by this power. -/
theorem generator_step (d : ℕ) :
    ∃ t : ℕ, 9 ^ (2 ^ d : ℕ) = 1 + 2 ^ (d + 3) * (2 * t + 1) := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2 ^ (d + 1) * (2 * t + 1) ^ 2, ?_⟩
    rw [pow_succ 2 d, pow_mul, ht]
    ring

private lemma next_bit {a p m : ℕ} (h : a ≡ p [MOD m]) (hp : Odd p) (t : ℕ) :
    a ≡ p [MOD m * 2] ∨ a ≡ p * (1 + m * (2 * t + 1)) [MOD m * 2] := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine Nat.modEq_iff_dvd.mpr ⟨k, ?_⟩
    rw [hz, hk]
    push_cast
    ring
  · right
    obtain ⟨r, rfl⟩ := hp
    refine Nat.modEq_iff_dvd.mpr ⟨k + 2 * r * t + r + t + 1, ?_⟩
    rw [hk] at hz
    push_cast at hz ⊢
    calc
      _ = (2 * (r : ℤ) + 1 - a) + (2 * r + 1) * m * (2 * t + 1) := by ring
      _ = _ := by rw [hz]; ring

/-- Finite cyclic generation at every precision from the prescribed depth onwards. -/
theorem principal_power {s T a : ℕ} (hs : s + 3 ≤ T) (ha : a ≡ 1 [MOD 2 ^ (s + 3)]) :
    ∃ n : ℕ, a ≡ (9 ^ (2 ^ s : ℕ)) ^ n [MOD 2 ^ T] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero => exact ⟨0, by simpa using ha⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨t, ht⟩ := generator_step (s + k)
    rw [show s + k + 3 = s + 3 + k by omega, pow_add 2 s k, pow_mul] at ht
    rw [Nat.add_succ, pow_succ]
    have hp : Odd ((9 ^ (2 ^ s : ℕ)) ^ n : ℕ) := (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow.pow
    rcases next_bit hn hp t with h | h
    · exact ⟨n, h⟩
    · exact ⟨n + 2 ^ k, by rw [pow_add _ n, ht]; exact h⟩

theorem pow_period {A : ℕ} (ha : A ≡ 1 [MOD 8]) (T : ℕ) :
    A ^ (2 ^ T : ℕ) ≡ 1 [MOD 2 ^ T] := by
  obtain ⟨m, hm⟩ := principal_power (s := 0) (T := T + 3) (by omega) ha
  simp only [pow_zero, pow_one] at hm
  obtain ⟨t, ht⟩ := generator_step T
  have h : 9 ^ (2 ^ T : ℕ) ≡ 1 [MOD 2 ^ (T + 3)] := by
    rw [ht, Nat.modEq_iff_dvd]
    refine ⟨-((2 * (t : ℤ)) + 1), ?_⟩
    push_cast
    ring
  apply Nat.ModEq.of_dvd (pow_dvd_pow 2 (show T ≤ T + 3 by omega))
  apply (hm.pow (2 ^ T)).trans
  rw [pow_right_comm]
  simpa using h.pow m

private lemma split_pair (D m n : ℕ) :
    (∃ c d, m = 2 ^ D * c ∧ n = 2 ^ D * d) ∨
    ∃ s < D, ∃ a b, m = 2 ^ s * a ∧ n = 2 ^ s * b ∧ (Odd a ∨ Odd b) := by
  induction D generalizing m n with
  | zero => exact Or.inl ⟨m, n, by simp⟩
  | succ D ih =>
    by_cases h : Odd m ∨ Odd n
    · exact Or.inr ⟨0, Nat.zero_lt_succ _, m, n, by simp, by simp, h⟩
    obtain ⟨p, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mt Or.inl h))
    obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mt Or.inr h))
    rcases ih p q with ⟨c, d, rfl, rfl⟩ | ⟨s, hs, a, b, rfl, rfl, hab⟩
    · exact Or.inl ⟨c, d, by rw [pow_succ', mul_assoc], by rw [pow_succ', mul_assoc]⟩
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, a, b, by rw [pow_succ', mul_assoc],
        by rw [pow_succ', mul_assoc], hab⟩

/-- The same change of variables works for all columns. In the zero-slope class the
first two exponents move into the perturbation and the polynomial variables stay fixed. -/
theorem normalize {V T A B C : ℕ} (hv : 3 ≤ V) (ht : V ≤ T)
    (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ V]) :
    ∃ g a b c d e : ℕ,
      (g = 1 ∨ ∃ s < V - 3, g = 9 ^ (2 ^ s : ℕ)) ∧ (Odd a ∨ Odd b) ∧
      ∀ x y z : ℕ, A ^ x * B ^ y * C ^ z ≡
        g ^ (a * x + b * y) * (9 ^ (2 ^ (V - 3) : ℕ)) ^ (c * x + d * y + e * z) [MOD 2 ^ T] := by
  obtain ⟨m, hm⟩ := principal_power (s := 0) (T := T) (by omega) hA
  obtain ⟨n, hn⟩ := principal_power (s := 0) (T := T) (by omega) hB
  obtain ⟨e, he⟩ := principal_power (s := V - 3) (T := T) (by omega)
    (by rwa [Nat.sub_add_cancel hv] : C ≡ 1 [MOD 2 ^ (V - 3 + 3)])
  simp only [pow_zero, pow_one] at hm hn
  rcases split_pair (V - 3) m n with ⟨c, d, rfl, rfl⟩ | ⟨s, hs, a, b, rfl, rfl, hab⟩
  · refine ⟨1, 1, 0, c, d, e, Or.inl rfl, Or.inl odd_one, ?_⟩
    intro x y z
    simpa only [one_pow, one_mul, pow_add, pow_mul] using
      ((hm.pow x).mul (hn.pow y)).mul (he.pow z)
  · refine ⟨9 ^ (2 ^ s : ℕ), a, b, 0, 0, e, Or.inr ⟨s, hs, rfl⟩, hab, ?_⟩
    intro x y z
    simpa only [zero_mul, zero_add, pow_add, pow_mul] using
      ((hm.pow x).mul (hn.pow y)).mul (he.pow z)

/-- Keeping y when a is odd, or x otherwise, gives an odd determinant. -/
theorem odd_determinant {a b : ℕ} (h : Odd a ∨ Odd b) :
    Odd (if Odd a then (a : ℤ) else -(b : ℤ)) := by
  have castOdd {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k, by push_cast; rfl⟩
  split
  · exact castOdd (by assumption)
  · exact (castOdd (h.resolve_left (by assumption))).neg

end Max.Arithmetic.DyadicNormalization
