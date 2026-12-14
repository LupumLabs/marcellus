import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell Integral Pair Ring, Norm-`-1` Lucas Counterexamples, and Quaternary S-Units

Mechanizes:
1. Exact Brahmagupta norm multiplicativity `pell_pair_norm_mul` and squaring of
   norm-`-1` Pell solutions.
2. Refutation of naive `> 2n - 1` primitive-divisor bounds on norm-`-1` Lucas
   sequences (`U_6(2, -1) = 70 = 2 * 5 * 7`, all prime divisors `≤ 7 < 11`),
   and ramified valuation lifting witness `v_3(U_3(10, 1)) = 2`.
3. Quaternary `{2, 3, 5, 7, 11}` S-unit witnesses, support-prime valuation
   pivot, and the all-even sign-folding mod-8 obstruction (`a = 1`).
-/

namespace Max.Hypotheses.Diophantine.PellAndQuaternarySUnits

set_option autoImplicit false

/-- Exact norm-multiplicativity identity for the integral Pell pair ring `ℤ[√D]`. -/
theorem pell_pair_norm_mul {D a b c d : ℤ} :
    (a ^ 2 - D * b ^ 2) * (c ^ 2 - D * d ^ 2) =
      (a * c + D * b * d) ^ 2 - D * (a * d + b * c) ^ 2 := by
  ring

/-- Squaring a norm-`-1` Pell solution `(a, b)` yields an exact norm-`+1` solution. -/
theorem pell_neg_one_square_gives_plus_one {D a b : ℤ} (h : a ^ 2 - D * b ^ 2 = -1) :
    (a ^ 2 + D * b ^ 2) ^ 2 - D * (2 * a * b) ^ 2 = 1 := by
  have hmul := pell_pair_norm_mul (D := D) (a := a) (b := b) (c := a) (d := b)
  rw [h] at hmul
  linarith [show (a * a + D * b * b) ^ 2 - D * (a * b + b * a) ^ 2 =
    (a ^ 2 + D * b ^ 2) ^ 2 - D * (2 * a * b) ^ 2 by ring]

/-- Lucas `U`-sequence with parameters `(P, Q)`: `U_0 = 0, U_1 = 1, U_{n+2} = P U_{n+1} - Q U_n`. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- H6b (Refutation of naive `> 2n - 1` primitive prime divisor bound for norm-`-1` units):
for `D = 2`, `(1, 1)` (`P = 2, Q = -1`), `U_6 = 70 = 2 * 5 * 7`, so EVERY prime divisor
of `U_6` is at most `7 < 11 = 2 * 6 - 1`. -/
theorem norm_neg_one_lucas_U6_counterexample :
    lucasU 2 (-1) 6 = 70 ∧
    ∀ p : ℕ, p.Prime → p ∣ 70 → p ≤ 7 := by
  refine ⟨by decide, ?_⟩
  intro p hp hdvd
  have h70 : 70 = 2 * (5 * 7) := by norm_num
  rw [h70] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h35
  · exact le_trans (Nat.le_of_dvd (by norm_num) h2) (by norm_num)
  · rcases hp.dvd_mul.mp h35 with h5 | h7
    · exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h7

/-- H6b (Ramified valuation lifting witness): for `D = 6`, `(5, 2)` (`P = 10, Q = 1`),
`U_3 = 99` and `v_3(99) = 2`. -/
theorem ramified_lucas_U3_valuation :
    lucasU 10 1 3 = 99 ∧ padicValNat 3 99 = 2 := by
  refine ⟨by decide, ?_⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h99 : (99 : ℕ) = 3 ^ 2 * 11 := by norm_num
  rw [h99, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
  have hndvd : ¬ 3 ∣ 11 := by omega
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

/-- H6c (Quaternary `{2, 3, 5, 7, 11}` S-unit non-trivial witness): `|2^3 * 3 - 5 * 7| = 11`. -/
theorem quaternary_s_unit_witness :
    |(2 : ℤ) ^ 3 * 3 ^ 1 - 5 ^ 1 * 7 ^ 1| = 11 ^ 1 := by
  norm_num

/-- H6c (Support-prime valuation pivot): in `2^a * 3^b = n`, the exponent `a` is recovered
exactly by `padicValNat 2 n`. -/
theorem quaternary_support_prime_pivot (a b n : ℕ) (heq : 2 ^ a * 3 ^ b = n) :
    padicValNat 2 n = a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← heq, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow]
  have hndvd : ¬ 2 ∣ 3 ^ b := by
    intro hdvd
    have h2 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
    omega
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

/-- H6c (All-even sign-folding mod-8 obstruction): if `2^a * 3^b = 5^(2c) * 7^(2d) + 11^(2e)`,
then unconditionally `a = 1` for ALL `b, c, d, e : ℕ`! -/
theorem quaternary_all_even_sign_folding_forces_a_eq_one (a b c d e : ℕ)
    (heq : 2 ^ a * 3 ^ b = 5 ^ (2 * c) * 7 ^ (2 * d) + 11 ^ (2 * e)) :
    a = 1 := by
  have hmod_sq : ∀ m k : ℕ, m % 8 = 1 → m ^ k % 8 = 1 := by
    intro m k hm
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hm]
  have h5 : 5 ^ (2 * c) % 8 = 1 := by
    rw [pow_mul]; exact hmod_sq (5 ^ 2) c (by norm_num)
  have h7 : 7 ^ (2 * d) % 8 = 1 := by
    rw [pow_mul]; exact hmod_sq (7 ^ 2) d (by norm_num)
  have h11 : 11 ^ (2 * e) % 8 = 1 := by
    rw [pow_mul]; exact hmod_sq (11 ^ 2) e (by norm_num)
  have hrhs_mod : (5 ^ (2 * c) * 7 ^ (2 * d) + 11 ^ (2 * e)) % 8 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, h5, h7, h11]
  have hlhs_mod : (2 ^ a * 3 ^ b) % 8 = 2 := by
    rw [heq]; exact hrhs_mod
  by_cases ha0 : a = 0
  · subst ha0
    have hodd : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hodd_b := hodd b
    have hmod2 : (2 ^ 0 * 3 ^ b) % 2 = 0 := by omega
    simp only [pow_zero, one_mul] at hmod2
    omega
  · by_cases ha1 : a = 1
    · exact ha1
    · have ha2 : 2 ≤ a := by omega
      have hdvd4 : 4 ∣ 2 ^ a * 3 ^ b := by
        refine dvd_mul_of_dvd_left ?_ _
        have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha2
        simpa using this
      have hmod4 : (2 ^ a * 3 ^ b) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd4
      omega

end Max.Hypotheses.Diophantine.PellAndQuaternarySUnits
