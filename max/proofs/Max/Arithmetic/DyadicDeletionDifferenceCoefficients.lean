import Max.Arithmetic.DyadicDeletionIterates

/-! Eliminate the constant cofactor between the coefficients immediately
below the order. The same two binomial combinations control both branches. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Polynomial

set_option autoImplicit false

noncomputable section

variable {n V : ℕ}

/-- Degree n−i with zero padding below degree zero. -/
private def below (a : ℤ) (n i : ℕ) (D : ℤ[X]) : ℤ :=
  (X ^ i * ((X - C a) ^ n * D)).coeff n

private theorem below_step (a : ℤ) (n i : ℕ) (D : ℤ[X]) :
    below a n i D = (-a) ^ i * n.choose i * D.coeff 0 + below a n (i + 1) D.divX := by
  have h : (X ^ i * (X - C a) ^ n).coeff n = (-a) ^ i * n.choose i := by
    rw [coeff_X_pow_mul']
    split_ifs with hi
    · rw [sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow, Nat.sub_sub_self hi, Nat.choose_symm hi]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]
  unfold below
  rw [← mul_assoc, ← h]
  conv_lhs => lhs; rhs; rw [← X_mul_divX_add D]
  rw [mul_add, coeff_add, coeff_mul_C, pow_succ]
  ring_nf

private theorem below_tail (a : ℤ) (n i : ℕ) (D : ℤ[X]) : a ^ i ∣ below a n i D := by
  rw [below, coeff_X_pow_mul']
  split_ifs with hi
  · obtain ⟨r, hr⟩ := near_top a D (show n - i ≤ n by omega)
    rw [hr, Nat.sub_sub_self hi, pow_succ]
    have h : a ^ i ∣ (-a) ^ i := pow_dvd_pow_of_dvd (by simp) i
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  exact dvd_zero _

private def minorA (n : ℕ) : ℤ := (n.choose 2 : ℤ) ^ 2 - n * (n.choose 3 : ℤ)
private def minorB (n : ℕ) : ℤ := (n : ℤ) * n.choose 4 - n.choose 2 * (n.choose 3 : ℤ)

private theorem even_minor (hn : 3 ≤ n) (ho : Odd n) : Even (minorA n) := by
  have hc := congrArg Nat.cast (α := ℕ) (β := ℤ) (n.choose_succ_right_eq 2)
  norm_num [Nat.cast_sub (show 2 ≤ n by omega)] at hc
  obtain ⟨m, hm⟩ : Odd (n : ℤ) := by exact_mod_cast ho
  obtain ⟨r, hr⟩ := Int.even_mul_pred_self (n.choose 2)
  have h : 3 * minorA n = 2 * (3 * r + (2 - 2 * m ^ 2) * n.choose 2) := by
    unfold minorA
    rw [hm] at hc ⊢
    linear_combination 3 * hr - (2 * m + 1) * hc
  rw [even_iff_two_dvd]
  omega

/-- Multiply by n and cancel D₀ using degree n−1. The minor in the fourth
power term of the first identity reappears in the second identity. -/
private theorem eliminate (hn : 3 ≤ n) (a : ℤ) (D : ℤ[X]) :
    ∃ r s : ℤ,
      (n : ℤ) * ((X - C a) ^ n * D).coeff (n - 2) +
        a * n.choose 2 * ((X - C a) ^ n * D).coeff (n - 1) =
        a ^ 3 * minorA n * D.coeff 1 + a ^ 4 * minorB n * D.coeff 2 + a ^ 5 * r ∧
      (n : ℤ) * ((X - C a) ^ n * D).coeff (n - 3) -
        a ^ 2 * n.choose 3 * ((X - C a) ^ n * D).coeff (n - 1) =
        a ^ 4 * minorB n * D.coeff 1 + a ^ 5 * s := by
  have h (i : ℕ) (hi : i ≤ n) :
      ((X - C a) ^ n * D).coeff (n - i) = below a n i D := by
    rw [below, coeff_X_pow_mul', if_pos hi]
  obtain ⟨u, hu⟩ := below_tail a n 4 D.divX.divX.divX
  obtain ⟨v, hv⟩ := below_tail a n 5 D.divX.divX.divX
  obtain ⟨w, hw⟩ := below_tail a n 5 D.divX.divX
  rw [h 1 (by omega), h 2 (by omega), h 3 hn]
  rw [below_step a n 1, below_step a n 2 D.divX, below_step a n 3 D.divX.divX,
    below_step a n 2 D, below_step a n 3 D.divX, below_step a n 4 D.divX.divX,
    below_step a n 3 D, below_step a n 4 D.divX]
  refine ⟨(n : ℤ) * v + (n.choose 2 : ℤ) * u,
    (n : ℤ) * w + (n.choose 3 : ℤ) * ((n.choose 3 : ℤ) * D.coeff 2 - a * u), ?_, ?_⟩ <;>
    norm_num [hu, hv, hw, coeff_divX, minorA, minorB] <;> ring

/-- The coefficient two below the order at 80 is forced by the coefficients
one, two and three below the order at 8, together with the agreement of the
linear cofactors modulo eight.

If the second minor is even, compare the first identities at 80 and 8
using 80³ = 1000 · 8³. If it is odd, multiply by that minor and compare
instead with the second identity at 8 using 80³ = 125 · 8⁴. In either case
the error is divisible by 65536. -/
theorem transfer_two (hn : 3 ≤ n) (ho : Odd n) (hV : V ≤ 14) (D E : ℤ[X])
    (hc : (8 : ℤ) ∣ E.coeff 1 - D.coeff 1)
    (hd₁ : (2 : ℤ) ^ (V + 1) ∣ ((X - C 8) ^ n * D).coeff (n - 1))
    (hd₂ : (2 : ℤ) ^ V ∣ ((X - C 8) ^ n * D).coeff (n - 2))
    (hd₃ : (2 : ℤ) ^ (V + 1) ∣ ((X - C 8) ^ n * D).coeff (n - 3))
    (he₁ : (2 : ℤ) ^ (V + 2) ∣ ((X - C 80) ^ n * E).coeff (n - 1)) :
    (2 : ℤ) ^ (V + 2) ∣ ((X - C 80) ^ n * E).coeff (n - 2) := by
  obtain ⟨r, s, hr, hs⟩ := eliminate hn 8 D
  obtain ⟨p, _, hp, _⟩ := eliminate hn 80 E
  obtain ⟨d, hd⟩ := hc
  obtain ⟨a, ha⟩ := even_minor hn ho
  have hm : (2 : ℤ) ^ (V + 2) ∣ 65536 := pow_dvd_pow _ (show V + 2 ≤ 16 by omega)
  have hc' : IsCoprime ((2 : ℤ) ^ (V + 2)) (n : ℤ) := (ho.coprime_two_left.pow_left _).isCoprime
  apply hc'.dvd_of_dvd_mul_left
  rw [← dvd_add_left (dvd_mul_of_dvd_right he₁ ((80 : ℤ) * n.choose 2))]
  rcases Int.even_or_odd (minorB n) with ⟨b, hb⟩ | hb
  · have hM := dvd_add (dvd_mul_of_dvd_right hd₂ (n : ℤ))
      (dvd_mul_of_dvd_right ((pow_dvd_pow 2 (by omega : V ≤ V + 1)).trans hd₁)
        ((8 : ℤ) * n.choose 2))
    rw [hr] at hM
    have h₀ := mul_dvd_mul (by decide : (2 : ℤ) ^ 2 ∣ 1000) hM
    rw [← pow_add, Nat.add_comm] at h₀
    rw [hp, ← dvd_sub_left h₀]
    apply hm.trans
    rw [ha, hb]
    refine ⟨125 * a * d + 1250 * b * E.coeff 2 - 125 * b * D.coeff 2 +
      50000 * p - 500 * r, ?_⟩
    linear_combination 1024000 * a * hd
  · have hN := dvd_sub (dvd_mul_of_dvd_right hd₃ (n : ℤ))
      (dvd_mul_of_dvd_right hd₁ ((8 : ℤ) ^ 2 * n.choose 3))
    rw [hs] at hN
    have h₀ := mul_dvd_mul (show (2 : ℤ) ∣ 125 * minorA n by rw [ha]; omega) hN
    rw [← pow_succ'] at h₀
    apply (Int.isCoprime_two_left.mpr hb).pow_left.dvd_of_dvd_mul_left
    rw [hp, ← dvd_sub_left h₀]
    apply hm.trans
    rw [ha]
    refine ⟨125 * a * minorB n * d + 625 * minorB n ^ 2 * E.coeff 2 +
      50000 * p * minorB n - 125 * a * s, ?_⟩
    linear_combination 1024000 * a * minorB n * hd

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
