import Max.Arithmetic.DyadicPencilReturn

/-! The second difference determines exactly when the quadratic orbit has
full length. An odd multiple of a power of two preserves its leading binary
relation up to the common shift. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {V n m : ℕ}

/-- Raising the three branch polynomials to the same power multiplies the
second difference, modulo twice its scale, by the formal derivative. -/
private theorem raise_difference (x s A B : ℤ[X]) (j : ℕ) :
    ∃ U W : ℤ[X],
      (x + 8 * s * A) ^ (j + 1) = x ^ (j + 1) + 8 * s * U ∧
      (x + 16 * s * A + 64 * s * B) ^ (j + 1) =
        x ^ (j + 1) + 16 * s * U + 64 * s * ((j + 1 : ℤ[X]) * x ^ j * B + 2 * W) := by
  induction j with
  | zero => exact ⟨A, 0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨U, W, hu, hw⟩ := ih
    let D := (j + 1 : ℤ[X]) * x ^ j * B + 2 * W
    refine ⟨A * x ^ (j + 1) + x * U + 8 * s * A * U,
      x * W + s * (A * U + 8 * (A * D + B * U) + 32 * B * D), ?_, ?_⟩
    · rw [pow_succ _ (j + 1), hu, pow_succ _ (j + 1)]
      ring
    · rw [pow_succ _ (j + 1), hw, pow_succ _ (j + 1), Nat.cast_succ, pow_succ _ j]
      unfold D
      ring

private theorem odd_difference (A B : ℤ[X]) (j : ℕ)
    (ha : (X - 8) ^ (2 ^ m) = X ^ (2 ^ m) + 8 * 2 ^ m * A)
    (hb : (X - 80) ^ (2 ^ m) = X ^ (2 ^ m) + 16 * 2 ^ m * A + 64 * 2 ^ m * B)
    (hn : n = 2 ^ m * (2 * j + 1)) :
    ∃ U W : ℤ[X],
      (X - 8) ^ n = X ^ n + 8 * 2 ^ m * U ∧
      (X - 80) ^ n = X ^ n + 16 * 2 ^ m * U +
        64 * 2 ^ m * (X ^ (2 ^ m * (2 * j)) * B + 2 * W) := by
  obtain ⟨U, W, hu, hw⟩ := raise_difference (X ^ (2 ^ m)) (2 ^ m) A B (2 * j)
  refine ⟨U, W + (j : ℤ[X]) * X ^ (2 ^ m * (2 * j)) * B, ?_, ?_⟩
  · rw [hn, pow_mul, ha, hu, pow_mul]
  · rw [hn, pow_mul, hb, hw, pow_mul, pow_mul X (2 ^ m) (2 * j), Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem scaled_filter (hv : 4 ≤ V) (hm : m ≤ 2 * V - 6) (U W F : ℤ[X])
    (hu : (X - 8) ^ n = X ^ n + 8 * 2 ^ m * U)
    (hw : (X - 80) ^ n = X ^ n + 16 * 2 ^ m * U + 64 * 2 ^ m * (F + 2 * W)) :
    pair n (2 ^ V) 0 F = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  let d := (2 : ℤ[X]) ^ (2 * (4 + k) - 6 - m)
  have hd : (2 : ℤ[X]) ^ m * d = 2 ^ (k + k + 2) := by
    unfold d
    rw [← pow_add, show m + (2 * (4 + k) - 6 - m) = k + k + 2 by omega]
  rw [pair_zero_iff]
  refine ⟨-(2 ^ k * U), -W, -d, d, d, ?_, ?_⟩
  · rw [hu, map_pow, C_ofNat]
    linear_combination -8 * U * hd
  · rw [hu, hw, map_pow, C_ofNat]
    linear_combination -64 * (F + 2 * W) * hd

/-- Off the period the final quadratic iterate vanishes. At even orders
the preceding one vanishes too. -/
theorem q_drop (hv : 4 ≤ V) (hn : ¬period V ∣ n) :
    q n (2 ^ V) < n ∧ (Even n → q n (2 ^ V) + 2 ≤ n) := by
  have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨m, _, ⟨j, rfl⟩, hm⟩ := Nat.exists_eq_two_pow_mul_odd hn₀
  have hl : m ≤ 2 * V - 6 := by
    by_contra! h
    exact hn (hm ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (show 2 * V - 5 ≤ m by omega)) _)
  by_cases h : m = 0
  · subst m
    obtain ⟨U, W, hu, hw⟩ := odd_difference (-1) (-1) j (by norm_num; ring) (by norm_num; ring) hm
    have hz := scaled_filter hv hl U W _ hu hw
    simp only [pow_zero, one_mul] at hm hz
    have he : (delta n (2 ^ V) ^ (2 * j)) (beta n (2 ^ V)) = 0 := by
      simpa [pair, act, step_pow_reduce, beta, residue] using hz
    have ht : q n (2 ^ V) ≤ 2 * j :=
      (length_le_iff _ _ ⟨_, kill_beta n (2 ^ V)⟩ _).mpr he
    exact ⟨by omega, by rintro ⟨k, hk⟩; omega⟩
  obtain ⟨A, B, ha, hb, hr⟩ := doubling m
  obtain ⟨R, hR⟩ := hr (by omega)
  obtain ⟨U, W, hu, hw⟩ := odd_difference A B j ha hb hm
  have hz := scaled_filter hv hl U W _ hu hw
  have hm₂ : 2 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  have ht : 2 ≤ n := by omega
  rw [hR, mul_add, ← mul_assoc, ← pow_add, show 2 ^ m * (2 * j) + (2 ^ m - 2) = n - 2 by omega,
    mul_left_comm _ (2 : ℤ[X])] at hz
  rw [← zero_add (0 : ℤ[X]), ← mul_zero (2 : ℤ[X]), pair_even, mul_sub, mul_one, ← pow_succ] at hz
  have he : (delta n (2 ^ V) ^ (n - 2)) (beta n (2 ^ V)) =
      (delta n (2 ^ V) ^ (n - 2 + 1)) (beta n (2 ^ V)) := by
    simpa [pair, act, map_sub, sub_eq_zero, step_pow_reduce, beta, residue] using hz
  have hh := congrArg (delta n (2 ^ V)) he
  rw [← End.mul_apply, ← End.mul_apply, ← pow_succ', ← pow_succ',
    show n - 2 + 1 + 1 = n by omega, kill_beta] at hh
  have hq : q n (2 ^ V) ≤ n - 2 :=
    (length_le_iff _ _ ⟨_, kill_beta n (2 ^ V)⟩ _).mpr (he.trans hh)
  omega

/-- The multiples of the return period are exactly the orders at which
the quadratic orbit has full length. -/
theorem q_full_iff (hv : 4 ≤ V) : q n (2 ^ V) = n ↔ period V ∣ n := by
  constructor
  · exact fun h => by_contra fun hn => (q_drop hv hn).1.ne h
  rintro ⟨k, rfl⟩
  induction k with
  | zero => simpa using q_le 0 ((2 : ℤ) ^ V)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, q_return (by positivity) (period_returns (by omega)), ih]

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
