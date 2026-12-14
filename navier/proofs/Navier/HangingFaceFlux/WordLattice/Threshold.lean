import Mathlib.Tactic

/-! W9, arithmetic over `ℕ`, with the contact fraction in `ℚ`: nothing here reads a kernel.
A word `e` is compared with the threshold `n / d` exactly by `e * d < n` (below) or
`n ≤ e * d` (at or above). A band `[L, U]` encloses the threshold when
`L * d ≤ n ∧ n ≤ U * d`. The band rule calls `e` below when `e < L`, at or above when `U ≤ e`,
and decides nothing for `L ≤ e < U`.

Proved: `exact_below_band`, `exact_above_band`, `exact_refines_band`, `exact_above_iff`,
`floor_ambiguous_every_band`, `exact_contact`, `exact_contact_unique`, `threshold_product_le`,
`threshold_product_lt`. Controls: `band_outside_control`, `band_below_control`,
`denominator_control`, `integral_threshold_control`, `fractional_threshold_control`,
`floor_band_controls`, `exact_contact_control`, `threshold_product_control`. -/

namespace Navier.HangingFaceFlux.WordLattice

variable {e d n L U : ℕ}

/-- For `0 < d` and `L * d ≤ n`, every `e < L` has `e * d < n`. -/
theorem exact_below_band (hd : 0 < d) (hL : L * d ≤ n) (he : e < L) : e * d < n :=
  (Nat.mul_lt_mul_of_pos_right he hd).trans_le hL

/-- For `n ≤ U * d`, every `U ≤ e` has `n ≤ e * d`. -/
theorem exact_above_band (hU : n ≤ U * d) (he : U ≤ e) : n ≤ e * d :=
  hU.trans (Nat.mul_le_mul_right d he)

/-- For `0 < d` and a band `[L, U]` enclosing `n / d`, the exact rule agrees with the band rule
wherever the band rule decides. -/
theorem exact_refines_band (hd : 0 < d) (hb : L * d ≤ n ∧ n ≤ U * d) :
    (e < L → e * d < n) ∧ (U ≤ e → n ≤ e * d) :=
  ⟨exact_below_band hd hb.1, exact_above_band hb.2⟩

/-- For `0 < d`, the exact rule calls `e` at or above `n / d` iff `⌈n / d⌉ ≤ e`. -/
theorem exact_above_iff (hd : 0 < d) : n ≤ e * d ↔ (n + d - 1) / d ≤ e := by
  have key : (n + d - 1) / d < e + 1 ↔ n + d - 1 < (e + 1) * d := Nat.div_lt_iff_lt_mul hd
  rw [add_mul, one_mul] at key
  omega

/-- For `n % d ≠ 0` and a band `[L, U]` enclosing `n / d`, the floor word `n / d` lies in
`[L, U)`, where the band rule decides nothing. `0 < d` follows from the hypotheses. -/
theorem floor_ambiguous_every_band (hf : n % d ≠ 0) (hb : L * d ≤ n ∧ n ≤ U * d) :
    L ≤ n / d ∧ n / d < U := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp only [Nat.mod_zero, mul_zero, nonpos_iff_eq_zero] at hf hb
      exact absurd hb.2 hf
    · exact h
  refine ⟨(Nat.le_div_iff_mul_le hd).2 hb.1, (Nat.div_lt_iff_lt_mul hd).2 ?_⟩
  rcases hb.2.lt_or_eq with h | h
  · exact h
  · exact absurd (by rw [h, Nat.mul_mod_left]) hf

/-- For `e₀ * d < n ≤ e₁ * d`, a rational `t` lies in `(0, 1]` and solves
`e₀ + t (e₁ - e₀) = n / d` iff `t = (n - d e₀) / (d (e₁ - e₀))`. -/
theorem exact_contact {e₀ e₁ : ℕ} (h₀ : e₀ * d < n) (h₁ : n ≤ e₁ * d) (t : ℚ) :
    ((0 < t ∧ t ≤ 1) ∧ (e₀ : ℚ) + t * ((e₁ : ℚ) - e₀) = (n : ℚ) / d) ↔
      t = ((n : ℚ) - d * e₀) / (d * ((e₁ : ℚ) - e₀)) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp only [mul_zero] at h₀ h₁
      omega
    · exact h
  have he : e₀ < e₁ := Nat.lt_of_mul_lt_mul_right (h₀.trans_le h₁)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have he' : (0 : ℚ) < (e₁ : ℚ) - e₀ := by
    have : (e₀ : ℚ) < e₁ := by exact_mod_cast he
    linarith
  have h₀' : (e₀ : ℚ) * d < n := by exact_mod_cast h₀
  have h₁' : (n : ℚ) ≤ e₁ * d := by exact_mod_cast h₁
  have hD : (0 : ℚ) < d * ((e₁ : ℚ) - e₀) := mul_pos hd' he'
  constructor
  · rintro ⟨-, h⟩
    rw [eq_div_iff hd'.ne'] at h
    rw [eq_div_iff hD.ne']
    linear_combination h
  · rintro rfl
    refine ⟨⟨div_pos (by linarith) hD, (div_le_one hD).2 (by linarith)⟩, ?_⟩
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ he'.ne', sub_div,
      mul_div_cancel_left₀ _ hd'.ne']
    ring

/-- For `e₀ * d < n ≤ e₁ * d`, exactly one rational `t` in `(0, 1]` solves
`e₀ + t (e₁ - e₀) = n / d`. -/
theorem exact_contact_unique {e₀ e₁ : ℕ} (h₀ : e₀ * d < n) (h₁ : n ≤ e₁ * d) :
    ∃! t : ℚ, (0 < t ∧ t ≤ 1) ∧ (e₀ : ℚ) + t * ((e₁ : ℚ) - e₀) = (n : ℚ) / d :=
  ⟨_, (exact_contact h₀ h₁ _).2 rfl, fun t ht => (exact_contact h₀ h₁ t).1 ht⟩

/-- For `e < 2 ^ 32` and `d < 2 ^ 32`, `e * d ≤ (2 ^ 32 - 1) ^ 2`. -/
theorem threshold_product_le (he : e < 2 ^ 32) (hd : d < 2 ^ 32) : e * d ≤ (2 ^ 32 - 1) ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- For `e < 2 ^ 32` and `d < 2 ^ 32`, `e * d < 2 ^ 64`. -/
theorem threshold_product_lt (he : e < 2 ^ 32) (hd : d < 2 ^ 32) : e * d < 2 ^ 64 :=
  (threshold_product_le he hd).trans_lt (by norm_num)

/-! ## Controls

Each control fixes `(e, d, n, L, U)` or `(e₀, e₁, n, d)`, meets all but one hypothesis of the
named theorem, and fails its conclusion. -/

/-- Band `[5, 6]` and threshold `3 / 1`, which the band does not enclose (`3 < 5 * 1`). At
`e = 4` the band rule calls the word below (`4 < 5`) while it is past the threshold
(`3 ≤ 4 * 1`). Every other hypothesis of `exact_refines_band` holds. -/
theorem band_outside_control :
    0 < 1 ∧ ¬ 5 * 1 ≤ 3 ∧ 3 ≤ 6 * 1 ∧ 4 < 5 ∧ ¬ 4 * 1 < 3 := by
  decide

/-- Band `[1, 1]` and threshold `3 / 1`, which the band does not enclose (`1 * 1 < 3`). At
`e = 2` the band rule calls the word at or above (`1 ≤ 2`) while it is below the threshold
(`2 * 1 < 3`). Every other hypothesis of `exact_refines_band` holds. -/
theorem band_below_control :
    0 < 1 ∧ 1 * 1 ≤ 3 ∧ ¬ 3 ≤ 1 * 1 ∧ 1 ≤ 2 ∧ ¬ 3 ≤ 2 * 1 := by
  decide

/-- Denominator zero. With `n = 0` and band `[1, 1]`, `1 * 0 ≤ 0 ≤ 1 * 0` holds and
`e = 0 < 1`, yet `¬ 0 * 0 < 0`: `exact_refines_band` and `exact_below_band` need `0 < d`. With
`n = 1` and `e = 0`, `¬ 1 ≤ 0 * 0` while `(1 + 0 - 1) / 0 ≤ 0`: `exact_above_iff` needs
`0 < d`. -/
theorem denominator_control :
    ((1 * 0 ≤ 0 ∧ 0 ≤ 1 * 0) ∧ 0 < 1 ∧ ¬ 0 * 0 < 0) ∧ ¬ 1 ≤ 0 * 0 ∧ (1 + 0 - 1) / 0 ≤ 0 := by
  decide

/-- Integral threshold `655360 / 2` and the singleton band `[327680, 327680]`, which encloses
it. The floor word `327680` is not below `U`, so `floor_ambiguous_every_band` needs
`n % d ≠ 0`. This band decides every word `e : ℕ` and agrees with the exact rule there; at
`e = L = 327680`, `¬ e * d < n`, so `exact_below_band` needs `e < L`. -/
theorem integral_threshold_control :
    (327680 * 2 ≤ 655360 ∧ 655360 ≤ 327680 * 2) ∧ 655360 % 2 = 0 ∧ ¬ 655360 / 2 < 327680 ∧
      ∀ e : ℕ, (e < 327680 ∨ 327680 ≤ e) ∧ (e < 327680 ↔ e * 2 < 655360) ∧
        (327680 ≤ e ↔ 655360 ≤ e * 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun e => ⟨by omega, by omega, by omega⟩⟩

/-- Fractional threshold `655361 / 2` and the band `[327680, 327681]`, which encloses it. The
word `327680` is not below the band (`327680 ≤ 327680`) yet is below the threshold
(`327680 * 2 < 655361`): `e < L` is strictly stronger than `e * d < n`, and at `e < U` the
conclusion of `exact_above_band` fails. Every word `e : ℕ` is below the threshold iff
`e ≤ 327680`. -/
theorem fractional_threshold_control :
    (327680 * 2 ≤ 655361 ∧ 655361 ≤ 327681 * 2) ∧ 655361 % 2 ≠ 0 ∧
      (327680 ≤ 327680 ∧ 327680 < 327681 ∧ 327680 * 2 < 655361) ∧
      ∀ e : ℕ, e * 2 < 655361 ↔ e ≤ 327680 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun e => by omega⟩

/-- Threshold `7 / 2` with bands `[5, 6]` and `[1, 3]`, each failing one half of the enclosure
hypothesis of `floor_ambiguous_every_band` and meeting the other and `n % d ≠ 0`: the floor
word `3` is below `5`, and is not below `3`. -/
theorem floor_band_controls :
    (7 % 2 ≠ 0 ∧ ¬ 5 * 2 ≤ 7 ∧ 7 ≤ 6 * 2 ∧ ¬ 5 ≤ 7 / 2) ∧
      (7 % 2 ≠ 0 ∧ 1 * 2 ≤ 7 ∧ ¬ 7 ≤ 3 * 2 ∧ ¬ 7 / 2 < 3) := by
  decide

/-- `(e₀, e₁, n, d) = (1, 2, 1, 1)` meets `n ≤ e₁ * d` but not `e₀ * d < n`, and
`(0, 1, 2, 1)` meets `e₀ * d < n` but not `n ≤ e₁ * d`; in both no rational `t` in `(0, 1]`
solves `e₀ + t (e₁ - e₀) = n / d`. Each hypothesis of `exact_contact` is needed. -/
theorem exact_contact_control :
    (¬ 1 * 1 < 1 ∧ 1 ≤ 2 * 1 ∧ ¬ ∃ t : ℚ, (0 < t ∧ t ≤ 1) ∧
      ((1 : ℕ) : ℚ) + t * (((2 : ℕ) : ℚ) - ((1 : ℕ) : ℚ)) = ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ∧
    (0 * 1 < 2 ∧ ¬ 2 ≤ 1 * 1 ∧ ¬ ∃ t : ℚ, (0 < t ∧ t ≤ 1) ∧
      ((0 : ℕ) : ℚ) + t * (((1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) = ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩ <;>
    rintro ⟨t, ⟨h0, h1⟩, h⟩ <;> norm_num at h <;> linarith

/-- With `d = 2 ^ 32 - 1 < 2 ^ 32`, the word `e = 2 ^ 32 + 2` has `2 ^ 64 ≤ e * d`, and
`2 ^ 32 + 1` does not; the same with the factors exchanged. Each hypothesis of
`threshold_product_lt` is needed. -/
theorem threshold_product_control :
    2 ^ 32 - 1 < 2 ^ 32 ∧ (2 ^ 32 + 1) * (2 ^ 32 - 1) < 2 ^ 64 ∧
      ¬ (2 ^ 32 + 2) * (2 ^ 32 - 1) < 2 ^ 64 ∧ ¬ (2 ^ 32 - 1) * (2 ^ 32 + 2) < 2 ^ 64 := by
  norm_num

end Navier.HangingFaceFlux.WordLattice
