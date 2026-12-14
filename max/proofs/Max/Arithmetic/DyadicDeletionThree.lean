import Max.Arithmetic.DyadicDeletionIterates

/-!. The odd - order collision and the exact deletion test at depth three. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

private theorem last_relation (hn : 1 ≤ n) (a b : ℤ)
    (hz : (delta n 8 ^ (n - 1)) (a • alpha n 8 + b • beta n 8) = 0) :
    a % 2 = b % 2 ∧ (Even n → a % 2 = 0) := by
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, he⟩ := equations a b hz
  obtain ⟨x, hx⟩ := near_top 8 D (show n ≤ n from le_rfl)
  obtain ⟨y, hy⟩ := near_top 80 E (show n ≤ n from le_rfl)
  rw [← hd, coeff_sub, coeff_X_pow_mul', if_pos le_rfl, coeff_C_mul, coeff_sub,
    coeff_C_mul, coeff_C_mul] at hx
  rw [← he, coeff_sub, coeff_X_pow_mul', if_pos le_rfl, coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul] at hy
  norm_num at hx hy
  obtain ⟨c, hc⟩ : (8 : ℤ) ∣ D.coeff 0 - E.coeff 0 := by omega
  have h : (n : ℤ) * D.coeff 0 - n * E.coeff 0 = 8 * (n * c) := by
    rw [← mul_sub, hc, mul_left_comm]
  obtain ⟨r, hr⟩ := near_top 8 D (show n - 1 ≤ n by omega)
  obtain ⟨s, hs⟩ := near_top 80 E (show n - 1 ≤ n by omega)
  rw [← hd, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_X_pow_self, show n - (n - 1) = 1 by omega,
    Nat.choose_symm hn, Nat.choose_one_right] at hr
  rw [← he, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_self, show n - (n - 1) = 1 by omega,
    Nat.choose_symm hn, Nat.choose_one_right] at hs
  norm_num [mul_assoc] at hr hs
  constructor
  · omega
  · rintro ⟨m, hm⟩
    have heven : (n : ℤ) * D.coeff 0 = 2 * (m * D.coeff 0) := by
      rw [hm, Nat.cast_add, add_mul, two_mul]
    omega

private theorem expand_power (k : ℕ) (a : ℤ[X]) :
    ∃ R : ℤ[X], (X - a) ^ (k + 1) = X ^ (k + 1) -
      a * (k + 1 : ℤ[X]) * X ^ k + a ^ 2 * R := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨R, hr⟩ := ih
    refine ⟨(X - a) * R + (k + 1 : ℤ[X]) * X ^ k, ?_⟩
    rw [pow_succ _ (k + 1), hr, pow_succ _ (k + 1), pow_succ _ k, Nat.cast_succ]
    ring

/-- At odd orders, the two nonzero last iterates coincide. -/
theorem collision (ho : Odd n) :
    (delta n 8 ^ (n - 1)) (alpha n 8 + beta n 8) = 0 := by
  cases n with
  | zero => simp at ho
  | succ k =>
    obtain ⟨R, hr⟩ := expand_power k 8
    obtain ⟨S, hs⟩ := expand_power k 80
    let A : ℤ[X] := C (k + 1 : ℤ) * X ^ k + C (-8) * R
    let B : ℤ[X] := C (k + 1 : ℤ) * X ^ k + C 2 * (R - 50 * S)
    let gen := fun u => generator (k + 1) 8 u 0
    have he : act (k + 1) 8 (X ^ (k + 1)) (gen 0) =
        act (k + 1) 8 A (gen 1) + act (k + 1) 8 B (gen 2) := by
      apply Subtype.ext
      apply ((value_rep _ _ _).eq_iff ((act_generator _ _ 1 _).add
        (act_generator _ _ 2 _))).mpr
      intro j
      fin_cases j <;> simp (config := { decide := true }) [node, weight, A, B]
      · rw [hr]
        exact dvd_of_eq (by ring)
      · rw [hs]
        exact dvd_of_eq (by ring)
    have hv := congrArg (reduce (k + 1) 8) he
    unfold gen A B at hv
    rw [act_value_zero, map_add, act_add, act_add, act_scale, act_scale, act_scale, act_scale,
      act_pow, act_pow, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      step_pow_reduce, step_pow_reduce] at hv
    obtain ⟨m, hm⟩ : Odd (k + 1 : ℤ) := by exact_mod_cast ho
    rw [show (-8 : ℤ) = -4 + -4 by decide, add_smul (-4 : ℤ), double_zero, add_zero,
      show (2 : ℤ) = 1 + 1 by decide, add_smul (1 : ℤ), double_zero, add_zero] at hv
    rw [hm, two_mul, add_smul, add_smul, double_zero, zero_add, one_smul,
      add_smul, add_smul, double_zero, zero_add, one_smul] at hv
    rw [map_add]
    exact hv.symm

private theorem kill_linear (hn : 1 ≤ n) : (delta n 8 ^ n) (alpha n 8) = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [transfer (by decide : (8 : ℤ) * 18 = 144), show (18 : ℤ) = 9 + 9 by decide,
      add_mul, add_smul, double_zero]

theorem three_axes (hn : 1 ≤ n) : p n 8 = n ∧ q n 8 = n := by
  have ha : Dies (delta n 8) (alpha n 8) := ⟨_, kill_linear hn⟩
  have hb : Dies (delta n 8) (beta n 8) := ⟨_, kill_beta n 8⟩
  have ht : length (delta n 8) (alpha n 8) ≤ n :=
    (length_le_iff _ _ ha n).mpr (kill_linear hn)
  have hp : ¬ length (delta n 8) (alpha n 8) ≤ n - 1 := by
    rw [length_le_iff _ _ ha]
    intro hz
    exact absurd (last_relation hn 1 0 (by simpa using hz)).1 (by decide)
  have hq : ¬ length (delta n 8) (beta n 8) ≤ n - 1 := by
    rw [length_le_iff _ _ hb]
    intro hz
    exact absurd (last_relation hn 0 1 (by simpa using hz)).1 (by decide)
  have := q_le n 8
  unfold q at this
  unfold p q
  omega

private theorem previous (hn : 2 ≤ n) :
    (delta n 8 ^ (n - 2)) (alpha n 8 + beta n 8) ≠ 0 := by
  intro hz
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, _⟩ :=
    equations (h := 8) (n := n) (k := n - 2) 1 1 (by simpa using hz)
  obtain ⟨r, hr⟩ := near_top 8 D (show n - 2 ≤ n by omega)
  rw [← hd, map_one, one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul,
    coeff_sub, coeff_X_pow_self, coeff_C_mul, show n - (n - 2) = 2 by omega,
    Nat.choose_symm hn] at hr
  norm_num [mul_assoc] at hr
  omega

theorem three_coupled (hn : 1 ≤ n) :
    length (delta n 8) (alpha n 8 + beta n 8) = n - n % 2 := by
  have hd : (delta n 8 ^ n) (alpha n 8 + beta n 8) = 0 := by
    rw [map_add, kill_linear hn, kill_beta, zero_add]
  have hr : Dies (delta n 8) (alpha n 8 + beta n 8) := ⟨_, hd⟩
  have hu := (length_le_iff _ _ hr n).mpr hd
  rcases Nat.even_or_odd n with he | ho
  · have hl : ¬ length (delta n 8) (alpha n 8 + beta n 8) ≤ n - 1 := by
      rw [length_le_iff _ _ hr]
      intro hz
      exact absurd ((last_relation hn 1 1 (by simpa using hz)).2 he) (by decide)
    obtain ⟨m, hm⟩ := he
    omega
  · have hx := (length_le_iff _ _ hr _).mpr (collision ho)
    obtain ⟨m, hm⟩ := ho
    by_cases h : 2 ≤ n
    · have hl := mt (length_le_iff _ _ hr _).mp (previous h)
      omega
    · omega

/-- The cost of coupling is exactly one at every odd order. -/
theorem three_cost (hn : 1 ≤ n) : coupled n 8 = simplified n 8 + n % 2 := by
  have hs := simplified_add n 8
  have hc := coupled_add n 8
  rw [(three_axes hn).1] at hs
  rw [three_coupled hn] at hc
  omega

open DyadicBlock DyadicExchange DyadicFrontier

theorem three {U : ℤ} (hn : 1 ≤ n) (hu : depth (U - 1) = 3) :
    (∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ 3) false k) ↔ Even n := by
  have hu' : depth (U - 1) = ((3 : ℕ) : ℕ∞) := hu
  rw [deletion hn (le_refl 3) hu', ← deletion_iff, Nat.even_iff]
  change simplified n 8 = coupled n 8 ↔ _
  rw [three_cost hn]
  omega

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
