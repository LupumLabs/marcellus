import Max.Hypotheses.PolyMax.Realization.Meridians.Area

/-! # Grouping the longitudes in fours

The equally spaced longitudes split into orbits of quarter turns.
Odd transverse degree cancels within each orbit, independently of
its latitude rule. For even degree we use a common radial moment.
-/

namespace Max.Hypotheses.PolyMax.Realization.Meridians

open Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev groups (D : ℕ) := D/4 + 1
abbrev count (D : ℕ) := 4 * groups D

theorem count_gt (D : ℕ) : D < count D := by unfold count groups; omega

private def root (D : ℕ) := Complex.exp (2 * Real.pi * Complex.I / count D)

private theorem primitive (D : ℕ) : IsPrimitiveRoot (root D) (count D) :=
  Complex.isPrimitiveRoot_exp _ (by have := count_gt D; omega)

private theorem unit_root (D : ℕ) : ‖root D‖ = 1 :=
  (primitive D).norm'_eq_one (by have := count_gt D; omega)

private theorem quarter (D : ℕ) : root D ^ groups D = Complex.I := by
  rw [root, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
  congr 1
  have hn : (groups D : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (D/4)
  rw [count, Nat.cast_mul]
  norm_num
  field_simp
  norm_num

def longitude {D : ℕ} (k : Fin (groups D)) (j : Fin 4) :=
  root D ^ (finProdFinEquiv (j,k)).val

variable {D : ℕ}

theorem unit_longitude (k : Fin (groups D)) (j : Fin 4) : ‖longitude k j‖ = 1 := by
  rw [longitude, norm_pow, unit_root, one_pow]

theorem longitude_eq (k : Fin (groups D)) (j : Fin 4) :
    longitude k j = root D ^ k.val * Complex.I ^ j.val := by
  change root D ^ (k.val + groups D * j.val) = _
  rw [pow_add, pow_mul, quarter]

theorem longitude_inj {k l : Fin (groups D)} {j i : Fin 4}
    (h : longitude k j = longitude l i) : k = l ∧ j = i := by
  have eq : finProdFinEquiv (j,k) = finProdFinEquiv (i,l) :=
    Fin.ext ((primitive D).pow_inj (finProdFinEquiv (j,k)).isLt
      (finProdFinEquiv (i,l)).isLt h)
  exact ⟨congrArg Prod.snd (finProdFinEquiv.injective eq),
    congrArg Prod.fst (finProdFinEquiv.injective eq)⟩

theorem special (D : ℕ) (j : Fin 4) :
    longitude (0 : Fin (groups D)) j = Complex.I ^ j.val := by
  rw [longitude_eq, Fin.val_zero, pow_zero, one_mul]

private theorem odd_sum {b c : ℕ} (odd : Odd (b+c)) (k : Fin (groups D)) :
    ∑ j : Fin 4, phase (longitude k j) b c = 0 := by
  have sq : (phase Complex.I b c)^2 = -1 := by
    rw [← phase_pow, Complex.I_sq, phase, map_neg, map_one, ← pow_add, odd.neg_one_pow]
  simp only [longitude_eq, phase_mul, phase_pow, ← mul_sum]
  rw [Fin.sum_univ_four]
  change (phase (root D) b c) ^ k.val * ((phase Complex.I b c)^0 + (phase Complex.I b c)^1 +
      (phase Complex.I b c)^2 + (phase Complex.I b c)^3) = 0
  rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ _ 2, sq]
  ring

private theorem phase_sum {b c : ℕ} (hb : b < count D) (hc : c < count D)
    (ne : b ≠ c) :
    ∑ k : Fin (groups D), ∑ j : Fin 4, phase (longitude k j) b c = 0 := by
  let r := phase (root D) b c
  have nz : r ≠ 1 := phase_ne (primitive D) hb hc ne
  have pow : r ^ count D = 1 := by
    rw [show r = phase (root D) b c from rfl, ← phase_pow, (primitive D).pow_eq_one]
    simp [phase]
  have eq : ∑ k : Fin (groups D), ∑ j : Fin 4, phase (longitude k j) b c =
      ∑ i : Fin (count D), r ^ i.val := by
    rw [sum_comm, ← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin (groups D) ≃ Fin (count D)),
      Fintype.sum_prod_type]
    simp only [longitude, phase_pow, r]
  rw [eq, Fin.sum_univ_eq_sum_range (fun i => r ^ i)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr nz)
  rw [mul_geom_sum, pow, sub_self, mul_zero]

/-- Only even transverse degrees require a prescribed radial moment. -/
theorem angular {a b c : ℕ} (deg : a+b+c ≤ D)
    (q : Fin (groups D) → ℂ)
    (common : ∀ j, b+c = 2*j → ∀ k, q k = ↑(moment a j)) :
    (∑ k, ∑ i : Fin 4, q k * phase (longitude k i) b c) =
      (count D : ℂ) * mean (mode a b c) := by
  by_cases eq : b = c
  · subst c
    have const := common b (by omega)
    simp only [const, phase_diag (unit_longitude _ _) b, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mean_diagonal, count, Nat.cast_mul]
    ring
  have lt := count_gt D
  have hb : b < count D := by omega
  have hc : c < count D := by omega
  rw [mean_zero (unit_root D) (phase_ne (primitive D) hb hc eq), mul_zero]
  rcases Nat.even_or_odd (b+c) with even | odd
  · obtain ⟨j, hj⟩ := even
    simp only [common j (by omega), ← mul_sum, phase_sum hb hc eq, mul_zero]
  · simp only [← mul_sum, odd_sum odd, mul_zero, sum_const_zero]

end
end Max.Hypotheses.PolyMax.Realization.Meridians
