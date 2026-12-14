import Max.Arithmetic.DyadicDeletionIterates
import Max.Arithmetic.DyadicDeletionShear

/-!. At depth four, two coefficient tests suffice to separate the
linear column from the quadratic column at the possible last common iterate. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Finset

set_option autoImplicit false

noncomputable section

variable {n k : ℕ}

/-- The penultimate iterate survives even after adding any multiple of the
quadratic column. -/
theorem penultimate (hn : 2 ≤ n) (b : ℤ) :
    (delta n 16 ^ (n - 2)) (alpha n 16 + b • beta n 16) ≠ 0 := by
  intro hz
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, _⟩ :=
    equations (h := 16) (n := n) (k := n - 2) 1 b (by simpa using hz)
  simp only [map_one, one_mul] at hd
  obtain ⟨r, hr⟩ := near_top 8 D (show n - 2 ≤ n by omega)
  rw [← hd, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul, coeff_sub,
    coeff_X_pow_self, coeff_C_mul, show n - (n - 2) = 2 by omega, Nat.choose_symm hn] at hr
  norm_num [mul_assoc] at hr
  omega

private theorem twice_choose (hn : 2 ≤ n) :
    2 * (n.choose 2 : ℤ) = n * (n - 1 : ℤ) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℤ) (n.descFactorial_eq_factorial_mul_choose 2)
  norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ n)] at h
  rw [← h, mul_comm]

/-- For even order the last iterate survives too. At the preceding degree
the relation at 80 forces the parity that the top coefficient at 8 forbids. -/
theorem last_even (hn : 2 ≤ n) (he : Even n) (b : ℤ) :
    (delta n 16 ^ (n - 1)) (alpha n 16 + b • beta n 16) ≠ 0 := by
  intro hz
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, hf⟩ :=
    equations (h := 16) (n := n) (k := n - 1) 1 b (by simpa using hz)
  simp only [map_one, one_mul] at hd
  obtain ⟨r, hr⟩ := near_top 8 D (show n - 1 ≤ n by omega)
  obtain ⟨s, hs⟩ := near_top 8 D (show n - 2 ≤ n by omega)
  obtain ⟨t, ht⟩ := near_top 80 E (show n - 2 ≤ n by omega)
  rw [← hd, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul, coeff_sub,
    coeff_X_pow_self, coeff_C_mul, show n - (n - 1) = 1 by omega,
    Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right] at hr
  rw [← hd, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul,
    show n - (n - 2) = 2 by omega, Nat.choose_symm hn] at hs
  rw [← hf, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_add, coeff_C_mul,
    coeff_C_mul, show n - (n - 2) = 2 by omega, Nat.choose_symm hn] at ht
  norm_num [mul_assoc] at hr hs ht
  obtain ⟨z, hz⟩ : (2 : ℤ) ∣ (n.choose 2 : ℤ) * D.coeff 0 := by omega
  obtain ⟨m, hm⟩ := he
  have key : (n : ℤ) * D.coeff 0 = 4 * ((m : ℤ) * m * D.coeff 0 - z) := by
    have h := congrArg (fun a : ℤ => a * D.coeff 0) (twice_choose hn)
    rw [hm] at h hz ⊢
    push_cast at h hz ⊢
    linear_combination h - 2 * hz
  omega

/-- Every integral shear dominates the quadratic column. -/
theorem four_dominates (hn : 1 ≤ n) (b : ℤ)
    (hz : (delta n 16 ^ k) (alpha n 16 + b • beta n 16) = 0) :
    (delta n 16 ^ k) (beta n 16) = 0 := by
  by_cases hk : n ≤ k
  · exact zero_of_le (kill_beta n 16) hk
  have hkn : n = k + 1 := by
    by_contra h
    exact penultimate (n := n) (by omega) b (zero_of_le hz (by omega))
  subst n
  rcases Nat.even_or_odd (k + 1) with he | ho
  · have h₂ : 2 ≤ k + 1 := by obtain ⟨l, hl⟩ := he; omega
    exact (last_even h₂ he b hz).elim
  have ha := zero_of_le hz (show k ≤ k + 1 by omega)
  rw [map_add, map_zsmul, kill_beta, show b • (0 : Q (k + 1) 16) = 0 from smul_zero b,
    add_zero, transfer (by decide : (16 : ℤ) * 9 = 144)] at ha
  have hodd : Odd (9 * (k + 1 : ℤ)) := by
    exact (show Odd (9 : ℤ) by decide).mul (by exact_mod_cast ho)
  obtain ⟨m, hm⟩ := hodd
  rw [hm, two_mul, add_smul, add_smul, double_zero, zero_add, one_smul] at ha
  exact ha

theorem four_cost (hn : 1 ≤ n) : simplified n 16 = coupled n 16 :=
  shear_cost (fun b hz => four_dominates hn b hz)

open DyadicBlock DyadicExchange DyadicFrontier

/-- Deletion preserves every determinant threshold on the original grid. -/
theorem four {U : ℤ} (hn : 1 ≤ n) (hu : depth (U - 1) = 4) (k : ℕ) :
    Bound n (unit 9 U) k ↔ ListBound n (2 ^ 4) false k := by
  have hu' : depth (U - 1) = ((4 : ℕ) : ℕ∞) := hu
  rw [actual_threshold hn (by decide : 3 ≤ 4) hu', simplified_threshold hn (by decide : 3 ≤ 4)]
  exact iff_of_eq (congrArg (fun x => k ≤ ambientDepth n 4 + x) (four_cost hn).symm)

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
