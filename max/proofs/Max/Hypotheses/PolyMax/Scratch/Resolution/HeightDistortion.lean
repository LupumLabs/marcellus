import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLabels

/-! # Cost of separating equal normalized determinants

The separating projection uses a shared denominator and an integer
linear form. Its distortion is bounded uniformly even at remote roots.
Every extra bit of smallness of the relative determinant supplies two
bits for the projected observable after an overhead of 6n+12 bits.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightDistortion

open Height LiftCleared LiftNormalizer LiftInteger Finset

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {c : Axis n → ℕ}
  {s : Sheet.Signs n} {x : Space}

def magnitude (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (z : HeightLabels.Label n) :=
  |LiftProject.relative (sites a) (Sheet.charges (charges q) z.1) z.2|

theorem identity (a : Fin n → Fin 3 → ℤ) (s : Sheet.Signs n) (x : Space) :
    1 + ∑ j, vector x (Sheet.distance (sites a) s x) j ^ 2 =
      value (HeightRadial.radius a) x := by
  rw [Fintype.sum_sum_type, HeightRadial.radius, value_add, value_add, value_one,
    value_sum, value_sum, add_assoc]
  simp only [vector, Sum.elim_inl, Sum.elim_inr, value_pow, value_X, HeightRadial.distance]
  exact congrArg ((1 + ·) ∘ (∑ j, x j ^ 2 + ·))
    (sum_congr rfl fun i _ => LiftSigned.radial s (sites a) x i)

theorem coord (a : Fin n → Fin 3 → ℤ) (s : Sheet.Signs n) (x : Space) (j : Axis n) :
    |vector x (Sheet.distance (sites a) s x) j| ≤ value (HeightRadial.radius a) x := by
  let y := vector x (Sheet.distance (sites a) s x)
  have h : y j ^ 2 ≤ ∑ k, y k ^ 2 :=
    single_le_sum (f := fun k => y k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [← identity a s x]
  change |y j| ≤ 1 + ∑ k, y k ^ 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y j + 1)], by nlinarith [sq_nonneg (y j - 1)]⟩

theorem affine (small : ∀ j, c j ≤ 2 ^ HeightLabels.bits n)
    (a : Fin n → Fin 3 → ℤ) (s : Sheet.Signs n) (x : Space) :
    |factor c x (Sheet.distance (sites a) s x)| ≤
      (2:ℝ) ^ (HeightLabels.bits n + (n+2)) * value (HeightRadial.radius a) x := by
  let y := vector x (Sheet.distance (sites a) s x)
  let T := (2:ℝ) ^ HeightLabels.bits n * value (HeightRadial.radius a) x
  have t : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (radius_one a x)
  have term (j : Axis n) : |(c j : ℝ) * y j| ≤ T := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast small j) (coord a s x j) (abs_nonneg _) (by positivity)
  have sum := sum_le_sum (s := univ) fun j _ => term j
  rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at sum
  have cardinal : (1:ℝ) + ((3+n : ℕ) : ℝ) ≤ 2^(n+2) := by
    have le : 1 + (3+n) ≤ 2^(n+2) := by
      rw [pow_add]; have := @Nat.lt_two_pow_self n; omega
    exact_mod_cast le
  rw [factor, FloorProject.affine, pow_add, mul_right_comm]
  refine (abs_add_le ..).trans ?_
  rw [abs_one]
  have z := mul_le_mul_of_nonneg_right cardinal (zero_le_one.trans t)
  rw [add_mul, one_mul, mul_comm ((2:ℝ)^(n+2)) T] at z
  exact (add_le_add t ((abs_sum_le_sum_abs _ _).trans sum)).trans z

theorem projected_le (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ sites a i)
    (small : ∀ j, c j ≤ 2 ^ HeightLabels.bits n) (s : Sheet.Signs n) :
    |projected a q c s x| ≤ (2:ℝ) ^ (12*n+22) * magnitude a q (s,x)^2 := by
  have A := zero_lt_one.trans_le (radius_one a x)
  have nle : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have bound := (compare (active live s) off).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) nle 3) (sq_nonneg _))
  rw [projected, base, abs_mul, abs_div, abs_of_pos A]
  refine (mul_le_mul (div_le_div_of_nonneg_right bound A.le) (affine small a s x)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold magnitude
  rw [show 12*n+22 = n*3 + (HeightLabels.bits n + (n+2)) by unfold HeightLabels.bits; omega,
    pow_add _ (n*3), pow_mul _ n 3]
  field_simp

theorem tiny (live : ∃ i, q i ≠ 0) (z : HeightLabels.Label n)
    (reg : HeightLabels.Regular a q z) (small : ∀ j, c j ≤ 2 ^ HeightLabels.bits n)
    (low : (2:ℝ) ^ (k+6*n+12) * magnitude a q z ≤ 1) :
    (2:ℝ) ^ (2*k+1) * |HeightLabels.imageValue a q c z| ≤ 1 := by
  have h := projected_le (x := z.2) live reg.1.1 small z.1
  have sq := pow_le_pow_left₀ (by unfold magnitude; positivity) low 2
  rw [mul_pow, ← pow_mul, one_pow] at sq
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(2*k+1))).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (show 2*k+1+(12*n+22) ≤ (k+6*n+12)*2 by omega)) (sq_nonneg _)).trans sq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightDistortion
