import Max.Arithmetic.DyadicDeletionJets

/-!. Two tests on iterated columns. Compare coefficients of a putative
relation, or transfer the last linear iterate to the quadratic column. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Finset

set_option autoImplicit false

noncomputable section

variable {n k : ℕ}

theorem near_top (a : ℤ) (D : ℤ[X]) (hk : k ≤ n) :
    ∃ r : ℤ, ((X - C a) ^ n * D).coeff k =
      (-a) ^ (n - k) * (n.choose k : ℤ) * D.coeff 0 + (-a) ^ (n - k + 1) * r := by
  rw [sub_eq_add_neg, ← map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((X : ℤ[X]) + C (-a)) ^ n).coeff i * D.coeff j),
    sum_range_succ, Nat.sub_self, coeff_X_add_C_pow, add_comm]
  suffices (-a) ^ (n - k + 1) ∣
      ∑ i ∈ range k, (((X : ℤ[X]) + C (-a)) ^ n).coeff i * D.coeff (k - i) by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, by rw [hr]⟩
  apply Finset.dvd_sum
  intro i hi
  rw [coeff_X_add_C_pow]
  have := mem_range.mp hi
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

/-- A binary relation yields three integral divisibilities with a common value polynomial. -/
theorem equations {h : ℤ} (a b : ℤ)
    (hz : (delta n h ^ k) (a • alpha n h + b • beta n h) = 0) :
    ∃ A B P D E : ℤ[X], X ^ n ∣ P ∧
      C h * (C a * X ^ k - C 2 * A) - P = (X - C 8) ^ n * D ∧
      C (2 * h) * (C a * X ^ k - C 2 * A) + C (h ^ 2) * (C b * X ^ k - C 2 * B) - P =
        (X - C 80) ^ n * E := by
  let v := a • generator n h 1 0 + b • generator n h 2 0
  have hv : reduce n h (act n h (X ^ k) v) = 0 := by
    rw [act_pow, step_pow_reduce]
    unfold v
    rw [map_add, map_smul, map_smul]
    exact hz
  obtain ⟨P, A, B, hr⟩ := relation_rep n h _ hv
  have hs := act_rep n h (v := v)
    (((represents_column n h 1 0).scale a).add ((represents_column n h 2 0).scale b)) (X ^ k)
  have he := (hs.eq_iff hr).mp rfl
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  simp (config := { decide := true }) [node, marked, weight] at h₀ h₁ h₂
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨E, hE⟩ := h₂
  refine ⟨A, B, P, D, E, ?_, ?_, ?_⟩
  · simpa using h₀
  · simp
    rw [← hD]
    ring
  · simp
    rw [← hE]
    ring

private theorem translate_power (k : ℕ) :
    ∃ R : ℤ[X], (X - 8) ^ (k + 1) = (X - 80) ^ (k + 1) +
      72 * (k + 1 : ℤ[X]) * (X - 80) ^ k + 5184 * R := by
  induction k with
  | zero => exact ⟨0, by simp; ring⟩
  | succ k ih =>
    obtain ⟨R, hr⟩ := ih
    refine ⟨(X - 8) * R + (k + 1 : ℤ[X]) * (X - 80) ^ k, ?_⟩
    rw [pow_succ _ (k + 1), hr, pow_succ _ (k + 1), pow_succ _ k, Nat.cast_succ]
    ring

private theorem act_step {z : ℤ} (j : Fin 3) (k : ℕ) (v : lattice n z) :
    act n z ((X - C (node j)) ^ k) v = (step n z j ^ k) v := by
  have h : aeval (step n z 0) (X - C (node j)) = step n z j := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, node, sub_smul]
    simp [step]
  rw [act, map_pow, h]

/-- The linear column shifted through the middle branch leaves only the
first Taylor term of the quadratic column in the binary quotient. -/
theorem transfer {z t : ℤ} (hz : z * t = 144) (k : ℕ) :
    (delta (k + 1) z ^ (k + 1)) (alpha (k + 1) z) =
      (t * (k + 1 : ℤ)) • (delta (k + 1) z ^ k) (beta (k + 1) z) := by
  obtain ⟨R, hr⟩ := translate_power k
  let A := generator (k + 1) z 1 0
  let B := generator (k + 1) z 2 0
  let P : ℤ[X] := C (t * (k + 1 : ℤ)) * (X - C (node 2)) ^ k + C (72 * t) * R
  have he : act (k + 1) z ((X - C (node 1)) ^ (k + 1)) A = act (k + 1) z P B := by
    apply Subtype.ext
    apply ((act_generator _ _ 1 _).eq_iff (act_generator _ _ 2 _)).mpr
    intro j
    fin_cases j <;> simp (config := { decide := true }) [node, weight, P]
    · refine ⟨C (2 * z), ?_⟩
      rw [hr]
      simp
      have h := congrArg (fun d : ℤ => (d : ℤ[X])) hz
      push_cast at h
      linear_combination -(z : ℤ[X]) * ((k + 1 : ℤ[X]) * (X - 80) ^ k + 72 * R) * h
  have hv := congrArg (reduce (k + 1) z) he
  unfold P at hv
  rw [act_step, step_pow_reduce, act_add, act_scale, act_step, act_scale, map_add,
    map_smul, step_pow_reduce, map_smul, show 72 * t = 36 * t + 36 * t by ring, add_smul,
    double_zero, add_zero] at hv
  exact hv

theorem zero_of_le {z : ℤ} {s : End Binary (Q n z)} {v : Q n z}
    {i j : ℕ} (h : (s ^ i) v = 0) (hij : i ≤ j) : (s ^ j) v = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, End.mul_apply, h, map_zero]

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
