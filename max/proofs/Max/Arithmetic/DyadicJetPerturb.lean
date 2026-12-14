import Max.Arithmetic.DyadicJetWeighted

/-!. Carry a symmetric factorization through a weighted perturbation.
Write W for the geometric weights. The original lower factor L satisfies
L W = W U. Conjugating I + 2A by U preserves its reduction modulo two. -/

namespace Max.Arithmetic.DyadicJetWeighted

open Matrix

set_option autoImplicit false

variable {R : Type*} [CommRing R] {n : ℕ} {w : R} {L U : Matrix (Fin n) (Fin n) R}

def weights (w : R) : Matrix (Fin n) (Fin n) R := diagonal fun i => w^i.val

theorem Lower.det_unit (low : Lower w L) : IsUnit L.det := by
  rw [det_of_lowerTriangular L (fun i j lt => low.above i j lt)]
  simp [low.diag]

private theorem unitriangular_mul {M : Matrix (Fin n) (Fin n) R}
    (l : Lower w L) (m : Lower w M) :
    (L*M).BlockTriangular OrderDual.toDual ∧ ∀ i, (L*M) i i = 1 := by
  have hl : L.BlockTriangular OrderDual.toDual := fun i j h => l.above i j h
  have hm : M.BlockTriangular OrderDual.toDual := fun i j h => m.above i j h
  refine ⟨hl.mul hm, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i, l.diag, m.diag, one_mul]
  · intro j _ ne
    rcases ne.lt_or_gt with h | h
    · rw [m.above j i h, mul_zero]
    rw [l.above i j h, zero_mul]
  simp

theorem Lower.mul {M : Matrix (Fin n) (Fin n) R} (l : Lower w L) (m : Lower w M) :
    Lower w (L * M) := by
  obtain ⟨above, diag⟩ := unitriangular_mul l m
  refine ⟨fun i j h => @above i j h, diag, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  apply Dvd.dvd.trans _ (mul_dvd_mul (l.weight i k) (m.weight k j))
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

/-- Conjugating the lower factor by W cancels its prescribed powers. -/
theorem Lower.change (low : Lower w L) :
    ∃ U : Matrix (Fin n) (Fin n) R, IsUnit U.det ∧ L * weights w = weights w * U := by
  choose u hu using low.weight
  let U := Matrix.of u
  have above (i j : Fin n) (lt : i < j) : U i j = 0 := by
    simpa [low.above i j lt, Nat.sub_eq_zero_of_le (Fin.le_def.mp lt.le), eq_comm, U]
      using hu i j
  have diag (i : Fin n) : U i i = 1 := by
    simpa [low.diag, eq_comm, U] using hu i i
  refine ⟨U, ?_, ?_⟩
  · rw [det_of_lowerTriangular U (fun i j lt => above i j lt)]
    simp [diag]
  ext i j
  rw [weights, mul_diagonal, diagonal_mul]
  rcases lt_or_ge i j with h | h
  · rw [low.above i j h, above i j h, zero_mul, mul_zero]
  rw [hu i j, mul_right_comm, ← pow_add, Nat.sub_add_cancel h]
  rfl

/-- The perturbation need only be integral in the weighted basis.
The displayed relation avoids dividing in the coefficient ring. -/
theorem perturb [IsDomain R] (units : ∀ x : R, IsUnit (1 + 2*x)) (hw : w ≠ 0)
    (low : Lower w L) (unit : IsUnit U.det) (change : L * weights w = weights w * U)
    (H A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (sym : H.IsSymm)
    (eq : H * L⁻¹ᵀ * weights w = weights w * (1 + 2 • A) * U * diagonal d) :
    ∃ (P : Matrix (Fin n) (Fin n) R) (u : Fin n → Rˣ),
      Lower w P ∧ H = P * diagonal (fun i => (u i).val * d i) * Pᵀ := by
  let M := L⁻¹ * H * L⁻¹ᵀ
  have hs : M.IsSymm := by
    unfold M Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, sym, Matrix.mul_assoc]
  have swap : L⁻¹ * weights w = weights w * U⁻¹ := by
    calc
      _ = L⁻¹ * (weights w * U * U⁻¹) := by rw [Matrix.mul_assoc, mul_nonsing_inv _ unit, mul_one]
      _ = _ := by rw [← change, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul _ low.det_unit, one_mul]
  let B := U⁻¹ * A * U
  have he : M * weights w = weights w * (1 + 2 • B) * diagonal d := by
    have conj : U⁻¹ * (1 + 2 • A) * U = 1 + 2 • B := by
      rw [mul_add, mul_one, add_mul, nonsing_inv_mul _ unit, Matrix.mul_smul, Matrix.smul_mul]
    unfold M
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc H, eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap, ← conj]
    simp only [Matrix.mul_assoc]
  obtain ⟨P, u, hp, hm⟩ := factor units hw M B d hs (by
    intro i j
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) he
    simp only [weights, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.one_apply,
      two_smul] at h
    rw [two_mul]
    rwa [mul_comm])
  refine ⟨L * P, u, low.mul hp, ?_⟩
  calc
    H = L * M * Lᵀ := by
      unfold M
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ low.det_unit, one_mul,
        Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ low.det_unit, transpose_one, mul_one]
    _ = _ := by rw [hm, transpose_mul]; simp only [Matrix.mul_assoc]

end Max.Arithmetic.DyadicJetWeighted
