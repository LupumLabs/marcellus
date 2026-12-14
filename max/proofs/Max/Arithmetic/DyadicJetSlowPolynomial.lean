import Max.Arithmetic.DyadicJetIntegral

/-! §4. A common polynomial perturbation of monomials preserves
the Vandermonde determinant up to a dyadic unit, even at repeated nodes. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix Polynomial Finset DyadicJetIntegral

set_option autoImplicit false

noncomputable section

variable {r : ℕ}

private lemma det_unit (M : Matrix (Fin r) (Fin r) R) :
    IsUnit (1 + (2 : R) • M).det := by
  let π := Ideal.Quotient.mk (Ideal.span ({2} : Set R))
  have h : π 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have e : π (1 + (2 : R) • M).det = π 1 := by
    rw [RingHom.map_det, map_add, map_one, map_one]
    have z : π.mapMatrix ((2 : R) • M) = 0 := by
      ext i j
      change π (2 * M i j) = 0
      rw [map_mul, h, zero_mul]
    rw [z, add_zero, det_one]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  rw [sub_eq_iff_eq_add.mp hx, add_comm]
  exact units x

/-- Reduce each polynomial modulo the monic node polynomial.
No denominator from interpolation enters the change of basis. -/
private lemma reduce (y : Fin r → R) (p : R[X]) :
    ∃ v : Fin r → R, ∀ i, p.eval (y i) = ∑ j : Fin r, y i ^ j.val * v j := by
  let q := ∏ i, (X - C (y i))
  have hq : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have d : q.natDegree = r := by simp [q, natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨fun j => (p %ₘ q).coeff j.val, fun i => ?_⟩
  have z : q.eval (y i) = 0 := by
    unfold q
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have eq : (p %ₘ q).eval (y i) = p.eval (y i) := by
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, z, zero_mul, sub_zero]
  have lt : (p %ₘ q).natDegree < r := by
    by_cases h : p %ₘ q = 0
    · rw [h, natDegree_zero]
      exact i.pos
    rw [natDegree_lt_iff_degree_lt h, ← d, ← degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt _ hq
  rw [← eq, eval_eq_sum_range' lt, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Evaluation at any integral nodes of a polynomial family congruent to
the monomials has exactly the same determinant divisor as the powers. -/
theorem eval_unit (y : Fin r → R) (p : Fin r → R[X])
    (hp : ∀ j, 2 ∣ p j - X ^ j.val) :
    ∃ u : R, IsUnit u ∧
      (Matrix.of fun i j => (p j).eval (y i)).det = (vandermonde y).det * u := by
  choose e he using hp
  choose v hv using fun j => reduce y (e j)
  let M := Matrix.of fun i j => v j i
  refine ⟨_, det_unit M, ?_⟩
  rw [← det_mul]
  congr 1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  ext i j
  rw [of_apply, sub_eq_iff_eq_add.mp (he j), eval_add, eval_mul, eval_ofNat,
    eval_pow, eval_X, add_comm, hv, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  rfl

end
end Max.Arithmetic.DyadicJetSlow
