import Max.Hypotheses.Electrostatics.MotzkinGram

/-! # Square positivity for inhomogeneous cubics

Multiplication by the squared radius raises the constant and linear terms
into the quadratic and cubic basis. The sphere relation justifies this on
both factors of every product in a square.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin

open TwoShell Matrix

set_option autoImplicit false
noncomputable section

private def coord (e : Exponent) (i : Index) : ℝ := if basis i = e then 1 else 0

private def raiseDegree (e : Exponent) (i : Index) : ℝ :=
  if e.1 + e.2.1 + e.2.2 ≤ 1 then
    coord (e + (2, 0, 0)) i + coord (e + (0, 2, 0)) i + coord (e + (0, 0, 2)) i
  else coord e i

private theorem coord_sum (e d : Exponent) (he : e ∈ Set.range basis) :
    ∑ i, coord e i * moment (basis i + d) = moment (e + d) := by
  obtain ⟨j, rfl⟩ := he
  simp [coord, basis_injective.eq_iff]

private theorem raiseDegree_sum (e d : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 3)
    (hd : d.1 + d.2.1 + d.2.2 ≤ 3) :
    ∑ i, raiseDegree e i * moment (basis i + d) = moment (e + d) := by
  by_cases h : e.1 + e.2.1 + e.2.2 ≤ 1
  · have mem (a : Exponent) (ha : a.1 + a.2.1 + a.2.2 = 2) : e + a ∈ Set.range basis := by
      rw [mem_range_basis]
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    simp only [raiseDegree, if_pos h, add_mul, Finset.sum_add_distrib]
    rw [coord_sum _ _ (mem (2, 0, 0) rfl), coord_sum _ _ (mem (0, 2, 0) rfl),
      coord_sum _ _ (mem (0, 0, 2) rfl), add_right_comm e _ d, add_right_comm e _ d,
      add_right_comm e _ d]
    apply moment_radius
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · simp only [raiseDegree, if_neg h]
    exact coord_sum _ _ ((mem_range_basis e).mpr (by omega))

/-- The moment matrix on any finite list of monomials of degree at most three. -/
theorem moment_posSemidef {ι : Type*} [Fintype ι] (e : ι → Exponent)
    (he : ∀ i, (e i).1 + (e i).2.1 + (e i).2.2 ≤ 3) :
    (of fun i j => moment (e i + e j)).PosSemidef := by
  let A : Matrix ι Index ℝ := of fun i => raiseDegree (e i)
  have hA (i : ι) (k : Index) : (A * gram) i k = moment (e i + basis k) := by
    rw [mul_apply]
    apply raiseDegree_sum _ _ (he i)
    have hk := (mem_range_basis _).mp ⟨k, rfl⟩
    omega
  have h : (of fun i j => moment (e i + e j)) = A * gram * Aᴴ := by
    ext i j
    rw [of_apply, mul_apply, conjTranspose_eq_transpose_of_trivial, add_comm]
    apply Eq.trans (raiseDegree_sum _ _ (he j) (he i)).symm
    apply Finset.sum_congr rfl
    intro k _
    rw [hA, transpose_apply, mul_comm, add_comm (basis k)]
    rfl
  rw [h]
  exact gram_posSemidef.mul_mul_conjTranspose_same A

/-- The moment functional is nonnegative on every square through degree six. -/
theorem polynomial_square_nonneg (f : Poly) (hf : DegreeLE f 3) :
    0 ≤ ∑ e ∈ f.support, ∑ d ∈ f.support, f e * (moment (e + d) * f d) := by
  have h := moment_posSemidef (fun e : f.support => e.val) (fun e => hf _ e.property)
  simpa only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum,
    ← Finset.sum_coe_sort f.support]
    using h.dotProduct_mulVec_nonneg (fun e => f e.val)

end
end Max.Hypotheses.Electrostatics.Motzkin
