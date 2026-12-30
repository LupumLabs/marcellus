import Max.Hypotheses.Electrostatics.PolarResidual

/-! # Localizing a signed density using positive completion -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset JetControl
open scoped RealInnerProductSpace

variable {D : ℕ} {s r b : ℝ} {A L : ℝ[X]}

/-- The only outer tests charged to the moment budget are L and A*L.
The density itself need not be positive. -/
theorem localized_energy {μ : ℝ[X] →ₗ[ℝ] ℝ}
    (budget : A.natDegree + L.natDegree ≤ D) (cap : μ (A*L) ≤ s * μ L) :
    mean (A^2) ≤ s^2 + mean ((A - L * density μ D)^2) := by
  have exactL (g : ℝ[X]) (dg : g.natDegree ≤ D) : μ g = mean (g * density μ D) := by
    rw [mean_apply, density_exact μ D g dg]
  rw [exactL _ (natDegree_mul_le.trans budget), exactL L (by omega)] at cap
  have bound : mean (A^2 - (A - L * density μ D)^2) ≤
      mean (C (s^2) + (2:ℝ) • (A*L*density μ D) - (2*s) • (L*density μ D)) := by
    apply mean_mono
    intro x _
    simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_smul, smul_eq_mul]
    linarith only [sq_nonneg (L.eval x * (density μ D).eval x - s)]
  have const : mean (C (s^2)) = s^2 := by simp [mean_apply]; ring
  rw [map_sub, map_sub, map_add, const, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at bound
  linarith

/-- The inner moments determine the signed density required on the outer shell.
The constant mode subtracts the actual inner mass. -/
def complement (ν : ℝ[X] →ₗ[ℝ] ℝ) (r : ℝ) (D : ℕ) : ℝ[X] :=
  1 - ∑ d ∈ range (D+1), r^d • mode ν d

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient} {w : κ → ℝ} {v : ι → ℝ}

theorem density_eq_complement (mom : TwoRadius x y w v r D) (a : UnitNode Ambient) :
    density (projection a x w) D = complement (projection a y v) r D := by
  rw [complement, eq_sub_iff_add_eq, density, ← sum_add_distrib,
    sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos D))]
  · have first : basis 0 = 1 := by
      rw [eq_C_of_natDegree_eq_zero (basis_spec 0).1]
      have lead := (basis_spec 0).2.1.coeff_natDegree
      rw [(basis_spec 0).1] at lead
      rw [lead, map_one]
    have unit : pair 1 1 = 1 := by norm_num [pair_apply]
    simp only [mode, first, unit, div_one, pow_zero, one_smul, projection_apply, eval_one,
      mul_one, ← add_smul, mom.mass]
  · rintro (_ | j) hj ne
    · contradiction
    have eq : projection a x w (basis (j+1)) =
        -(r^(j+1) * projection a y v (basis (j+1))) :=
      eq_neg_of_add_eq_zero_left (mom.balance j (by simp at hj; omega) _
        (layer_of_eigen a (basis_spec _).2.2.1))
    rw [mode, mode, eq, smul_smul, ← add_smul, neg_div, mul_div_assoc, neg_add_cancel, zero_smul]

/-- An outer support bound forces a lower bound on the error of any
polynomial A approximating the localized inner complement. -/
theorem completion_energy (mom : TwoRadius x y w v r D) (a : UnitNode Ambient)
    (outer : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (budget : A.natDegree + L.natDegree ≤ D)
    (pos : ∀ t ∈ Set.Icc (-1:ℝ) b, 0 ≤ L.eval t)
    (small : ∀ t ∈ Set.Icc (-1:ℝ) b, A.eval t ≤ s) :
    mean (A^2) ≤ s^2 + mean ((A - L * complement (projection a y v) r D)^2) := by
  rw [← density_eq_complement mom a]
  apply localized_energy budget
  rw [projection_apply, projection_apply, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (mom.outer i).eq_or_lt with zero | hi
  · simp [← zero]
  have ht : ⟪a.val,(x i).val⟫ ∈ Set.Icc (-1:ℝ) b :=
    ⟨(abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (by rw [a.property, (x i).property, one_mul]))).1, outer i hi⟩
  rw [eval_mul, mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small _ ht) (pos _ ht)) hi.le

/-- A localized approximation with enough energy forces the two tests
past the available degree. Only the approximation error is global. -/
theorem completion_degree (mom : TwoRadius x y w v r D) (a : UnitNode Ambient)
    (outer : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (pos : ∀ t ∈ Set.Icc (-1:ℝ) b, 0 ≤ L.eval t)
    (small : ∀ t ∈ Set.Icc (-1:ℝ) b, A.eval t ≤ s)
    (error : ∀ t ∈ Set.Icc (-1:ℝ) 1,
      |(A - L * complement (projection a y v) r D).eval t| ≤ s)
    (energy : 2*s^2 < mean (A^2)) :
    D < A.natDegree + L.natDegree := by
  by_contra! budget
  have bound := completion_energy mom a outer budget pos small
  have err : mean ((A - L * complement (projection a y v) r D)^2) ≤ mean (C (s^2)) := by
    apply mean_mono
    intro t ht
    rw [eval_pow, eval_C, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (error t ht) 2
  have const : mean (C (s^2)) = s^2 := by simp [mean_apply]; ring
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
