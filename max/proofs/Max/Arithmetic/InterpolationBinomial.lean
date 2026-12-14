import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Log

/-! Integral binomial deformation and its characteristic-zero presentation. -/

namespace Max.Arithmetic.InterpolationBinomial

open PowerSeries
open scoped PowerSeries

set_option autoImplicit false

/-- The integral expansion of a principal unit to a binomial-ring exponent. -/
noncomputable def deformation {R : Type*} [CommRing R] [BinomialRing R]
    (b z : R) : R⟦X⟧ :=
  rescale b (binomialSeries R z)

theorem coeff_deformation {R : Type*} [CommRing R] [BinomialRing R]
    (b z : R) (n : ℕ) : coeff n (deformation b z) = b ^ n * Ring.choose z n := by
  simp [deformation, coeff_rescale, mul_comm]

theorem deformation_natCast {R : Type*} [CommRing R] [BinomialRing R]
    (b : R) (n : ℕ) : deformation b (n : R) = (1 + C b * X) ^ n := by
  simp [deformation, rescale_X]

theorem map_deformation {R F : Type*} [CommRing R] [BinomialRing R]
    [Field F] [CharZero F] (f : R →+* F) (b z : R) :
    map f (deformation b z) = deformation (f b) (f z) := by
  ext n
  simp [coeff_deformation, Ring.map_choose]

/-- Truncating the integral binomial series leaves a tail divisible by the same power
of the deformation variable. -/
theorem dvd_sub_binomial_sum {R : Type*} [CommRing R] [BinomialRing R]
    (b z : R) (N : ℕ) :
    (X : R⟦X⟧) ^ N ∣ deformation b z -
      ∑ n ∈ Finset.range N, C (b ^ n * Ring.choose z n) * X ^ n := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_deformation, map_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [coeff_C_mul_X_pow, if_pos rfl, sub_self]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, if_neg hi.symm]

section Field

variable {F : Type*} [Field F] [CharZero F]

private theorem choose_succ_mul (z : F) (n : ℕ) :
    Ring.choose z (n + 1) * (n + 1 : F) = Ring.choose z n * (z - n) := by
  rw [Ring.choose_eq_smul (n := n + 1), Ring.choose_eq_smul (n := n)]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast]
  have h : (n.factorial : F) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h' : (n : F) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp
  simp [nsmul_eq_mul]

private theorem binomial_derivative (z : F) :
    (1 + X) * (d⁄dX F (binomialSeries F z)) = C z * binomialSeries F z := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, ← pow_one (X : F⟦X⟧), coeff_X_pow_mul',
      if_neg (by decide : ¬1 ≤ 0)]
    simp [coeff_derivative]
  | succ n =>
    rw [add_mul, one_mul, map_add, ← pow_one (X : F⟦X⟧),
      coeff_X_pow_mul]
    simp only [coeff_derivative, coeff_C_mul, binomialSeries_coeff, smul_eq_mul, mul_one,
      Nat.cast_succ]
    have h := choose_succ_mul z (n + 1)
    push_cast at h
    rw [h]
    ring

private theorem derivative_solution_unique (A f g : F⟦X⟧)
    (hf : d⁄dX F f = A * f) (hg : d⁄dX F g = A * g)
    (h0 : f.constantCoeff = g.constantCoeff) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hr : coeff n (A * f) = coeff n (A * g) := by
        simp only [coeff_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih _ (by have := Finset.mem_antidiagonal.mp hk; omega)]
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative] at h₁ h₂
      have hn : ((n + 1 : ℕ) : F) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      exact mul_right_cancel₀ hn (by simpa only [Nat.cast_succ] using h₁.trans (hr.trans h₂.symm))

omit [CharZero F] in
private theorem constantCoeff_subst_of_zero {D : F⟦X⟧} (hD : D.constantCoeff = 0) (f : F⟦X⟧) :
    constantCoeff (f.subst D : F⟦X⟧) = f.constantCoeff := by
  let hsub := HasSubst.of_constantCoeff_zero' hD
  have h := constantCoeff_subst_eq_zero (a := D) hD
    (f - C f.constantCoeff) (by simp)
  change (subst D (f - C f.constantCoeff)).constantCoeff = 0 at h
  rw [subst_sub hsub, subst_C, map_sub, sub_eq_zero] at h
  exact h

private theorem binomial_at_exp_sub_one (z : F) :
    (binomialSeries F z).subst (exp F - 1) = rescale z (exp F) := by
  let D : F⟦X⟧ := exp F - 1
  have hD : HasSubst D := HasSubst.exp_sub_one
  have hderiv :
      d⁄dX F ((binomialSeries F z).subst D) = C z * (binomialSeries F z).subst D := by
    rw [derivative_subst F hD]
    have h := congrArg (fun f : F⟦X⟧ => (substAlgHom hD) f) (binomial_derivative z)
    rw [map_mul, map_mul, map_add, map_one, coe_substAlgHom, subst_X hD, subst_C] at h
    simpa [D, C, add_comm, mul_comm, derivative_exp] using h
  apply derivative_solution_unique (C z) _ _ hderiv
  · rw [rescale_eq_subst, derivative_subst F (HasSubst.smul_X' z), derivative_exp]
    simp [smul_eq_C_mul, Derivation.leibniz, mul_comm]
  · rw [constantCoeff_subst_of_zero (by simp [D]), binomialSeries_constantCoeff,
      ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_exp]

/-- Formal logarithm rescaled at `bX`, obtained as the compositional inverse of
the formal exponential minus one. -/
noncomputable def expArgument (b : F) : F⟦X⟧ :=
  rescale b ((exp F - 1).substInvOfIsUnit (by
    simp [coeff_exp, coeff_one]))

@[simp]
theorem constantCoeff_expArgument (b : F) : (expArgument b).constantCoeff = 0 := by
  rw [expArgument, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_substInvOfIsUnit]

@[simp]
theorem coeff_one_expArgument (b : F) : coeff 1 (expArgument b) = b := by
  rw [expArgument, coeff_rescale, coeff_one_substInvOfIsUnit, pow_one]
  simp [coeff_exp, coeff_one]

theorem deformation_eq_exp_subst (b z : F) :
    deformation b z = (rescale z (exp F)).subst (expArgument b) := by
  let D : F⟦X⟧ := exp F - 1
  have hD : HasSubst D := HasSubst.exp_sub_one
  let hD₁ : IsUnit (coeff 1 D) := by
    simp [D, coeff_exp, coeff_one]
  let I := D.substInvOfIsUnit hD₁
  have hI : HasSubst I := HasSubst.substInvOfIsUnit _ _
  have h := congrArg (PowerSeries.subst I) (binomial_at_exp_sub_one (F := F) z)
  rw [subst_comp_subst_apply hD hI, subst_substInvOfIsUnit_right D (by simp [D]) hD₁,
    X_subst] at h
  change rescale b (binomialSeries F z) = (rescale z (exp F)).subst (rescale b I)
  rw [h, rescale_eq_subst, subst_comp_subst_apply hI (HasSubst.smul_X' b), ← rescale_eq_subst]

/-- Addition of formal exponential arguments. Both substitutions have zero constant term. -/
theorem exp_subst_add (P Q : F⟦X⟧)
    (hP : P.constantCoeff = 0) (hQ : Q.constantCoeff = 0) :
    (exp F).subst P * (exp F).subst Q = (exp F).subst (P + Q) := by
  have deriv (A : F⟦X⟧) (hA : A.constantCoeff = 0) :
      d⁄dX F ((exp F).subst A) = (exp F).subst A * (d⁄dX F A) := by
    rw [derivative_subst F (HasSubst.of_constantCoeff_zero' hA), derivative_exp]
  apply derivative_solution_unique (d⁄dX F (P + Q))
  · rw [Derivation.leibniz, deriv P hP, deriv Q hQ, map_add]
    simp only [smul_eq_mul]
    ring
  · rw [deriv _ (by simp [hP, hQ]), mul_comm]
  · simp [constantCoeff_subst_of_zero, hP, hQ]

theorem rescale_exp_subst (z : F) (P : F⟦X⟧) (hP : P.constantCoeff = 0) :
    (rescale z (exp F)).subst P = (exp F).subst (C z * P) := by
  let hsub := HasSubst.of_constantCoeff_zero' hP
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' z) hsub,
    subst_smul hsub, subst_X hsub, smul_eq_C_mul]

end Field

end Max.Arithmetic.InterpolationBinomial
