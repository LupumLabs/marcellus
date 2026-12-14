import Max.BackwardEuler.BathCovarianceReadout
import Mathlib.Algebra.MvPolynomial.Funext

/-! # A single variance for a fixed family of covariances

For finitely many symmetric rational matrices, one row with positive integer coefficients
separates every distinct matrix by its measured variance. In particular, a row chosen for a
registered bath feed distinguishes every distinct sign-conjugate covariance. In three modes,
every fixed rational row has a positive definite feed on which it misses a change.
-/

namespace Max.BathCovarianceReadout

open Matrix BathReturnCalibration BathCovarianceComposition
open scoped BigOperators

set_option autoImplicit false

variable {B I : Type*}

/-- The variance of one linear combination of the named bath modes. -/
def variance [Fintype B] (r : B → ℚ) (A : Matrix B B ℚ) : ℚ :=
  transportCov (fun (_ : Fin 1) i => r i) A 0 0

private theorem variance_dot [Fintype B] (r : B → ℚ) (A : Matrix B B ℚ) :
    variance r A = r ⬝ᵥ (A *ᵥ r) := by
  simp only [variance, transportCov_apply, dotProduct, mulVec, Finset.mul_sum]

private noncomputable def variancePolynomial [Fintype B] (A : Matrix B B ℚ) :
    MvPolynomial B ℚ :=
  ∑ i, ∑ j, MvPolynomial.X i * (MvPolynomial.C (A i j) * MvPolynomial.X j)

private theorem eval_variancePolynomial [Fintype B] (r : B → ℚ) (A : Matrix B B ℚ) :
    MvPolynomial.eval r (variancePolynomial A) = variance r A := by
  simp [variancePolynomial, variance, transportCov_apply]

private theorem covariance_of_polynomial_eq [Fintype B] {A D : Matrix B B ℚ}
    (sa : A.IsSymm) (sd : D.IsSymm) (h : variancePolynomial A = variancePolynomial D) :
    A = D := by
  classical
  have eqv (r : B → ℚ) : r ⬝ᵥ (A *ᵥ r) = r ⬝ᵥ (D *ᵥ r) := by
    simpa only [eval_variancePolynomial, variance_dot] using congrArg (MvPolynomial.eval r) h
  have diag (i : B) : A i i = D i i := by
    simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using
      eqv (Pi.single i 1)
  ext i j
  have both := eqv (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one, single_dotProduct,
    one_mul, col_apply, sa.apply i j, sd.apply i j] at both
  linarith [diag i, diag j]

/-- One row of positive integer weights distinguishes every distinct member of a fixed
finite family of symmetric rational matrices. Repeated members are allowed. -/
theorem exists_variance_separating_family [Fintype B] [Fintype I] (A : I → Matrix B B ℚ)
    (symm : ∀ i, (A i).IsSymm) :
    ∃ w : B → ℕ, (∀ b, 0 < w b) ∧ ∀ i j,
      variance (fun b => (w b : ℚ)) (A i) = variance (fun b => (w b : ℚ)) (A j) ↔
        A i = A j := by
  classical
  let pairs := (Finset.univ : Finset (I × I)).filter (fun p => A p.1 ≠ A p.2)
  let factor (p : I × I) := variancePolynomial (A p.1) - variancePolynomial (A p.2)
  let product := ∏ p ∈ pairs, factor p
  have nz : product ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hp).2
      (covariance_of_polynomial_eq (symm _) (symm _) h))
  let positiveInts := Set.range (fun n : ℕ => (n : ℚ) + 1)
  have infiniteInts : positiveInts.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m h
    exact_mod_cast add_right_cancel h
  have point : ∃ r ∈ Set.pi Set.univ (fun _ : B => positiveInts),
      MvPolynomial.eval r product ≠ 0 := by
    by_contra! all
    apply nz
    apply MvPolynomial.funext_set _ (fun _ => infiniteInts)
    intro r hr
    simpa only [map_zero] using all r hr
  obtain ⟨r, hr, hn⟩ := point
  choose n hn' using fun b => hr b (Set.mem_univ b)
  have coeff : (fun b => ((n b + 1 : ℕ) : ℚ)) = r := by
    funext b
    simpa only [Nat.cast_add, Nat.cast_one] using hn' b
  have factors : ∀ p ∈ pairs, MvPolynomial.eval r (factor p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    simpa only [product, map_prod] using hn
  refine ⟨fun b => n b + 1, fun _ => Nat.succ_pos _, ?_⟩
  intro i j
  rw [coeff]
  constructor
  · intro equal
    by_contra distinct
    have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, distinct⟩
    apply factors (i, j) hp
    simp only [factor, map_sub, eval_variancePolynomial, equal, sub_self]
  · exact congrArg (variance r)

/-- For each fixed symmetric feed a single variance recovers all relative signs
that change its covariance. The row can have strictly positive integer weights. -/
theorem exists_variance_separating_signs [Fintype B] (C : Matrix B B ℚ) (symm : C.IsSymm) :
    ∃ w : B → ℕ, (∀ b, 0 < w b) ∧ ∀ s t : B → Bool,
      variance (fun b => (w b : ℚ)) (signedCov s C) =
        variance (fun b => (w b : ℚ)) (signedCov t C) ↔
      PairAgreement (fun i j => C i j ≠ 0) s t := by
  classical
  obtain ⟨w, pos, sep⟩ := exists_variance_separating_family (fun s => signedCov s C)
    (signedCov_isSymm symm)
  exact ⟨w, pos, fun s t => (sep s t).trans (signedCov_eq_iff C s t)⟩

namespace Control

private theorem perpendicular (a b : ℚ) :
    ∃ p q : ℚ, (p ≠ 0 ∨ q ≠ 0) ∧ a * p + b * q = 0 := by
  by_cases zero : a = 0 ∧ b = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [zero.1]⟩
  · refine ⟨b, -a, ?_, by ring⟩
    by_contra! both
    exact zero ⟨neg_eq_zero.mp both.2, both.1⟩

/-- Every rational scalar row in three modes misses a sign change for some positive
definite rational feed, even when the flipped mode is fixed in advance. -/
theorem exists_posDef_hidden_from_row (r : Fin 3 → ℚ) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℚ, C.PosDef ∧ signedCov flip C ≠ C ∧
      variance r (signedCov flip C) = variance r C := by
  obtain ⟨p, q, nonzero, cancel⟩ := perpendicular (r 1) (r 2)
  let v : Fin 3 → ℚ := ![1, p, q]
  let C := (1 : Matrix (Fin 3) (Fin 3) ℚ) + vecMulVec v (star v)
  refine ⟨C, PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v), ?_, ?_⟩
  · intro eq
    rcases nonzero with hp | hq
    · have h := congrFun (congrFun eq 0) 1
      simp [C, v, flip, signedCov, polarity, one_apply, vecMulVec] at h
      exact hp (by linarith)
    · have h := congrFun (congrFun eq 0) 2
      simp [C, v, flip, signedCov, polarity, one_apply, vecMulVec] at h
      exact hq (by linarith)
  · simp [variance, transportCov_apply, Fin.sum_univ_three, C, v, flip, signedCov, polarity,
      one_apply, vecMulVec]
    linear_combination -4 * r 0 * cancel

end Control

end Max.BathCovarianceReadout
