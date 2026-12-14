import Max.Frontiers.ApolarMinorCertificate
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-! An assembled, exact signed minor on a three-variable polynomial fixture. -/

namespace Max.ApolarMinorCertificateRegressions

open MvPolynomial Matrix Module Max.ApolarDivisibility Max.ApolarMinorCertificate
open scoped Matrix

set_option autoImplicit false

noncomputable section

abbrev Exponent := Fin 3 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Quadratic := {m : Exponent // m.degree = 2}

private def pairs : Fin 6 → Sym2 (Fin 3) :=
  ![Sym2.mk 0 0, Sym2.mk 1 1, Sym2.mk 2 2, Sym2.mk 0 1, Sym2.mk 0 2, Sym2.mk 1 2]

private def pairOrder : Fin 6 ≃ Sym2 (Fin 3) :=
  Equiv.ofBijective pairs (by
    rw [Fintype.bijective_iff_injective_and_card, Sym2.card]
    exact ⟨by decide, by decide⟩)

private def symmetricBase : Basis (Sym2 (Fin 3)) ℝ (symmetricMatrices (Fin 3) ℝ) :=
  (Pi.basisFun ℝ (Sym2 (Fin 3))).map (symmetricEntries (Fin 3) ℝ).symm

private def operatorBasis : Basis (Fin 6) ℝ (symmetricMatrices (Fin 3) ℝ) :=
  symmetricBase.reindex pairOrder.symm

private def monomialBase : Basis Quadratic ℝ (homogeneousSubmodule (Fin 3) ℝ 2) :=
  Finsupp.basisSingleOne.map ((Finsupp.supportedEquivFinsupp _).symm.trans
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin 3) ℝ 2).symm))

private theorem monomialBase_val (m : Quadratic) : (monomialBase m).val = monomial m.val 1 := by
  simp only [monomialBase, Basis.map_apply, Finsupp.coe_basisSingleOne]
  change ((Finsupp.supportedEquivFinsupp (R := ℝ) {d : Exponent | d.degree = 2}).symm
    (Finsupp.single m 1)).val = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

private def symQuadratic : Sym2 (Fin 3) ≃ Quadratic :=
  (Sym2.equivSym _).trans (Sym.equivNatSum _ _)

private theorem pair_exponent (i j : Fin 3) :
    (symQuadratic (Sym2.mk i j)).val = Finsupp.single i 1 + Finsupp.single j 1 := by
  ext k
  simp only [symQuadratic, Equiv.trans_apply, Finsupp.add_apply, Finsupp.single_apply]
  change (([i, j] : List (Fin 3)) : Multiset (Fin 3)).count k = _
  simp only [Multiset.coe_count, List.count_cons, List.count_nil, Nat.zero_add, beq_iff_eq]
  exact add_comm _ _

private def quotientBasis : Basis (Fin 6) ℝ (homogeneousSubmodule (Fin 3) ℝ 2) :=
  monomialBase.reindex (pairOrder.trans symQuadratic).symm

private def screenBasis : Basis (Fin 12) ℝ (ScreenDomain (Fin 3)) :=
  (operatorBasis.prod quotientBasis).reindex finSumFinEquiv

private def exponent (a b c : ℕ) : Exponent :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] private theorem exponent_first (a b c : ℕ) : exponent a b c 0 = a := by simp [exponent]
@[simp] private theorem exponent_second (a b c : ℕ) : exponent a b c 1 = b := by simp [exponent]
@[simp] private theorem exponent_third (a b c : ℕ) : exponent a b c 2 = c := by simp [exponent]

private theorem exponent_degree (a b c : ℕ) : (exponent a b c).degree = a + b + c := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc]

@[simp] private theorem exponent_eq (a b c d e f : ℕ) :
    exponent a b c = exponent d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun m : Exponent => m 0) h,
      by simpa using congrArg (fun m : Exponent => m 1) h,
      by simpa using congrArg (fun m : Exponent => m 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp] private theorem exponent_add (a b c d e f : ℕ) :
    exponent a b c + exponent d e f = exponent (a + d) (b + e) (c + f) := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply]

private abbrev term (a b c : ℕ) (r : ℝ) : Poly := monomial (exponent a b c) r

@[simp] private theorem exponent_sub_first (a b c : ℕ) :
    exponent a b c - Finsupp.single 0 1 = exponent (a - 1) b c := by
  ext i
  fin_cases i <;> norm_num [Finsupp.tsub_apply, Finsupp.single_apply, exponent, Fin.ext_iff]

@[simp] private theorem exponent_sub_second (a b c : ℕ) :
    exponent a b c - Finsupp.single 1 1 = exponent a (b - 1) c := by
  ext i
  fin_cases i <;> norm_num [Finsupp.tsub_apply, Finsupp.single_apply, exponent, Fin.ext_iff]

@[simp] private theorem exponent_sub_third (a b c : ℕ) :
    exponent a b c - Finsupp.single 2 1 = exponent a b (c - 1) := by
  ext i
  fin_cases i <;> norm_num [Finsupp.tsub_apply, Finsupp.single_apply, exponent, Fin.ext_iff]

private theorem pair_diagonal (i : Fin 3) :
    (symmetricBase (Sym2.mk i i)).val = Matrix.single i i 1 := by
  ext j k
  simp [symmetricBase, Pi.single_apply, Matrix.single_apply, eq_comm, and_comm]

private theorem pair_off_diagonal (i j : Fin 3) (h : i ≠ j) :
    (symmetricBase (Sym2.mk i j)).val = Matrix.single i j 1 + Matrix.single j i 1 := by
  ext k l
  simp [symmetricBase, Pi.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all
  aesop

private theorem screenBasis_left (j : Fin 6) :
    screenBasis (Fin.castAdd 6 j) = (operatorBasis j, 0) := by
  rw [screenBasis, Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Basis.prod_apply]
  rfl

private theorem screenBasis_right (j : Fin 6) :
    screenBasis (Fin.natAdd 6 j) = (0, quotientBasis j) := by
  rw [screenBasis, Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Basis.prod_apply]
  rfl

private def energy (τ : ℝ) : Poly :=
  term 2 0 0 (1 + τ) + term 0 2 0 (1 + τ) + term 0 0 2 (1 + τ)

private def moment : Poly := term 6 0 0 1 + term 0 6 0 1 + term 0 0 6 1 + term 2 2 2 1

private def pivotExponents (i : Fin 12) : Exponent :=
  ![exponent 4 0 0, exponent 0 4 0, exponent 0 0 4,
    exponent 0 2 2, exponent 2 0 2, exponent 2 2 0,
    exponent 3 1 0, exponent 1 1 2, exponent 3 0 1, exponent 1 2 1,
    exponent 0 3 1, exponent 2 1 1] i

private def pivot (i : Fin 12) : QuarticMonomial (Fin 3) :=
  ⟨pivotExponents i, by fin_cases i <;> norm_num [pivotExponents, exponent_degree]⟩

private def rowEmbedding : Fin 12 ↪ QuarticMonomial (Fin 3) where
  toFun := pivot
  inj' := by
    intro i j h
    have same := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [pivot, pivotExponents]

private def base : Matrix (Fin 12) (Fin 12) ℚ :=
  !![30,  0,  0, 0, 0, 0, -1,  0,  0,  0,  0,  0;
      0, 30,  0, 0, 0, 0,  0, -1,  0,  0,  0,  0;
      0,  0, 30, 0, 0, 0,  0,  0, -1,  0,  0,  0;
      2,  0,  0, 0, 0, 0,  0, -1, -1,  0,  0,  0;
      0,  2,  0, 0, 0, 0, -1,  0, -1,  0,  0,  0;
      0,  0,  2, 0, 0, 0, -1, -1,  0,  0,  0,  0;
      0,  0,  0, 0, 0, 0,  0,  0,  0, -1,  0,  0;
      0,  0,  0, 8, 0, 0,  0,  0,  0, -1,  0,  0;
      0,  0,  0, 0, 0, 0,  0,  0,  0,  0, -1,  0;
      0,  0,  0, 0, 8, 0,  0,  0,  0,  0, -1,  0;
      0,  0,  0, 0, 0, 0,  0,  0,  0,  0,  0, -1;
      0,  0,  0, 0, 0, 8,  0,  0,  0,  0,  0, -1]

private theorem base_zero_kernel (v : Fin 12 → ℚ) (vanish : base *ᵥ v = 0) : v = 0 := by
  have equations : (30 * v 0 - v 6 = 0) ∧ (30 * v 1 - v 7 = 0) ∧ (30 * v 2 - v 8 = 0) ∧
      (2 * v 0 - v 7 - v 8 = 0) ∧ (2 * v 1 - v 6 - v 8 = 0) ∧ (2 * v 2 - v 6 - v 7 = 0) ∧
      (v 9 = 0) ∧ (8 * v 3 - v 9 = 0) ∧ (v 10 = 0) ∧ (8 * v 4 - v 10 = 0) ∧
      (v 11 = 0) ∧ (8 * v 5 - v 11 = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (0 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (1 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (2 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (3 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (4 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (5 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (6 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (7 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (8 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (9 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (10 : Fin 12)
    | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, base, Matrix.cons_val', Fin.succ,
        sub_eq_add_neg, add_assoc] using congrFun vanish (11 : Fin 12)
  rcases equations with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  funext i
  fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith
  · change v 3 = 0; linarith
  · change v 4 = 0; linarith
  · change v 5 = 0; linarith
  · change v 6 = 0; linarith
  · change v 7 = 0; linarith
  · change v 8 = 0; linarith
  · change v 9 = 0; linarith
  · change v 10 = 0; linarith
  · change v 11 = 0; linarith

private theorem base_det_ne_zero : base.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det base).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w same
  exact sub_eq_zero.mp (base_zero_kernel (v - w) (by rw [mulVec_sub, same, sub_self]))

private def operatorPolynomials (j : Fin 6) : Poly :=
  ![term 4 0 0 30 + term 0 2 2 2, term 0 4 0 30 + term 2 0 2 2, term 0 0 4 30 + term 2 2 0 2,
    term 1 1 2 8, term 1 2 1 8, term 2 1 1 8] j

private theorem operator_column (j : Fin 6) :
    quadApply (operatorBasis j).val moment = operatorPolynomials j := by
  have column : operatorBasis j = symmetricBase (pairs j) := by simp [operatorBasis, pairOrder]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [column]
  fin_cases j <;>
    norm_num [pairs, operatorPolynomials, pair_diagonal, pair_off_diagonal, quadApply_single,
      quadApply_symmetric_pair, moment, smul_eq_C_mul, C_mul_monomial, h01, h02, h12]

private def quotientExponents (j : Fin 6) : Exponent :=
  ![exponent 2 0 0, exponent 0 2 0, exponent 0 0 2,
    exponent 1 1 0, exponent 1 0 1, exponent 0 1 1] j

private theorem quotient_column (j : Fin 6) :
    (quotientBasis j).val = monomial (quotientExponents j) 1 := by
  rw [quotientBasis, Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply, monomialBase_val]
  change monomial (symQuadratic (pairs j)).val 1 = _
  congr 2
  apply Finsupp.ext
  intro i
  fin_cases j <;> fin_cases i <;>
    (norm_num [pairs, quotientExponents, pair_exponent, Finsupp.add_apply, Finsupp.single_apply] <;> decide)

private def columnScale (τ : ℝ) (j : Fin 12) : ℝ := if j.val < 6 then 1 else 1 + τ

set_option maxHeartbeats 1000000 in
private theorem assembled_minor (τ : ℝ) :
    (coefficientMatrix screenBasis (energy τ) moment).submatrix rowEmbedding id =
      base.map (Rat.castHom ℝ) * diagonal (columnScale τ) := by
  ext i j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 6) (n := 6)).surjective j
  rcases j with j | j
  · rw [finSumFinEquiv_apply_left, mul_diagonal, submatrix_apply, id_eq,
      coefficientMatrix_apply, divisibilityScreen_apply, screenBasis_left]
    change (quadApply (operatorBasis j).val moment - energy τ * 0).coeff (pivotExponents i) = _
    rw [mul_zero, sub_zero, operator_column]
    fin_cases i <;> fin_cases j <;>
      norm_num [operatorPolynomials, pivotExponents, base, Matrix.cons_val', columnScale,
        Fin.castAdd, Fin.castLE, coeff_add, coeff_monomial]
  · rw [finSumFinEquiv_apply_right, mul_diagonal, submatrix_apply, id_eq,
      coefficientMatrix_apply, divisibilityScreen_apply, screenBasis_right]
    change (quadApply (0 : Matrix (Fin 3) (Fin 3) ℝ) moment -
      energy τ * (quotientBasis j).val).coeff (pivotExponents i) = _
    rw [quotient_column]
    have zero : quadApply (0 : Matrix (Fin 3) (Fin 3) ℝ) moment = 0 := by simp [quadApply_apply]
    rw [zero, zero_sub, coeff_neg]
    fin_cases i <;> fin_cases j <;>
      norm_num [energy, quotientExponents, pivotExponents, base, Matrix.cons_val', columnScale, Fin.natAdd,
        add_mul, monomial_mul, coeff_add, coeff_monomial]

private def coefficients : Fin 7 → ℚ := ![1, 6, 15, 20, 15, 6, 1]

private def fixtureMinor : SignMinor (fun τ => coefficientMatrix screenBasis (energy τ) moment) 6 where
  rows := rowEmbedding
  coefficient := coefficients
  constant := by norm_num [coefficients]
  nonnegative := by intro j; fin_cases j <;> norm_num [coefficients]
  scale := base.det
  scale_ne_zero := base_det_ne_zero
  determinant τ := by
    rw [assembled_minor, det_mul, det_diagonal]
    change ((Rat.castHom ℝ).mapMatrix base).det * _ = _
    rw [← (Rat.castHom ℝ).map_det]
    congr 1
    norm_num [columnScale, evaluate, coefficients, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.succ]
    ring

/-- The concrete assembled fixture excludes every nonzero symmetric cancellation
operator at every nonnegative length and every target. -/
theorem fixture_excludes {τ K : ℝ} (hτ : 0 ≤ τ) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) (cancel : quadApply B (K • energy τ ^ 3 - moment) = 0) : B = 0 := by
  refine excludes_cancellation_of_signMinor screenBasis energy moment fixtureMinor hτ ?_ hB cancel
  unfold energy
  repeat' apply IsHomogeneous.add
  all_goals apply isHomogeneous_monomial; norm_num [exponent_degree]

end
end Max.ApolarMinorCertificateRegressions
