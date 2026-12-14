import Max.Remeshing.MovingPlanar
import Max.Heat.BranchHeatRootCover

/-! Restrict a verified real-line sign cover to the closed unit step. -/

namespace Max.MovingPlanar

open Polynomial BranchHeatRootCover

set_option autoImplicit false

namespace Quadratic

private def coefficient (q : Quadratic) : ℕ → ℚ
  | 0 => q.constant
  | 1 => q.linear
  | 2 => q.quadratic
  | _ => 0

/-- The coefficient list as a sparse rational polynomial, with executable support. -/
def toPolynomial (q : Quadratic) : ℚ[X] :=
  ⟨{ support := ({0, 1, 2} : Finset ℕ).filter (fun i => coefficient q i ≠ 0)
     toFun := coefficient q
     mem_support_toFun := fun i => by
       rcases i with _ | (_ | (_ | i)) <;> simp [coefficient] }⟩

private theorem toPolynomial_coeff (q : Quadratic) (i : ℕ) :
    q.toPolynomial.coeff i = coefficient q i := rfl

theorem toPolynomial_eq (q : Quadratic) :
    q.toPolynomial = C q.constant + monomial 1 q.linear + monomial 2 q.quadratic := by
  ext i
  rcases i with _ | (_ | (_ | i)) <;>
    simp [toPolynomial_coeff, coefficient, coeff_add, coeff_C, coeff_monomial]

theorem realEval_toPolynomial (q : Quadratic) (t : ℝ) :
    realEval q.toPolynomial t = q.eval t := by
  rw [toPolynomial_eq]
  simp [realEval, Quadratic.eval]

end Quadratic

/-- Two exact polynomial columns decide closed unit-step membership from signs. -/
structure UnitStepGuards {k : ℕ} (p : Columns k) where
  lower : Fin k
  upper : Fin k
  lower_eq : p lower = X
  upper_eq : p upper = 1 - X

namespace UnitStepGuards

variable {k : ℕ} {p : Columns k} (g : UnitStepGuards p)

def includes (signs : Fin k → SignType) : Bool :=
  decide (0 ≤ signs g.lower ∧ 0 ≤ signs g.upper)

theorem includes_signsAt_eq_true_iff (t : ℝ) :
    g.includes (signsAt p t) = true ↔ 0 ≤ t ∧ t ≤ 1 := by
  simp [includes, signsAt, g.lower_eq, g.upper_eq, realEval, sub_nonneg]

end UnitStepGuards

private def guardPolynomial (i : Fin 2) : ℚ[X] :=
  if i = 0 then (⟨0, 1, 0⟩ : Quadratic).toPolynomial else (⟨1, -1, 0⟩ : Quadratic).toPolynomial

private theorem guardPolynomial_lower : guardPolynomial 0 = X := by
  simp [guardPolynomial, Quadratic.toPolynomial_eq, X]

private theorem guardPolynomial_upper : guardPolynomial 1 = 1 - X := by
  simp [guardPolynomial, Quadratic.toPolynomial_eq, X, sub_eq_add_neg]

private def coverColumn (p : ℚ[X]) : ℚ[X] :=
  if p.support.Nonempty then p else (⟨1, 0, 0⟩ : Quadratic).toPolynomial

private theorem coverColumn_one_of_zero {p : ℚ[X]} (hp : p = 0) : coverColumn p = 1 := by
  simp [coverColumn, hp, Quadratic.toPolynomial_eq]

private theorem coverColumn_eq_of_nonzero {p : ℚ[X]} (hp : p ≠ 0) : coverColumn p = p := by
  rw [coverColumn, if_pos (support_nonempty.mpr hp)]

/-- Replace zero columns with a constant one for root verification, then append the
two canonical guards. The original sign indices stay in the same order. -/
def unitStepColumns {k : ℕ} (p : Columns k) : Columns (k + 2) :=
  Fin.addCases (fun i => coverColumn (p i)) guardPolynomial

@[simp] theorem unitStepColumns_original {k : ℕ} (p : Columns k) (i : Fin k) (hp : p i ≠ 0) :
    unitStepColumns p (i.castAdd 2) = p i := by
  simpa only [unitStepColumns, Fin.addCases_left] using coverColumn_eq_of_nonzero hp

@[simp] theorem unitStepColumns_zero {k : ℕ} (p : Columns k) (i : Fin k) (hp : p i = 0) :
    unitStepColumns p (i.castAdd 2) = 1 := by
  simpa only [unitStepColumns, Fin.addCases_left] using coverColumn_one_of_zero hp

def unitStepGuards {k : ℕ} (p : Columns k) : UnitStepGuards (unitStepColumns p) where
  lower := Fin.natAdd k 0
  upper := Fin.natAdd k 1
  lower_eq := by
    rw [unitStepColumns, Fin.addCases_right]
    exact guardPolynomial_lower
  upper_eq := by
    rw [unitStepColumns, Fin.addCases_right]
    exact guardPolynomial_upper

theorem unitStepColumns_nonzero {k : ℕ} (p : Columns k) (i : Fin (k + 2)) :
    unitStepColumns p i ≠ 0 := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    by_cases h : p j = 0
    · rw [unitStepColumns_zero p j h]
      exact one_ne_zero
    · rwa [unitStepColumns_original p j h]
  · intro j
    rw [unitStepColumns, Fin.addCases_right]
    fin_cases j
    · change guardPolynomial 0 ≠ 0
      rw [guardPolynomial_lower]
      exact X_ne_zero
    · change guardPolynomial 1 ≠ 0
      rw [guardPolynomial_upper]
      intro h
      have h0 := congrArg (fun f : ℚ[X] => f.eval 0) h
      simp at h0

end Max.MovingPlanar

namespace Max.BranchHeatRootCover.VerifiedCover

open Polynomial MovingPlanar

variable {k n : ℕ} {p : Columns k} (cover : VerifiedCover p n) (g : UnitStepGuards p)

/-- A selected cell contains exactly times in the closed unit step. -/
theorem cellIncluded_iff {i : Cell n} {t : ℝ} (ht : t ∈ cover.cell i) :
    g.includes (cover.cellSigns i) = true ↔ 0 ≤ t ∧ t ≤ 1 := by
  rw [cover.cellSigns_correct ht, g.includes_signsAt_eq_true_iff]

/-- The endpoints occur as selected singleton sections of the verified cover. -/
theorem unitStep_endpoint_sections :
    (∃ i, cover.root i = 0 ∧ g.includes (cover.sectionSigns i) = true) ∧
      (∃ i, cover.root i = 1 ∧ g.includes (cover.sectionSigns i) = true) := by
  obtain ⟨i, hi⟩ := cover.root_of_zero (j := g.lower)
    (x := (0 : ℝ)) (by simp [realEval, g.lower_eq])
  obtain ⟨j, hj⟩ := cover.root_of_zero (j := g.upper)
    (x := (1 : ℝ)) (by simp [realEval, g.upper_eq])
  have h0 : (0 : ℝ) ∈ cover.cell (.inl i) := hi
  have h1 : (1 : ℝ) ∈ cover.cell (.inl j) := hj
  exact ⟨⟨i, hi.symm, (cover.cellIncluded_iff g h0).mpr (by norm_num)⟩,
    ⟨j, hj.symm, (cover.cellIncluded_iff g h1).mpr (by norm_num)⟩⟩

/-- Test each included section or sector using the supplied cover's verified root counts.
The underlying cover requires nonzero columns. -/
def checkGuardedUnitStep (accept : (Fin k → SignType) → Bool) : Bool :=
  decide (∀ i : Cell n, g.includes (cover.cellSigns i) = true → accept (cover.cellSigns i) = true)

theorem checkGuardedUnitStep_eq_true_iff (accept : (Fin k → SignType) → Bool) :
    cover.checkGuardedUnitStep g accept = true ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → accept (signsAt p t) = true := by
  simp only [checkGuardedUnitStep, decide_eq_true_eq]
  rw [← cover.forall_iff (fun signs => g.includes signs = true → accept signs = true)]
  constructor
  · intro h t hlo hhi
    exact h t ((g.includes_signsAt_eq_true_iff t).mpr ⟨hlo, hhi⟩)
  · intro h t ht
    obtain ⟨hlo, hhi⟩ := (g.includes_signsAt_eq_true_iff t).mp ht
    exact h t hlo hhi

end Max.BranchHeatRootCover.VerifiedCover

namespace Max.MovingPlanar

open BranchHeatRootCover

/-- Interpret the normalized cover signs as signs of the original columns. -/
def unitStepOriginalSigns {k : ℕ} (p : Columns k) (signs : Fin (k + 2) → SignType) :
    Fin k → SignType :=
  fun i => if (p i).support.Nonempty then signs (i.castAdd 2) else 0

theorem unitStepOriginalSigns_correct {k : ℕ} (p : Columns k) (t : ℝ) :
    unitStepOriginalSigns p (signsAt (unitStepColumns p) t) = signsAt p t := by
  funext i
  by_cases h : p i = 0
  · simp [unitStepOriginalSigns, signsAt, h, realEval]
  · simp only [unitStepOriginalSigns, if_pos (Polynomial.support_nonempty.mpr h), signsAt,
      unitStepColumns_original p i h]

/-- Closed-step checking with canonical guards and the original column signs.
Persistent zero columns are represented by constant ones in the root cover and
their actual zero signs are restored before testing the predicate. -/
def checkUnitStep {k n : ℕ} {p : Columns k} (cover : VerifiedCover (unitStepColumns p) n)
    (accept : (Fin k → SignType) → Bool) : Bool :=
  cover.checkGuardedUnitStep (unitStepGuards p) (fun signs => accept (unitStepOriginalSigns p signs))

theorem checkUnitStep_eq_true_iff {k n : ℕ} {p : Columns k}
    (cover : VerifiedCover (unitStepColumns p) n) (accept : (Fin k → SignType) → Bool) :
    checkUnitStep cover accept = true ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → accept (signsAt p t) = true := by
  rw [checkUnitStep, cover.checkGuardedUnitStep_eq_true_iff]
  simp only [unitStepOriginalSigns_correct]

end Max.MovingPlanar
