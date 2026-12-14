import Max.Contact.TraceTransferCertificates
import Mathlib.Tactic.Positivity

/-! Checked boundary cases for rational trace replay and the shared energy lift. -/

namespace Max.TraceTransferCertificatesRegressions

open Max.TraceTransferCertificates

set_option autoImplicit false

noncomputable section

private def traceNormSqPolynomial : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

private theorem traceNormSqPolynomial_homogeneous : traceNormSqPolynomial.IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) 2).add
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) 2)

private theorem traceNormSqPolynomial_eval (z : Trace) :
    traceNormSqPolynomial.eval₂ (Rat.castHom ℝ) (traceCoordinates z) = traceNormSq z := by
  simp [traceNormSqPolynomial, traceNormSq]

private def quadraticValue (z : Trace) : ℝ :=
  if z = 0 then 0 else
    traceNormSqPolynomial.eval₂ (Rat.castHom ℝ) (traceCoordinates z) / traceNormSq z

/-- The continuous constant residuals satisfy the raw cleared checks, but the
zero extension fails and the numerator degree prevents a replay record. -/
theorem too_low_degree_clears_but_fails_zero_fiber :
    (∀ z : Trace, 0 ≤ traceNormSq z * (-1) +
        traceNormSqPolynomial.eval₂ (Rat.castHom ℝ) (traceCoordinates z) ∧
      0 ≤ traceNormSq z * 1 - traceNormSqPolynomial.eval₂ (Rat.castHom ℝ) (traceCoordinates z)) ∧
    (-1 : ℝ) + quadraticValue 0 < 0 ∧
    ¬ ∃ q : RationalTransfer, q.numerator = traceNormSqPolynomial ∧ q.exponent = 1 := by
  refine ⟨fun z => ?_, by norm_num [quadraticValue], ?_⟩
  · simp [traceNormSqPolynomial_eval]
  · rintro ⟨q, numeratorEq, exponentEq⟩
    have nonzero : traceNormSqPolynomial ≠ 0 := by
      intro zero
      have evalOne := traceNormSqPolynomial_eval (1, 0)
      norm_num [zero, traceNormSq] at evalOne
    have degree := q.homogeneous
    rw [numeratorEq, exponentEq] at degree
    have mismatch := traceNormSqPolynomial_homogeneous.inj_right degree nonzero
    norm_num at mismatch

private def zeroNumerator : RationalTransfer where
  numerator := 0
  exponent := 1
  homogeneous := MvPolynomial.isHomogeneous_zero (Fin 2) ℚ 8

private def zeroTraceFailure (_ : Unit) (z : Trace) : ℝ := if z = 0 then -1 else 0

private def zeroResidual : Unit → Trace → ℝ := fun _ _ => 0

/-- The generic cleared checks alone can miss even a negative joint residual.
The numerator obeys the required scaling here and the left residual is discontinuous. -/
theorem clearing_misses_negative_joint_zero_fiber :
    zeroNumerator.Cleared zeroTraceFailure zeroResidual ∧
      zeroTraceFailure () 0 + zeroResidual () 0 < 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro _ z
    by_cases zero : z = 0 <;>
      simp [RationalTransfer.denominator, RationalTransfer.evalNumerator,
        zeroNumerator, zeroTraceFailure, zero]
  · intro _ z
    simp [RationalTransfer.evalNumerator, zeroNumerator, zeroResidual]
  · norm_num [zeroTraceFailure, zeroResidual]

private def degreeEightNumerator : RationalTransfer where
  numerator := traceNormSqPolynomial ^ 4
  exponent := 1
  homogeneous := traceNormSqPolynomial_homogeneous.pow 4

private theorem degreeEightNumerator_eval (z : Trace) :
    degreeEightNumerator.evalNumerator z = traceNormSq z ^ 4 := by
  simp [RationalTransfer.evalNumerator, degreeEightNumerator, traceNormSqPolynomial_eval]

private def leftSextic (x : ℝ) (z : Trace) : ℝ := x ^ 6 - traceNormSq z ^ 3

private def rightSextic (y : ℝ) (z : Trace) : ℝ := y ^ 6 + traceNormSq z ^ 3

/-- The continuity route certifies both zero fibers from cleared sign checks
and the excess numerator degree. -/
theorem sextic_transfer_certified_by_continuity :
    degreeEightNumerator.Accepted leftSextic rightSextic := by
  have cleared : degreeEightNumerator.Cleared leftSextic rightSextic := by
    constructor
    · intro x z
      calc
        0 ≤ traceNormSq z * x ^ 6 := mul_nonneg (traceNormSq_nonnegative z) (by positivity)
        _ = _ := by
          rw [degreeEightNumerator_eval]
          simp [RationalTransfer.denominator, degreeEightNumerator, leftSextic]
          ring
    · intro y z
      calc
        0 ≤ traceNormSq z * y ^ 6 := mul_nonneg (traceNormSq_nonnegative z) (by positivity)
        _ = _ := by
          rw [degreeEightNumerator_eval]
          simp [RationalTransfer.denominator, degreeEightNumerator, rightSextic]
          ring
  have normContinuous : Continuous traceNormSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  refine cleared.accepted_of_continuous (fun x => ?_) (fun y => ?_)
  · exact (continuous_const.sub (normContinuous.pow 3)).continuousAt
  · exact (continuous_const.add (normContinuous.pow 3)).continuousAt

/-- A separate feasible budget for each patch does not entail a common budget. -/
theorem separate_budgets_can_disagree :
    (∃ τ : ℝ, τ ∈ Set.Icc 0 1 ∧ (3 / 4 : ℝ) ≤ τ) ∧
    (∃ τ : ℝ, τ ∈ Set.Icc 0 1 ∧ (3 / 4 : ℝ) ≤ 1 - τ) ∧
    ¬ (∃ τ : ℝ, τ ∈ Set.Icc 0 1 ∧ (3 / 4 : ℝ) ≤ τ ∧ (3 / 4 : ℝ) ≤ 1 - τ) := by
  refine ⟨⟨3 / 4, by norm_num [Set.mem_Icc], le_rfl⟩,
    ⟨1 / 4, by norm_num [Set.mem_Icc], by norm_num⟩, ?_⟩
  intro shared
  have total := (energy_budget_iff (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num : 0 ≤ (3 / 4 : ℝ))).mpr shared
  norm_num at total

private def localEnergy (x : ℝ) (z : Trace) : ℝ := x ^ 2 + traceNormSq z

private theorem localEnergy_nonnegative (x : ℝ) (z : Trace) : 0 ≤ localEnergy x z :=
  add_nonneg (sq_nonneg _) (traceNormSq_nonnegative z)

private theorem localEnergy_smul (a x : ℝ) (z : Trace) :
    localEnergy (a • x) (a • z) = a ^ 2 * localEnergy x z := by
  simp only [localEnergy, smul_eq_mul, traceNormSq_smul]
  ring

private def cubeForms : PatchForms ℝ ℝ where
  leftEnergy := localEnergy
  rightEnergy := localEnergy
  leftMoment x z := localEnergy x z ^ 3
  rightMoment y z := localEnergy y z ^ 3
  leftEnergy_nonnegative := localEnergy_nonnegative
  rightEnergy_nonnegative := localEnergy_nonnegative

private def cubeCertificate : cubeForms.LiftedCertificate 1 where
  split _ τ := τ ^ 3
  left_nonnegative x z τ _ bound :=
    sub_nonneg.mpr (pow_le_pow_left₀ (localEnergy_nonnegative x z) bound 3)
  right_nonnegative y z τ interval bound := by
    change 0 ≤ 1 - τ ^ 3 - localEnergy y z ^ 3
    have rightBound := pow_le_pow_left₀ (localEnergy_nonnegative y z) bound 3
    have slack : 0 ≤ 3 * τ * (1 - τ) :=
      mul_nonneg (mul_nonneg (by norm_num) interval.1) (sub_nonneg.mpr interval.2)
    nlinarith only [rightBound, slack]

/-- The same-budget local certificate yields a full-space bound, including
the zero-energy state. -/
theorem certified_sum_cubes_bound (x y : ℝ) (z : Trace) :
    localEnergy x z ^ 3 + localEnergy y z ^ 3 ≤ (localEnergy x z + localEnergy y z) ^ 3 := by
  have quadratic (a x y : ℝ) (z : Trace) :
      cubeForms.energy (a • x) (a • y) (a • z) = a ^ 2 * cubeForms.energy x y z := by
    simp only [PatchForms.energy, cubeForms, localEnergy_smul]
    ring
  have sextic (a x y : ℝ) (z : Trace) :
      cubeForms.moment (a • x) (a • y) (a • z) = a ^ 6 * cubeForms.moment x y z := by
    simp only [PatchForms.moment, cubeForms, localEnergy_smul]
    ring
  have zeroEnergy (x y : ℝ) (z : Trace) (zero : cubeForms.energy x y z = 0) :
      cubeForms.moment x y z ≤ 0 := by
    obtain ⟨leftZero, rightZero⟩ := (add_eq_zero_iff_of_nonneg
      (localEnergy_nonnegative x z) (localEnergy_nonnegative y z)).mp zero
    simp [PatchForms.moment, cubeForms, leftZero, rightZero]
  simpa [PatchForms.moment, PatchForms.energy, cubeForms] using
    cubeForms.full_bound_of_unit_energy_bound quadratic sextic zeroEnergy
      cubeCertificate.unit_energy_bound x y z

end

end Max.TraceTransferCertificatesRegressions

/-- info: 'Max.TraceTransferCertificates.RationalTransfer.accepted_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TraceTransferCertificates.RationalTransfer.accepted_iff

/-- info: 'Max.TraceTransferCertificates.RationalTransfer.Cleared.accepted_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TraceTransferCertificates.RationalTransfer.Cleared.accepted_of_continuous

/-- info: 'Max.TraceTransferCertificates.energy_budget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TraceTransferCertificates.energy_budget_iff

/-- info: 'Max.TraceTransferCertificates.PatchForms.unit_energy_bound_iff_full_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TraceTransferCertificates.PatchForms.unit_energy_bound_iff_full_bound
