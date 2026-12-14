import Max.Fracture.FrozenPatchNoisyEndpoint

/-! Exact exposure and endpoint controls on the original noisy endpoint records. -/

namespace Max.FrozenPatchNoisyEndpointRegressions

open FrozenPatchNoisyProbeCertificates FrozenPatchNoisyEndpoint
open scoped BigOperators
set_option autoImplicit false

private def budget : ReplayBudget where
  maxReads := 2
  maxAtoms := 2
  maxTermsPerInterval := 3
  maxDegree := 4
  maxEpoch := 1
  maxInputBits := 32
  maxArithmeticBits := 1024

def contactRecord : Record :=
  ⟨1, 1/4, #[⟨0, -292/527, 344305/2221832, 0⟩, ⟨1, -9/16, 655/4096, 0⟩]⟩

private def contactExposure : Certificate contactRecord where
  multipliers := ⟨(-9/16)^2 - (527/512) * (-292/527)^2, #v[527/512, -1]⟩
  negative := {
    square := [-1/2, 1]
    terms := [⟨1/2, 0, 2⟩, ⟨5/16, 0, 1⟩, ⟨3/64, 0, 0⟩] }
  positive := {
    square := [-1/2, 1]
    terms := [⟨1/2, 2, 0⟩, ⟨3/16, 1, 0⟩, ⟨1/64, 0, 0⟩] }

private def contactAtoms : Array Atom := #[⟨0, 1/2⟩, ⟨1/2, 1/2⟩]

private def contactBound : Multipliers contactRecord :=
  ⟨(4216/641) * (292/527)^2, #v[-4216/641, 0]⟩

private def contactSet : Set ℝ := {x | x = 0 ∨ x = 1/2}

theorem contact_replay :
    checkExposure budget contactRecord contactExposure = .ok () ∧
    checkState budget contactRecord contactAtoms = .ok 1 := by
  decide +kernel

theorem contact_degree_refusal :
    checkExposure { budget with maxDegree := 3 } contactRecord contactExposure =
      .error (.resourceRefusal .expandedDegree) := by
  decide +kernel

private theorem contact_factor (x : ℝ) :
    (AffineRow.ofMultipliers contactExposure.multipliers).eval x =
      (1/2) * x * (x - 1/8) * (x - 1/2)^2 := by
  rw [AffineRow.ofMultipliers_eval, affineAt_eq]
  change (contactExposure.multipliers.constant : ℝ) +
    (∑ j : Fin 2, (contactExposure.multipliers.coefficient j : ℝ) *
      kernel (contactRecord.readAt j) x) = _
  rw [Fin.sum_univ_two]
  norm_num [contactExposure, contactRecord, Record.readAt, Multipliers.coefficient, Vector.get, kernel]
  ring

private theorem contact_cover (x : ℝ) (support : Allowed (contactRecord.floor : ℝ) x)
    (zero : (AffineRow.ofMultipliers contactExposure.multipliers).eval x = 0) : x ∈ contactSet := by
  by_cases atZero : x = 0
  · exact Or.inl atZero
  have away : x ≤ -(1/4 : ℝ) ∨ (1/4 : ℝ) ≤ x := by
    rcases support.resolve_left atZero with ⟨_, left⟩ | ⟨right, _⟩
    · exact Or.inl (by simpa [contactRecord] using left)
    · exact Or.inr (by simpa [contactRecord] using right)
  have notEighth : x ≠ 1/8 := by
    intro equality
    rcases away with left | right
    · linarith only [left, equality]
    · linarith only [right, equality]
  rw [contact_factor] at zero
  have square := (mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) atZero) (sub_ne_zero.mpr notEighth))
  exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp square))

private theorem contact_bound_values :
    (AffineRow.ofMultipliers contactBound).upperValue = 1 ∧
      (AffineRow.ofMultipliers contactBound).lowerValue = 1 := by
  have exactValues : center contactRecord contactBound + debit contactRecord contactBound = 1 ∧
      center contactRecord contactBound - debit contactRecord contactBound = 1 := by
    decide +kernel
  norm_num [exactValues.1, exactValues.2]

private theorem contact_bound_eq (x : ℝ) (contact : x ∈ contactSet) :
    (AffineRow.ofMultipliers contactBound).eval x = pointLifetime x := by
  have zero : affineAt contactRecord contactBound (0 : ℚ) = 0 := by decide +kernel
  have half : affineAt contactRecord contactBound (1/2 : ℚ) = 2 := by decide +kernel
  have castZero := cast_affineAt contactRecord contactBound (0 : ℚ)
  have castHalf := cast_affineAt contactRecord contactBound (1/2 : ℚ)
  change x = 0 ∨ x = 1/2 at contact
  rcases contact with rfl | rfl
  · simpa [zero, pointLifetime] using castZero.symm
  · norm_num [half] at castHalf
    simpa [pointLifetime, show (1/2 : ℝ) ≠ 0 by norm_num] using castHalf.symm

private theorem contact_feasible : FeasibleAt contactRecord 1 := by
  simpa using checkState_sound contact_replay.2

/-- The two exact endpoints are both one, with an independently checked
half-mass state at zero and one half. -/
theorem contact_exact_value {heat : ℝ} (feasible : FeasibleAt contactRecord heat) : heat = 1 := by
  obtain ⟨_, _, _, fits, rfl⟩ := feasible
  have exposure := checkExposure_zeroExposure contact_replay.1
  apply le_antisymm
  · rw [← contact_bound_values.1]
    exact exposure.upper_sound fits contact_cover (fun x hx => (contact_bound_eq x hx).ge)
  · rw [← contact_bound_values.2]
    exact exposure.lower_sound fits contact_cover (fun x hx => (contact_bound_eq x hx).le)

theorem contact_exact_cutoff :
    UniversalComplement contactRecord 1 ∧ IsGreatest {heat | FeasibleAt contactRecord heat} 1 := by
  have exposure := checkExposure_zeroExposure contact_replay.1
  have complement := exposure.complement contact_cover
    (fun x hx => (contact_bound_eq x hx).ge) contact_bound_values.1.le ⟨1, contact_feasible⟩
  exact ⟨complement, contact_feasible, fun _ feasible => complement.2 _ feasible⟩

/-- The repeated kernel has distinct raw intervals touching at one half. -/
def repeatedRecord : Record :=
  ⟨1, 1, #[⟨0, 0, 1/4, 1/4⟩, ⟨0, 0, 3/4, 1/4⟩]⟩

private def repeatedExposure : Certificate repeatedRecord where
  multipliers := ⟨0, #v[1, -1]⟩
  negative := { terms := [] }
  positive := { terms := [] }

theorem repeated_replay :
    checkExposure budget repeatedRecord repeatedExposure = .ok () ∧
    check budget repeatedRecord .separator repeatedExposure = .error .rejectedEvidence ∧
    checkState budget repeatedRecord #[⟨0, 1/2⟩, ⟨1, 1/2⟩] = .ok 1 := by
  decide +kernel

theorem repeated_saturates {ι : Type*} [Fintype ι] {drive conductance : ι → ℝ}
    (fits : Fits repeatedRecord drive conductance) :
    prediction (repeatedRecord.readAt ⟨0, by decide⟩) drive conductance = 1/2 ∧
      prediction (repeatedRecord.readAt ⟨1, by decide⟩) drive conductance = 1/2 := by
  have exposure := checkExposure_zeroExposure repeated_replay.1
  constructor
  · have upper := exposure.prediction_eq_upper fits ⟨0, by decide⟩ (by
      change (0 : ℝ) < ((1 : ℚ) : ℝ)
      norm_num)
    norm_num [repeatedRecord, Record.readAt] at upper ⊢
    exact upper
  · have lower := exposure.prediction_eq_lower fits ⟨1, by decide⟩ (by
      change ((-1 : ℚ) : ℝ) < (0 : ℝ)
      norm_num)
    norm_num [repeatedRecord, Record.readAt] at lower ⊢
    exact lower

private def separatedRecord : Record :=
  ⟨1, 1, #[⟨0, 0, 1/4, 1/4⟩, ⟨0, 0, 4/5, 1/5⟩]⟩

private def separatedCertificate : Certificate separatedRecord where
  multipliers := ⟨0, #v[1, -1]⟩
  negative := { terms := [] }
  positive := { terms := [] }

theorem separated_replay :
    checkExposure budget separatedRecord separatedCertificate = .error .rejectedEvidence ∧
    check budget separatedRecord .separator separatedCertificate = .ok (-1/10) :=
  by decide +kernel

theorem separated_incompatible : ¬ Compatible separatedRecord :=
  checkSeparator_incompatible separated_replay.2

end Max.FrozenPatchNoisyEndpointRegressions
