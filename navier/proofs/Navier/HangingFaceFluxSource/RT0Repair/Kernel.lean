import Navier.HangingFaceFluxSource.RT0Repair.Arithmetic

/-! Exact admission and budget checks for the generated bounded RT₀ verifier. -/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource

/-- The net flux difference in signed face words with coordinate-normal orientation. -/
def netWord (faces : leaf.Rt0Faces) : ℤ :=
  faces.east.val - faces.west.val + faces.north.val - faces.south.val

/-- The candidate has the prescribed cell sources and exterior normals, and its
coordinate normals agree on each interior subface. Fine cells have width one half. -/
structure AdmitsWords (data : leaf.Rt0PatchData) (candidate : leaf.Rt0Patch) : Prop where
  coarse_source : netWord candidate.coarse = data.coarse_source.val
  lower_left_source : 2 * netWord candidate.lower_left = data.lower_left_source.val
  lower_right_source : 2 * netWord candidate.lower_right = data.lower_right_source.val
  upper_right_source : 2 * netWord candidate.upper_right = data.upper_right_source.val
  upper_left_source : 2 * netWord candidate.upper_left = data.upper_left_source.val
  coarse_west : candidate.coarse.west.val = data.coarse_west.val
  coarse_south : candidate.coarse.south.val = data.coarse_south.val
  coarse_north : candidate.coarse.north.val = data.coarse_north.val
  lower_right_east : candidate.lower_right.east.val = data.lower_right_east.val
  upper_right_east : candidate.upper_right.east.val = data.upper_right_east.val
  lower_left_south : candidate.lower_left.south.val = data.lower_left_south.val
  lower_right_south : candidate.lower_right.south.val = data.lower_right_south.val
  upper_left_north : candidate.upper_left.north.val = data.upper_left_north.val
  upper_right_north : candidate.upper_right.north.val = data.upper_right_north.val
  coarse_lower_left : candidate.coarse.east.val = candidate.lower_left.west.val
  coarse_upper_left : candidate.coarse.east.val = candidate.upper_left.west.val
  lower_left_lower_right : candidate.lower_left.east.val = candidate.lower_right.west.val
  upper_left_upper_right : candidate.upper_left.east.val = candidate.upper_right.west.val
  lower_left_upper_left : candidate.lower_left.north.val = candidate.upper_left.south.val
  lower_right_upper_right : candidate.lower_right.north.val = candidate.upper_right.south.val

private theorem widenFace (x : I32) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem net_spec (faces : leaf.Rt0Faces) :
    leaf.net faces ⦃ n => n.val = netWord faces ∧
      -(2 : ℤ) ^ 33 ≤ n.val ∧ n.val ≤ (2 : ℤ) ^ 33 ⦄ := by
  have hEast := widenFace faces.east
  have hWest := widenFace faces.west
  have hNorth := widenFace faces.north
  have hSouth := widenFace faces.south
  unfold leaf.net netWord
  simp only [lift, bind_tc_ok]
  step as ⟨horizontal, hHorizontal⟩
  step as ⟨threeFaces, hThreeFaces⟩
  step as ⟨n, hn⟩
  constructor
  · simpa only [hHorizontal, hThreeFaces, hEast, hWest, hNorth, hSouth] using hn
  · constructor <;> scalar_tac

private theorem wp_ite {α : Type} (p : Prop) [Decidable p]
    (yes no : Result α) (post : WP.Post α) :
    WP.spec (if p then yes else no) post ↔
      if p then WP.spec yes post else WP.spec no post := by
  by_cases h : p <;> simp only [h, ↓reduceIte]

/-- The generated admission check is total over the signed words and returns
true exactly for the prescribed face equations. -/
theorem admitted_spec (data : leaf.Rt0PatchData) (candidate : leaf.Rt0Patch) :
    leaf.admitted data candidate ⦃ b => b = true ↔ AdmitsWords data candidate ⦄ := by
  unfold leaf.admitted
  step with net_spec as ⟨coarse, hCoarse, _, _⟩
  step with net_spec as ⟨llNet, hLLNet, _, _⟩
  step as ⟨ll, hLL⟩
  step with net_spec as ⟨lrNet, hLRNet, _, _⟩
  step as ⟨lr, hLR⟩
  step with net_spec as ⟨urNet, hURNet, _, _⟩
  step as ⟨ur, hUR⟩
  step with net_spec as ⟨ulNet, hULNet, _, _⟩
  step as ⟨ul, hUL⟩
  simp only [lift, bind_tc_ok, IScalar.eq_equiv, widenFace, hCoarse,
    hLL, hLR, hUR, hUL, hLLNet, hLRNet, hURNet, hULNet]
  simp only [wp_ite, WP.spec_ok, Bool.false_eq_true, decide_eq_true_eq, false_iff]
  unfold WP.Pre
  simp only [ite_prop_iff_and]
  repeat' (apply And.intro <;> intro)
  · constructor
    · intro h
      constructor <;> assumption
    · exact AdmitsWords.lower_right_upper_right
  all_goals
    intro h
    cases h
    contradiction

/-- The inclusive absolute cap, or the inclusive comparison with the fixed or the
submitted witness score in the common numerator scale. -/
def BudgetPasses (request : leaf.Rt0RepairRequest) : Prop :=
  let mismatch := mismatchNumerator request.target request.candidate
  match request.budget with
  | .Absolute cap => mismatch ≤ (cap.val : ℤ)
  | .Relative factor amplitude =>
      mismatch * 256 ^ 2 ≤ (factor.val : ℤ) ^ 2 *
        max 0 (dualNumerator request.target request.candidate amplitude.val)
  | .Witnessed factor witness =>
      mismatch * (15 * 256 ^ 2) ≤ (factor.val : ℤ) ^ 2 *
        max 0 (scoreNumerator request.target request.candidate witness)

/-- Exact conditions for the three verifier refusals. Admission precedes every
budget comparison. -/
def RefusalMatches (request : leaf.Rt0RepairRequest) : leaf.Rt0RepairRefusal → Prop
  | .InadmissibleCandidate => ¬ AdmitsWords request.data request.candidate
  | .OverAbsoluteBudget =>
      AdmitsWords request.data request.candidate ∧
        match request.budget with
        | .Absolute cap => (cap.val : ℤ) < mismatchNumerator request.target request.candidate
        | .Relative _ _ => False
        | .Witnessed _ _ => False
  | .InsufficientRelativeEvidence =>
      AdmitsWords request.data request.candidate ∧
        match request.budget with
        | .Absolute _ => False
        | .Relative factor amplitude =>
            (factor.val : ℤ) ^ 2 * max 0 (dualNumerator request.target request.candidate amplitude.val)
              < mismatchNumerator request.target request.candidate * 256 ^ 2
        | .Witnessed factor witness =>
            (factor.val : ℤ) ^ 2 * max 0 (scoreNumerator request.target request.candidate witness)
              < mismatchNumerator request.target request.candidate * (15 * 256 ^ 2)

private theorem clamp_spec (dual : I128) :
    (if dual < 0#i128 then ok 0#i128 else ok dual) ⦃ lower =>
      lower.val = max 0 dual.val ⦄ := by
  have hzero : (0#i128 : I128).val = 0 := rfl
  by_cases negative : dual < 0#i128
  · have h : dual.val < 0 := by
      simpa only [IScalar.lt_equiv, hzero] using negative
    simp only [if_pos negative, WP.spec_ok, hzero, max_eq_left h.le]
  · have h : 0 ≤ dual.val := le_of_not_gt (by
      simpa only [IScalar.lt_equiv, hzero] using negative)
    simp only [if_neg negative, WP.spec_ok, max_eq_right h]

private theorem relativeScale :
    UScalar.hcast .I128 leaf.RT0_FACTOR_SCALE = 256#i128 := by
  rw [leaf.RT0_FACTOR_SCALE]
  decide

private theorem productBounds {x y : ℤ} {a b : ℕ}
    (hx : 0 ≤ x ∧ x ≤ (2 : ℤ) ^ a) (hy : 0 ≤ y ∧ y ≤ (2 : ℤ) ^ b) :
    0 ≤ x * y ∧ x * y ≤ (2 : ℤ) ^ (a + b) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  rw [pow_add]
  exact mul_le_mul hx.2 hy.2 hy.1 (by positivity)

/-- The actual verifier returns on every request. On success it retains the
entire input and returns the exact squared mismatch numerator. -/
theorem verify_spec (request : leaf.Rt0RepairRequest) :
    leaf.verify_rt0_repair request ⦃ result =>
      match result with
      | .Ok cert => cert.request = request ∧
          (cert.squared_mismatch_numerator.val : ℤ) =
            mismatchNumerator request.target request.candidate ∧
          AdmitsWords request.data request.candidate ∧ BudgetPasses request
      | .Err reason => RefusalMatches request reason ⦄ := by
  unfold leaf.verify_rt0_repair
  step with admitted_spec as ⟨admitted, hAdmission⟩
  cases admitted with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, RefusalMatches]
    exact fun h => Bool.noConfusion (hAdmission.mpr h)
  | true =>
    have hAdmitted := hAdmission.mp rfl
    simp only [↓reduceIte]
    step with mismatch_numerator_spec as ⟨mismatch, mismatchValue, mismatchNonneg, mismatchBound⟩
    have mismatchFits : mismatch.val ≤ (UScalar.max .U128 : ℤ) := by scalar_tac
    step with IScalar.hcast_inBounds_spec .U128 mismatch ⟨mismatchNonneg, mismatchFits⟩
      as ⟨encoded, encodedValue⟩
    have numeratorValue := encodedValue.trans mismatchValue
    cases hBudget : request.budget with
    | Absolute cap =>
      have threshold : cap < encoded ↔
          (cap.val : ℤ) < mismatchNumerator request.target request.candidate := by
        rw [← numeratorValue, UScalar.lt_equiv]
        exact_mod_cast Iff.rfl
      by_cases exceeds : cap < encoded
      · simp only [if_pos exceeds, WP.spec_ok, RefusalMatches, hBudget]
        exact ⟨hAdmitted, threshold.mp exceeds⟩
      · have hBudgetPasses : BudgetPasses request := by
          simpa only [BudgetPasses, hBudget] using le_of_not_gt (mt threshold.mpr exceeds)
        simp only [if_neg exceeds, WP.spec_ok, true_and]
        exact ⟨numeratorValue, hAdmitted, hBudgetPasses⟩
    | Relative factor amplitude =>
      step with dual_numerator_spec as ⟨dual, dualValue, dualBound⟩
      step with clamp_spec as ⟨lower, lowerValue⟩
      have lowerBounds : 0 ≤ lower.val ∧ lower.val ≤ (2 : ℤ) ^ 69 := by
        rw [lowerValue]
        exact ⟨le_max_left _ _, max_le (by decide) (abs_le.mp dualBound).2⟩
      have factorFits : (factor.val : ℤ) ≤ IScalar.max .I128 := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I128 factor factorFits as ⟨wideFactor, wideFactorValue⟩
      have factorBounds : 0 ≤ wideFactor.val ∧ wideFactor.val ≤ (2 : ℤ) ^ 16 := by
        rw [wideFactorValue]
        constructor <;> scalar_tac
      simp only [lift, bind_tc_ok, relativeScale]
      step as ⟨squareScale, squareScaleValue⟩
      have scaleBounds : 0 ≤ squareScale.val ∧ squareScale.val ≤ (2 : ℤ) ^ 16 := by
        rw [squareScaleValue]
        decide
      have leftBounds := productBounds ⟨mismatchNonneg, mismatchBound⟩ scaleBounds
      step as ⟨left, leftValue⟩
      have squareFactorBounds := productBounds factorBounds factorBounds
      step as ⟨squareFactor, squareFactorValue⟩
      rw [← squareFactorValue] at squareFactorBounds
      have rightBounds := productBounds squareFactorBounds lowerBounds
      step as ⟨right, rightValue⟩
      have threshold : right < left ↔
          (factor.val : ℤ) ^ 2 * max 0 (dualNumerator request.target request.candidate amplitude.val)
            < mismatchNumerator request.target request.candidate * 256 ^ 2 := by
        simp only [IScalar.lt_equiv, leftValue, rightValue, squareFactorValue, lowerValue,
          squareScaleValue, wideFactorValue, mismatchValue, dualValue, pow_two]
      by_cases exceeds : right < left
      · simp only [if_pos exceeds, WP.spec_ok, RefusalMatches, hBudget]
        exact ⟨hAdmitted, threshold.mp exceeds⟩
      · have hBudgetPasses : BudgetPasses request := by
          simpa only [BudgetPasses, hBudget] using le_of_not_gt (mt threshold.mpr exceeds)
        simp only [if_neg exceeds, WP.spec_ok, true_and]
        exact ⟨numeratorValue, hAdmitted, hBudgetPasses⟩
    | Witnessed factor witness =>
      step with witness_score_spec as ⟨score, scoreValue, scoreBound⟩
      step with clamp_spec as ⟨lower, lowerValue⟩
      have lowerBounds : 0 ≤ lower.val ∧ lower.val ≤ (2 : ℤ) ^ 82 := by
        rw [lowerValue]
        exact ⟨le_max_left _ _, max_le (by decide) (abs_le.mp scoreBound).2⟩
      have factorFits : (factor.val : ℤ) ≤ IScalar.max .I128 := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I128 factor factorFits as ⟨wideFactor, wideFactorValue⟩
      have factorBounds : 0 ≤ wideFactor.val ∧ wideFactor.val ≤ (2 : ℤ) ^ 16 := by
        rw [wideFactorValue]
        constructor <;> scalar_tac
      simp only [lift, bind_tc_ok, relativeScale]
      step as ⟨partialScale, partialScaleValue⟩
      step as ⟨scoreScale, scoreScaleValue⟩
      have scaleBounds : 0 ≤ scoreScale.val ∧ scoreScale.val ≤ (2 : ℤ) ^ 20 := by
        rw [scoreScaleValue, partialScaleValue]
        decide
      have leftBounds := productBounds ⟨mismatchNonneg, mismatchBound⟩ scaleBounds
      step as ⟨left, leftValue⟩
      have squareFactorBounds := productBounds factorBounds factorBounds
      step as ⟨squareFactor, squareFactorValue⟩
      rw [← squareFactorValue] at squareFactorBounds
      have rightBounds := productBounds squareFactorBounds lowerBounds
      step as ⟨right, rightValue⟩
      have threshold : right < left ↔
          (factor.val : ℤ) ^ 2 * max 0 (scoreNumerator request.target request.candidate witness)
            < mismatchNumerator request.target request.candidate * (15 * 256 ^ 2) := by
        simp only [IScalar.lt_equiv, leftValue, rightValue, squareFactorValue, lowerValue,
          scoreScaleValue, partialScaleValue, wideFactorValue, mismatchValue, scoreValue, pow_two]
        constructor <;> intro h <;> linarith
      by_cases exceeds : right < left
      · simp only [if_pos exceeds, WP.spec_ok, RefusalMatches, hBudget]
        exact ⟨hAdmitted, threshold.mp exceeds⟩
      · have hBudgetPasses : BudgetPasses request := by
          simpa only [BudgetPasses, hBudget] using le_of_not_gt (mt threshold.mpr exceeds)
        simp only [if_neg exceeds, WP.spec_ok, true_and]
        exact ⟨numeratorValue, hAdmitted, hBudgetPasses⟩

private theorem refusal_unique (request : leaf.Rt0RepairRequest) (a b : leaf.Rt0RepairRefusal) :
    RefusalMatches request a → RefusalMatches request b → a = b := by
  cases a <;> cases b
  all_goals first | rfl | cases h : request.budget <;> simp [RefusalMatches, h] <;> tauto

private theorem no_refusal_of_passes {request : leaf.Rt0RepairRequest}
    (admitted : AdmitsWords request.data request.candidate) (fits : BudgetPasses request)
    (reason : leaf.Rt0RepairRefusal) : ¬ RefusalMatches request reason := by
  cases reason <;> cases h : request.budget <;>
    simp [RefusalMatches, BudgetPasses, h, admitted] at fits ⊢ <;> omega

/-- A refusal occurs exactly when its corresponding admission or budget
condition holds. -/
theorem verify_refusal_iff (request : leaf.Rt0RepairRequest) (reason : leaf.Rt0RepairRefusal) :
    leaf.verify_rt0_repair request = .ok (.Err reason) ↔ RefusalMatches request reason := by
  obtain ⟨result, returned, spec⟩ := WP.spec_imp_exists (verify_spec request)
  rw [returned]
  cases result with
  | Ok cert =>
    simp only [Result.ok.injEq, reduceCtorEq, false_iff]
    obtain ⟨_, _, admitted, fits⟩ := spec
    exact no_refusal_of_passes admitted fits reason
  | Err actual =>
    simp only [Result.ok.injEq, core.result.Result.Err.injEq]
    constructor
    · rintro rfl
      exact spec
    · exact refusal_unique request actual reason spec

/-- A certificate is returned exactly when the candidate is admitted and its
requested budget comparison passes. -/
theorem verify_accepts_iff (request : leaf.Rt0RepairRequest) :
    (∃ cert, leaf.verify_rt0_repair request = .ok (.Ok cert)) ↔
      AdmitsWords request.data request.candidate ∧ BudgetPasses request := by
  obtain ⟨result, returned, spec⟩ := WP.spec_imp_exists (verify_spec request)
  rw [returned]
  cases result with
  | Ok cert =>
    obtain ⟨_, _, admitted, fits⟩ := spec
    exact ⟨fun _ => ⟨admitted, fits⟩, fun _ => ⟨cert, rfl⟩⟩
  | Err reason =>
    simp only [Result.ok.injEq, reduceCtorEq, exists_false, false_iff]
    rintro ⟨admitted, fits⟩
    exact no_refusal_of_passes admitted fits reason spec

end Navier.HangingFaceFluxSource.RT0Repair
