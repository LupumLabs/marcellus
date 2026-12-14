import Navier.HangingFaceFluxSource.RT0Repair.Kernel
import Navier.HangingFaceFluxSource.RT0Repair.Model

/-! End-to-end physical soundness of the captured Rust RT₀ verifier. -/

open Aeneas Aeneas.Std Result
open Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.RectangularSweep

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource
open FiniteComparison (dualLower minimumError)
open OldOptimum (Faces)
open RT0BudgetGeometry (CoordinateAdmits)
open RT0Schedule (PhysicalAdmits)
open RT0Weak (WeakFeasible weakKernel)

noncomputable section

private theorem decoded_net (f : leaf.Rt0Faces) :
    (decodeFaces f).net = (netWord f : ℝ) / wordScale := by
  unfold Faces.net decodeFaces decodeWord netWord
  push_cast
  ring

private theorem wordScale_ne : wordScale ≠ 0 := by norm_num

private theorem word_eq_iff (x y : ℤ) :
    (x : ℝ) / wordScale = (y : ℝ) / wordScale ↔ x = y := by
  rw [div_left_inj' wordScale_ne, Int.cast_inj]

private theorem fine_balance (x y : ℤ) :
    (x : ℝ) / wordScale = (y : ℝ) / wordScale / 2 ↔ 2 * x = y := by
  rw [div_div, div_eq_div_iff wordScale_ne (mul_ne_zero wordScale_ne (by norm_num)),
    show (x : ℝ) * (wordScale * 2) = (2 * x) * wordScale by ring,
    mul_left_inj' wordScale_ne]
  exact_mod_cast Iff.rfl

theorem coordinates_iff (d : leaf.Rt0PatchData) (c : leaf.Rt0Patch) :
    AdmitsWords d c ↔ CoordinateAdmits (decodeData d) (decodePatch c) := by
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  constructor <;>
    rintro ⟨hC, hLL, hLR, hUR, hUL, hw, hs, hn, he₀, he₁, hs₀, hs₁, hn₀, hn₁,
      hh₀, hh₁, hx₀, hx₁, hy₀, hy₁⟩ <;>
    constructor <;>
    simp only [decodePatch, decodeData, decoded_net, if_true, if_neg h1] at * <;>
    simp only [decodeFaces, decodeWord, word_eq_iff, fine_balance] at * <;> assumption

/-- The verifier checks the exact physical source and normal data. -/
theorem admission_iff (d : leaf.Rt0PatchData) (c : leaf.Rt0Patch) :
    AdmitsWords d c ↔ PhysicalAdmits (decodeData d) (decodePatch c) :=
  (coordinates_iff d c).trans (RT0BudgetGeometry.coordinateAdmits_iff_physicalAdmits _ _)

private theorem absolute_test_iff (q c : leaf.Rt0Patch) (cap : U128) :
    mismatchNumerator q c ≤ (cap.val : ℤ) ↔
      ‖patchField q - patchField c‖ ^ 2 ≤ (cap.val : ℝ) / squaredDenominator := by
  rw [mismatch_eq, div_le_div_iff_of_pos_right squaredDenominator_pos]
  exact_mod_cast Iff.rfl

private theorem clip_div (a : ℤ) :
    max 0 ((a : ℝ) / squaredDenominator) = ((max 0 a : ℤ) : ℝ) / squaredDenominator := by
  by_cases nonneg : 0 ≤ a
  · rw [max_eq_right nonneg, max_eq_right
      (div_nonneg (by exact_mod_cast nonneg) squaredDenominator_pos.le)]
  · have nonpos := (lt_of_not_ge nonneg).le
    rw [max_eq_left nonpos, max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos) squaredDenominator_pos.le)]
    simp

private theorem relative_test_iff (q c : leaf.Rt0Patch) (f : U16) (a : I32) :
    mismatchNumerator q c * 256 ^ 2 ≤ (f.val : ℤ) ^ 2 * max 0 (dualNumerator q c a.val) ↔
      ‖patchField q - patchField c‖ ^ 2 ≤ decodeFactor f ^ 2 *
        max 0 (dualLower (patchField q - patchField c) (witness a)) := by
  have hscale : (leaf.RT0_FACTOR_SCALE.val : ℝ) = 256 := by
    norm_num [leaf.RT0_FACTOR_SCALE]
  rw [mismatch_eq, dual_eq, decodeFactor, hscale, clip_div, ← mul_div_assoc,
    div_le_div_iff_of_pos_right squaredDenominator_pos, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < (256 : ℝ) ^ 2)]
  exact_mod_cast Iff.rfl

private theorem meets_budget {r : leaf.Rt0RepairRequest}
    (admitted : WeakFeasible (decodeData r.data) (patchField r.candidate))
    (fits : BudgetPasses r) : MeetsBudget r := by
  cases budget : r.budget with
  | Absolute cap =>
    rw [MeetsBudget, budget]
    exact (absolute_test_iff r.target r.candidate cap).mp
      (by simpa only [BudgetPasses, budget] using fits)
  | Relative f a =>
    rw [MeetsBudget, budget]
    intro v hv
    have score := (relative_test_iff r.target r.candidate f a).mp
      (by simpa only [BudgetPasses, budget] using fits)
    have test := RT0BudgetWitness.smul_field_mem_orthogonal (decodeWord a)
    have lower := max_le
      (sq_nonneg (minimumError weakKernel (patchField r.candidate) (patchField r.target)))
      (FiniteComparison.dualLower_le_minimumError_sq weakKernel test)
    have factor_nonneg : 0 ≤ decodeFactor f := by
      unfold decodeFactor
      positivity
    have bound : ‖patchField r.target - patchField r.candidate‖ ≤
        decodeFactor f * minimumError weakKernel (patchField r.candidate) (patchField r.target) := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg factor_nonneg (norm_nonneg _))).mp
      rw [mul_pow]
      exact score.trans (mul_le_mul_of_nonneg_left lower (sq_nonneg _))
    exact bound.trans (mul_le_mul_of_nonneg_left
      (FiniteComparison.minimumError_le weakKernel ((weak_affine admitted v).mp hv)) factor_nonneg)
  | Witnessed f w =>
    rw [MeetsBudget, budget]
    have pass : mismatchNumerator r.target r.candidate * (15 * 256 ^ 2) ≤
        (f.val : ℤ) ^ 2 * max 0 (scoreNumerator r.target r.candidate w) := by
      simpa only [BudgetPasses, budget] using fits
    have hscale : (leaf.RT0_FACTOR_SCALE.val : ℝ) = 256 := by
      norm_num [leaf.RT0_FACTOR_SCALE]
    have physical := RT0WeakWitness.witness_relative_budget_words admitted wordScale_ne
      (westDifference r.target r.candidate) (eastDifference r.target r.candidate)
      (southDifference r.target r.candidate) (northDifference r.target r.candidate) (nodeWords w)
      (mismatchNumerator r.target r.candidate) f.val (patch_difference r.target r.candidate)
      (by rw [mismatch_eq]; rfl) (by unfold scoreNumerator at pass; linarith only [pass])
    intro v hv
    rw [decodeFactor, hscale]
    exact physical.2 v hv

/-- Acceptance binds the returned certificate to the entire request, physical admission,
exact squared mismatch, and the budget for the prescribed weak affine problem. -/
theorem verify_physical_spec (r : leaf.Rt0RepairRequest) :
    leaf.verify_rt0_repair r ⦃ result =>
      match result with
      | .Ok cert =>
          cert.request = r ∧ PhysicalAdmits (decodeData r.data) (decodePatch r.candidate) ∧
          WeakFeasible (decodeData r.data) (patchField r.candidate) ∧
          (cert.squared_mismatch_numerator.val : ℝ) / squaredDenominator =
            ‖patchField r.target - patchField r.candidate‖ ^ 2 ∧ MeetsBudget r
      | .Err reason => RefusalMatches r reason ⦄ := by
  apply WP.spec_mono (verify_spec r)
  intro outcome spec
  cases outcome with
  | Err _ => exact spec
  | Ok cert =>
    obtain ⟨same, numerator, words, fits⟩ := spec
    have admitted := RT0BudgetGeometry.coordinateAdmits_weakFeasible ((coordinates_iff _ _).mp words)
    refine ⟨same, (admission_iff _ _).mp words, admitted, ?_, meets_budget admitted fits⟩
    rw [mismatch_eq]
    congr 1
    exact_mod_cast numerator

/-- Absolute verification is exact, including when the norm meets the cap. -/
theorem verify_absolute_iff (r : leaf.Rt0RepairRequest) (cap : U128)
    (budget : r.budget = .Absolute cap) :
    (∃ cert, leaf.verify_rt0_repair r = .ok (.Ok cert)) ↔
      PhysicalAdmits (decodeData r.data) (decodePatch r.candidate) ∧ MeetsBudget r := by
  rw [verify_accepts_iff, admission_iff]
  simp only [BudgetPasses, MeetsBudget, budget, absolute_test_iff]

end
end Navier.HangingFaceFluxSource.RT0Repair
