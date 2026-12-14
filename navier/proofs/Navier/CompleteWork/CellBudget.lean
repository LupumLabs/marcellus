import Navier.CompleteWork.TensorMomentLeaves
import Navier.CompleteWork.InputRateBounds
import Navier.CompleteWork.BudgetLeaves

/-! Raw immutable-input specialization of the complete-moment chain and its
inline budget integers. Validation/absolute-clock refusal and whole-checker
assembly remain separate. No physical test class occurs in this scalar layer. -/
namespace Navier.CompleteWork.CellBudget

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
noncomputable section

def coefficients (input : free_surface.complete_work.TriadCellInput) : FreeSurfaceTriadScaling.Coeff :=
  InitialLeaves.scaledNumerator input

def common (input : free_surface.complete_work.TriadCellInput) : ℕ := InitialLeaves.commonDenominator input

def rateDen (input : free_surface.complete_work.TriadCellInput) : ℕ := FreeSurfaceTriadScaling.rateDen (common input)

def affineDen (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  FreeSurfaceTriadScaling.affineDen (common input) input.duration.denominator.val

def tensorDen (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  FreeSurfaceTriadScaling.tensorDen (common input) input.duration.denominator.val

def moment (input : free_surface.complete_work.TriadCellInput) : ℤ :=
  FreeSurfaceTriadScaling.completeMomentNum (coefficients input) (common input)
    input.duration.numerator.val input.duration.denominator.val

def numerator (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  (moment input).natAbs*input.duration.numerator.val

def denominator (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  (tensorDen input*tensorDen input*input.duration.denominator.val)*604800

def canonicalDenominator (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  if numerator input=0 then 1 else denominator input

theorem raw_complete_moment_encoded (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.complete_moment
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput
        (coefficients input) (common input) input.duration.numerator.val input.duration.denominator.val k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum (coefficients input) (common input)))
      (encodeNat (rateDen input)) (encodeNat (affineDen input))=ok (.Ok (encodeSigned (moment input))) := by
  exact TensorMomentLeaves.complete_moment_encoded (coefficients input) (common input)
    input.duration.numerator.val input.duration.denominator.val
    (fun k t => InputRateBounds.raw_affine_lt_pow457 input t.castSucc k)
    (InputRateBounds.raw_rate_lt_pow393 input) (InputRateBounds.commonDenominator_lt_pow192 input)
    input.duration.denominator.hmax

theorem raw_moment_natAbs_lt_pow3712 (input : free_surface.complete_work.TriadCellInput) :
    (moment input).natAbs<2^3712 := by
  have phases := TensorMomentLeaves.tensor_polynomials_bounded (coefficients input) (common input)
    input.duration.numerator.val input.duration.denominator.val
    (fun k t => InputRateBounds.raw_affine_lt_pow457 input t.castSucc k)
    (InputRateBounds.raw_rate_lt_pow393 input) (InputRateBounds.commonDenominator_lt_pow192 input)
    input.duration.denominator.hmax
  have bound := TensorMomentIndex.completePrefix_natAbs_le (coefficients input) (common input)
    input.duration.numerator.val input.duration.denominator.val TensorUniversalBounds.tensorCoefficientBound 6 phases
  rw [TensorMomentIndex.completePrefix_complete] at bound
  exact lt_of_le_of_lt bound TensorUniversalBounds.complete_moment_lt_pow3712

theorem raw_moment_nonnegative (input : free_surface.complete_work.TriadCellInput) : 0≤moment input :=
  FreeSurfaceTriadScaling.completeMomentNum_nonneg (coefficients input) (common input)
    input.duration.numerator.val input.duration.denominator.val

theorem raw_rateDen_lt_pow389 (input : free_surface.complete_work.TriadCellInput) : rateDen input<2^389 :=
  TensorUniversalBounds.rateDen_lt_pow389 (common input) (InputRateBounds.commonDenominator_lt_pow192 input)

theorem raw_affineDen_lt_pow453 (input : free_surface.complete_work.TriadCellInput) : affineDen input<2^453 :=
  TensorUniversalBounds.affineDen_lt_pow453 (common input) input.duration.denominator.val
    (InputRateBounds.commonDenominator_lt_pow192 input) input.duration.denominator.hmax

theorem raw_tensorDen_lt_pow1300 (input : free_surface.complete_work.TriadCellInput) : tensorDen input<2^1300 :=
  TensorUniversalBounds.tensorDen_lt_pow1300 (common input) input.duration.denominator.val
    (InputRateBounds.commonDenominator_lt_pow192 input) input.duration.denominator.hmax

theorem raw_numerator_lt_pow3776 (input : free_surface.complete_work.TriadCellInput) : numerator input<2^3776 :=
  TensorUniversalBounds.budget_numerator_lt_pow3776 (moment input).natAbs input.duration.numerator.val
    (raw_moment_natAbs_lt_pow3712 input) input.duration.numerator.hmax

theorem raw_denominator_lt_pow2684 (input : free_surface.complete_work.TriadCellInput) : denominator input<2^2684 :=
  TensorUniversalBounds.budget_denominator_lt_pow2684 (tensorDen input) input.duration.denominator.val
    (raw_tensorDen_lt_pow1300 input) input.duration.denominator.hmax

theorem raw_tolerance_left_lt_pow3840 (input : free_surface.complete_work.TriadCellInput) :
    numerator input*input.work_tolerance.denominator.val<2^3840 :=
  TensorUniversalBounds.tolerance_left_lt_pow3840 (numerator input) input.work_tolerance.denominator.val
    (raw_numerator_lt_pow3776 input) input.work_tolerance.denominator.hmax

theorem raw_tolerance_right_lt_pow2748 (input : free_surface.complete_work.TriadCellInput) :
    denominator input*input.work_tolerance.numerator.val<2^2748 :=
  TensorUniversalBounds.tolerance_right_lt_pow2748 (denominator input) input.work_tolerance.numerator.val
    (raw_denominator_lt_pow2684 input) input.work_tolerance.numerator.hmax

theorem denominator_positive (input : free_surface.complete_work.TriadCellInput)
    (common_positive : 0<common input) (duration_positive : 0 < input.duration.denominator.val) :
    0<denominator input := by
  have positive := FreeSurfaceTriadScaling.tensorDen_pos (common input) input.duration.denominator.val common_positive duration_positive
  unfold denominator tensorDen
  positivity

theorem canonical_denominator_positive (input : free_surface.complete_work.TriadCellInput)
    (common_positive : 0<common input) (duration_positive : 0 < input.duration.denominator.val) :
    0<canonicalDenominator input :=
  BudgetLeaves.canonical_denominator_positive _ _ (denominator_positive input common_positive duration_positive)

theorem canonical_budget_eq_rationalBudget (input : free_surface.complete_work.TriadCellInput) :
    (numerator input:ℚ)/(canonicalDenominator input:ℚ)=
      FreeSurfaceTriadScaling.rationalBudget (coefficients input) (common input)
        input.duration.numerator.val input.duration.denominator.val := by
  unfold canonicalDenominator
  rw [BudgetLeaves.canonical_ratio]
  have moment_cast : ((moment input).natAbs:ℚ)=(moment input:ℚ) := by
    have same := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (raw_moment_nonnegative input))
    simpa only [Int.cast_natCast] using same
  simp only [numerator,denominator,FreeSurfaceTriadScaling.rationalBudget,Nat.cast_mul,Nat.cast_ofNat,moment_cast]
  change (moment input:ℚ)*(input.duration.numerator.val:ℚ)/
      ((tensorDen input:ℚ)*(tensorDen input:ℚ)*(input.duration.denominator.val:ℚ)*604800)=
    (input.duration.numerator.val:ℚ)*(moment input:ℚ)/
      (4*(input.duration.denominator.val:ℚ)*(tensorDen input:ℚ)^2*151200)
  ring

private theorem u64_multiply_exact (x y expected : Std.U64)
    (bounded : x.val*y.val≤U64.max) (value : expected.val=x.val*y.val) :
    (x*y : Result Std.U64)=ok expected := by
  obtain ⟨actual,called,actual_value⟩ := spec_imp_exists (U64.mul_spec (x:=x) (y:=y) bounded)
  have same : actual=expected := UScalar.eq_of_val_eq (actual_value.trans value.symm)
  simpa only [same] using called

theorem moment_factor_checked :
    (4#u64*free_surface.complete_work.MOMENT_LCM : Result Std.U64)=ok 604800#u64 := by
  exact u64_multiply_exact 4#u64 free_surface.complete_work.MOMENT_LCM 604800#u64
    (by unfold free_surface.complete_work.MOMENT_LCM; scalar_tac) (by unfold free_surface.complete_work.MOMENT_LCM; rfl)

end
end Navier.CompleteWork.CellBudget
