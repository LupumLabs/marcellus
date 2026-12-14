import Navier.CompleteWork.CellOutput

/-! The inline caller arithmetic on every raw input. These exact source
equations retain validation and absolute-clock checks outside this layer. -/
namespace Navier.CompleteWork.CellSourceLeaves

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
noncomputable section

theorem below_capacity {n k : ℕ} (bound : n<2^k) (exponent : k≤4096) :
    n<Navier.FreeSurface.ResidualArithmetic.capacity := by
  have powers : (2:ℕ)^k≤2^4096 := Nat.pow_le_pow_right (by decide) exponent
  exact lt_of_lt_of_le bound (by simpa only [Navier.FreeSurface.ResidualArithmetic.capacity,
    Navier.SourceProofs.Inventory.radix,←pow_mul] using powers)

theorem product_fits (a b : ℕ) (ha : a<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hab : a*b<Navier.FreeSurface.ResidualArithmetic.capacity) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.product (encodeNat a) (encodeNat b) stage=ok (.Ok (encodeNat (a*b))) := by
  rw [product_encoded a b ha hb stage,naturalResult,if_pos hab]

theorem times_fits (a : ℕ) (word : Std.U64) (ha : a<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hab : a*word.val<Navier.FreeSurface.ResidualArithmetic.capacity) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.times (encodeNat a) word stage=ok (.Ok (encodeNat (a*word.val))) := by
  rw [times_encoded a word ha stage,naturalResult,if_pos hab]

theorem common_square (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.common input))
      (encodeNat (CellBudget.common input)) .EulerRate=
      ok (.Ok (encodeNat (CellBudget.common input*CellBudget.common input))) := by
  have bound := InputRateBounds.commonDenominator_lt_pow192 input
  exact product_fits _ _ (below_capacity bound (by decide)) (below_capacity bound (by decide))
    (below_capacity (TensorUniversalBounds.mul_lt_pow_add _ _ 192 192 bound bound) (by decide)) _

theorem rate_denominator (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.common input*CellBudget.common input)) 20#u64 .EulerRate=
      ok (.Ok (encodeNat (CellBudget.rateDen input))) := by
  have square : CellBudget.common input*CellBudget.common input<2^384 := TensorUniversalBounds.mul_lt_pow_add _ _ 192 192
    (InputRateBounds.commonDenominator_lt_pow192 input) (InputRateBounds.commonDenominator_lt_pow192 input)
  have same : CellBudget.common input*CellBudget.common input*(20#u64 : Std.U64).val=CellBudget.rateDen input := by
    unfold CellBudget.rateDen FreeSurfaceTriadScaling.rateDen
    simp only [show (20#u64 : Std.U64).val=20 from rfl,pow_two]
    ring
  simpa only [same] using times_fits _ 20#u64 (below_capacity square (by decide))
    (by rw [same]; exact below_capacity (CellBudget.raw_rateDen_lt_pow389 input) (by decide)) .EulerRate

theorem affine_denominator (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.rateDen input))
      (encodeNat input.duration.denominator.val) .Endpoint=ok (.Ok (encodeNat (CellBudget.affineDen input))) := by
  exact product_fits _ _ (below_capacity (CellBudget.raw_rateDen_lt_pow389 input) (by decide))
    (Encoded.word_small _) (below_capacity (CellBudget.raw_affineDen_lt_pow453 input) (by decide)) _

theorem affine_square_bound (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.affineDen input*CellBudget.affineDen input<2^906 :=
  TensorUniversalBounds.mul_lt_pow_add _ _ 453 453 (CellBudget.raw_affineDen_lt_pow453 input)
    (CellBudget.raw_affineDen_lt_pow453 input)

theorem tensor_product_bound (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.rateDen input*(CellBudget.affineDen input*CellBudget.affineDen input)<2^1295 :=
  TensorUniversalBounds.mul_lt_pow_add _ _ 389 906 (CellBudget.raw_rateDen_lt_pow389 input) (affine_square_bound input)

theorem affine_square (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.affineDen input))
      (encodeNat (CellBudget.affineDen input)) .Tensor=
      ok (.Ok (encodeNat (CellBudget.affineDen input*CellBudget.affineDen input))) :=
  product_fits _ _ (below_capacity (CellBudget.raw_affineDen_lt_pow453 input) (by decide))
    (below_capacity (CellBudget.raw_affineDen_lt_pow453 input) (by decide))
    (below_capacity (affine_square_bound input) (by decide)) _

theorem tensor_product (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.rateDen input))
      (encodeNat (CellBudget.affineDen input*CellBudget.affineDen input)) .Tensor=
      ok (.Ok (encodeNat (CellBudget.rateDen input*(CellBudget.affineDen input*CellBudget.affineDen input)))) :=
  product_fits _ _ (below_capacity (CellBudget.raw_rateDen_lt_pow389 input) (by decide))
    (below_capacity (affine_square_bound input) (by decide))
    (below_capacity (tensor_product_bound input) (by decide)) _

theorem tensor_denominator (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times
      (encodeNat (CellBudget.rateDen input*(CellBudget.affineDen input*CellBudget.affineDen input))) 24#u64 .Tensor=
      ok (.Ok (encodeNat (CellBudget.tensorDen input))) := by
  have same : CellBudget.rateDen input*(CellBudget.affineDen input*CellBudget.affineDen input)*(24#u64 : Std.U64).val=
      CellBudget.tensorDen input := by
    unfold CellBudget.tensorDen FreeSurfaceTriadScaling.tensorDen
    simp only [CellBudget.rateDen,CellBudget.affineDen,show (24#u64 : Std.U64).val=24 from rfl,pow_two]
    ring
  simpa only [same] using times_fits _ 24#u64 (below_capacity (tensor_product_bound input) (by decide))
    (by rw [same]; exact below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide)) .Tensor

theorem budget_numerator (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.moment input).natAbs) input.duration.numerator .Budget=
      ok (.Ok (encodeNat (CellBudget.numerator input))) :=
  times_fits _ _ (below_capacity (CellBudget.raw_moment_natAbs_lt_pow3712 input) (by decide))
    (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide)) _

theorem tensor_square_bound (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.tensorDen input*CellBudget.tensorDen input<2^2600 :=
  TensorUniversalBounds.mul_lt_pow_add _ _ 1300 1300 (CellBudget.raw_tensorDen_lt_pow1300 input)
    (CellBudget.raw_tensorDen_lt_pow1300 input)

theorem budget_time_bound (input : free_surface.complete_work.TriadCellInput) :
    (CellBudget.tensorDen input*CellBudget.tensorDen input)*input.duration.denominator.val<2^2664 :=
  TensorUniversalBounds.mul_lt_pow_add _ _ 2600 64 (tensor_square_bound input) input.duration.denominator.hmax

theorem tensor_square (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.tensorDen input)) (encodeNat (CellBudget.tensorDen input)) .Budget=
      ok (.Ok (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input))) :=
  product_fits _ _ (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (tensor_square_bound input) (by decide)) _

theorem budget_time (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input)) input.duration.denominator .Budget=
      ok (.Ok (encodeNat ((CellBudget.tensorDen input*CellBudget.tensorDen input)*input.duration.denominator.val))) :=
  times_fits _ _ (below_capacity (tensor_square_bound input) (by decide))
    (below_capacity (budget_time_bound input) (by decide)) _

theorem budget_denominator (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat ((CellBudget.tensorDen input*CellBudget.tensorDen input)*input.duration.denominator.val)) 604800#u64 .Budget=
      ok (.Ok (encodeNat (CellBudget.denominator input))) :=
  times_fits _ _ (below_capacity (budget_time_bound input) (by decide))
    (below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide)) _

theorem tolerance_left_bound (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val<2^3840 :=
  TensorUniversalBounds.tolerance_left_lt_pow3840 _ _ (CellBudget.raw_numerator_lt_pow3776 input)
    (InitialLeaves.normalizedRatio input.work_tolerance).denominator.hmax

theorem tolerance_right_bound (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val<2^2748 :=
  TensorUniversalBounds.tolerance_right_lt_pow2748 _ _ (CellBudget.raw_denominator_lt_pow2684 input)
    (InitialLeaves.normalizedRatio input.work_tolerance).numerator.hmax

theorem tolerance_left (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.numerator input))
      (InitialLeaves.normalizedRatio input.work_tolerance).denominator .Tolerance=
      ok (.Ok (encodeNat (CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val))) :=
  times_fits _ _ (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide))
    (below_capacity (tolerance_left_bound input) (by decide)) _

theorem tolerance_right (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.denominator input))
      (InitialLeaves.normalizedRatio input.work_tolerance).numerator .Tolerance=
      ok (.Ok (encodeNat (CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val))) :=
  times_fits _ _ (below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide))
    (below_capacity (tolerance_right_bound input) (by decide)) _

end
end Navier.CompleteWork.CellSourceLeaves
