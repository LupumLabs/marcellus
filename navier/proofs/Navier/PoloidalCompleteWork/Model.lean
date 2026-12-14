import Navier.PoloidalCompleteWork.Meaning

/-! Input-model algebra and its accepted physical moment interpretation.
No emitted-function correctness assumption is introduced here. -/
namespace Navier.PoloidalCompleteWork.Model
open Meaning Navier.Semantics
open Set MeasureTheory
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
noncomputable section

theorem common_positive (input : Input) (valid : ValidInput input) :
    0<commonDenominator input := by
  exact Finset.prod_pos (fun i _ => valid.initial_den_positive i)

theorem common_split (input : Input) (i : Fin 4) :
    (commonDenominator input:ℤ)=
      ((initialWords input i).denominator.val:ℤ)*
        ∏ j ∈ Finset.univ.erase i,((initialWords input j).denominator.val:ℤ) := by
  unfold commonDenominator
  push_cast
  exact (Finset.mul_prod_erase Finset.univ (fun j : Fin 4 => ((initialWords input j).denominator.val:ℤ))
    (Finset.mem_univ i)).symm

theorem initial_scaled (input : Input) (valid : ValidInput input) (i : Fin 4) :
    (scaledInitial input i:ℝ)/(commonDenominator input:ℝ)=initial input i := by
  have denominator : ((initialWords input i).denominator.val:ℝ)≠0 :=
    ne_of_gt (by exact_mod_cast valid.initial_den_positive i)
  have common : (commonDenominator input:ℝ)≠0 := ne_of_gt (by exact_mod_cast common_positive input valid)
  have split := congrArg (fun z : ℤ => (z:ℝ)) (common_split input i)
  push_cast at split
  unfold scaledInitial initial signedRatioValue
  push_cast
  apply (div_eq_div_iff common denominator).mpr
  rw [split]
  ring

theorem rate_den_positive (input : Input) (valid : ValidInput input) : 0<rateDenominator input := by
  have common := common_positive input valid
  unfold rateDenominator
  positivity
theorem affine_den_positive (input : Input) (valid : ValidInput input) : 0<affineDenominator input :=
  Nat.mul_pos (rate_den_positive input valid) valid.duration_den_positive
theorem tensor_den_positive (input : Input) (valid : ValidInput input) : 0<tensorDenominator input := by
  unfold tensorDenominator
  exact Nat.mul_pos (Nat.mul_pos (by decide) (rate_den_positive input valid))
    (Nat.pow_pos (affine_den_positive input valid))

theorem rate_fraction (input : Input) (valid : ValidInput input) (i : Fin 4) :
    (rateNumerator input i:ℝ)/(rateDenominator input:ℝ)=
      FreeSurfacePoloidalTriadAlgebra.rate (initial input) i := by
  have common : (commonDenominator input:ℝ)≠0 := ne_of_gt (by exact_mod_cast common_positive input valid)
  have a : initial input=fun k => (scaledInitial input k:ℝ)/(commonDenominator input:ℝ) := by
    funext k
    exact (initial_scaled input valid k).symm
  rw [a]
  fin_cases i <;> simp [rateNumerator,rateDenominator,FreeSurfacePoloidalTriadAlgebra.rate]
  all_goals field_simp
  all_goals ring

theorem affine_as_producer (input : Input) :
    (fun i t => (affineNumerator input i t:ℝ))=
      FreeSurfacePoloidalTriadTensorLayout.producerAffine
        (fun i => (scaledInitial input i:ℝ)) (fun i => (rateNumerator input i:ℝ))
        (commonDenominator input) input.duration.numerator.val input.duration.denominator.val := by
  funext i t
  fin_cases t <;> simp [affineNumerator,FreeSurfacePoloidalTriadTensorLayout.producerAffine]

theorem rate_den_model (input : Input) :
    FreeSurfacePoloidalTriadTensorLayout.rateDenominator (commonDenominator input)=
      (rateDenominator input:ℝ) := by
  simp [FreeSurfacePoloidalTriadTensorLayout.rateDenominator,rateDenominator]

theorem affine_den_model (input : Input) :
    FreeSurfacePoloidalTriadTensorLayout.affineDenominator
      (commonDenominator input) input.duration.denominator.val=(affineDenominator input:ℝ) := by
  simp [FreeSurfacePoloidalTriadTensorLayout.affineDenominator,rate_den_model,affineDenominator]

theorem tensor_den_model (input : Input) :
    FreeSurfacePoloidalTriadTensorCoefficients.tensorDenominator
      (rateDenominator input) (affineDenominator input)=(tensorDenominator input:ℝ) := by
  simp [FreeSurfacePoloidalTriadTensorCoefficients.tensorDenominator,tensorDenominator]

theorem model_budget_physical (input : Input) (valid : ValidInput input) :
    modelBudget input=∫ t in Icc (ratioValue input.start_time)
      (ratioValue input.start_time+ratioValue input.duration),physicalMajorant input t := by
  have hM : (commonDenominator input:ℝ)≠0 := ne_of_gt (by exact_mod_cast common_positive input valid)
  have hd : input.duration.denominator.val≠0 := Nat.ne_of_gt valid.duration_den_positive
  have source := FreeSurfacePoloidalTriadTensorLayout.producer_layout_budget
    (fun i => (scaledInitial input i:ℝ)) (fun i => (rateNumerator input i:ℝ))
    (commonDenominator input) (ratioValue input.start_time)
    input.duration.numerator.val input.duration.denominator.val hM hd
  have a : (fun i => (scaledInitial input i:ℝ)/(commonDenominator input:ℝ))=initial input := by
    funext i
    exact initial_scaled input valid i
  have b : FreeSurfacePoloidalTriadTensorCoefficients.temporal
      (fun i => (rateNumerator input i:ℝ)) (FreeSurfacePoloidalTriadTensorLayout.rateDenominator (commonDenominator input))=
      FreeSurfacePoloidalTriadAlgebra.rate (initial input) := by
    rw [rate_den_model]
    funext i
    exact rate_fraction input valid i
  rw [a,b,rate_den_model,affine_den_model,←affine_as_producer,tensor_den_model] at source
  exact source.symm

theorem duration_positive_real (input : Input) (valid : ValidInput input) : 0<ratioValue input.duration :=
  div_pos (by exact_mod_cast valid.duration_positive) (by exact_mod_cast valid.duration_den_positive)

theorem endpoint_history (input : Input) :
    physicalHistory input (ratioValue input.start_time+ratioValue input.duration)=
      initial input+ratioValue input.duration • FreeSurfacePoloidalTriadAlgebra.rate (initial input) := by
  simp [physicalHistory]

theorem physical_work_bound (input : Input) (t : ℝ) (w : FreeSurfaceWeakPeriodic.WeakField)
    (compatible : w∈FreeSurfaceWeakIntrinsicTrace.CompatibleWeakFields) :
    (FreeSurfacePoloidalTriadWeak.action (physicalHistory input t)
      (FreeSurfacePoloidalTriadAlgebra.rate (initial input)) w)^2≤
      physicalMajorant input t*FreeSurfacePairedWork.dissipation w :=
  FreeSurfacePoloidalTriadUpper.all_test_work_bound _ _ w compatible

end
end Navier.PoloidalCompleteWork.Model
