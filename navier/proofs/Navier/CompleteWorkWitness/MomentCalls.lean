import Navier.CompleteWorkWitness.RawMoments

/-! Every actual tensor/moment call used by the witness leaves. These equations
hold for every raw candidate and every admitted24-word test, including extrema. -/
namespace Navier.CompleteWorkWitness.MomentCalls
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

def affineArray (input : free_surface.complete_work.TriadCellInput) :=
  Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput
    (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val k))
def rateArray (input : free_surface.complete_work.TriadCellInput) :=
  Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum (CellBudget.coefficients input) (CellBudget.common input))
def nonlinearArray (input : free_surface.complete_work.TriadCellInput) (m : Fin 6) :=
  Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput
    (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val m k))

theorem candidate_call (input : free_surface.complete_work.TriadCellInput) (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.tensor_component (affineArray input) (rateArray input) (nonlinearArray input m)
      (ModeLeaves.wordOfFin 6#usize m)
      (ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).1)
      (ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).2)
      (encodeNat (CellBudget.rateDen input)) (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (MomentLeaves.encodePolynomial (RawMoments.candidate input m c))) :=
  TensorMomentLeaves.tensor_component_scaling_encoded _ _ _ _
    (fun k t => InputRateBounds.raw_affine_lt_pow457 input t.castSucc k)
    (InputRateBounds.raw_rate_lt_pow393 input) (InputRateBounds.commonDenominator_lt_pow192 input)
    input.duration.denominator.hmax m _ _

theorem test_call (test : SourceInput.SourceTest) (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.paired_witness.test_component test (ModeLeaves.wordOfFin 6#usize m)
      (ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).1)
      (ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).2)=
      ok (.Ok (MomentLeaves.encodePolynomial (RawMoments.testTensor test m c))) :=
  SourceTest.component_encoded test m _ _

theorem capacity :
    (2:ℕ)^1840<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    (2:ℕ)^70<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    225*((2:ℕ)^1840*2^1840*151200)<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    225*((2:ℕ)^1840*2^70*151200)<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    225*((2:ℕ)^70*2^70*151200)<Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

theorem square_call (input : free_surface.complete_work.TriadCellInput) (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.TensorPolynomial.square_moment
      (MomentLeaves.encodePolynomial (RawMoments.candidate input m c))=
      ok (.Ok (encodeSigned (Moments.bilinear (RawMoments.candidate input m c) (RawMoments.candidate input m c)))) := by
  rw [Moments.bilinear_self]
  exact MomentLeaves.square_moment_encoded_of_bound _ (2^1840) (RawMoments.candidate_bound input m c)
    capacity.1 capacity.2.2.1

theorem action_call (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest)
    (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.paired_witness.bilinear_moment
      (MomentLeaves.encodePolynomial (RawMoments.candidate input m c))
      (MomentLeaves.encodePolynomial (RawMoments.testTensor test m c))=
      ok (.Ok (encodeSigned (Moments.bilinear (RawMoments.candidate input m c) (RawMoments.testTensor test m c)))) :=
  Bilinear.bilinear_moment_encoded_of_bounds _ _ (2^1840) (2^70) (RawMoments.candidate_bound input m c)
    (RawMoments.test_bound test m c) capacity.1 capacity.2.1 capacity.2.2.2.1

theorem strain_call (test : SourceInput.SourceTest) (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.paired_witness.bilinear_moment
      (MomentLeaves.encodePolynomial (RawMoments.testTensor test m c))
      (MomentLeaves.encodePolynomial (RawMoments.testTensor test m c))=
      ok (.Ok (encodeSigned (Moments.bilinear (RawMoments.testTensor test m c) (RawMoments.testTensor test m c)))) :=
  Bilinear.bilinear_moment_encoded_of_bounds _ _ (2^70) (2^70) (RawMoments.test_bound test m c)
    (RawMoments.test_bound test m c) capacity.2.1 capacity.2.1 capacity.2.2.2.2

theorem convection_call (input : free_surface.complete_work.TriadCellInput) (m : Fin 6) :
    free_surface.complete_work.convection (affineArray input) (ModeLeaves.wordOfFin 6#usize m)=
      ok (.Ok (nonlinearArray input m)) :=
  TensorMomentLeaves.convection_scaling_encoded _ _ _ _
    (fun k t => InputRateBounds.raw_affine_lt_pow457 input t.castSucc k) m

end
end Navier.CompleteWorkWitness.MomentCalls
