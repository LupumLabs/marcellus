import Navier.FreeSurfaceResponse.ResidualTensor

/-! Complete two-phase Gram identities in the existing phase inner products.
Each scalar tensor Gram retains all temporal and spatial cross terms. These
identities give no physical interpretation to a producer's stored arrays. -/

namespace Navier.FreeSurfaceResponse.ResidualPhaseGram

open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfacePolynomialDenotation ResidualPath ResidualMoments
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The existing `WithLp` metric sums the two scalar phase Grams. -/
theorem phase_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Fin 2 → Fin 3 → E) :
    gram (fun time => (WithLp.toLp 2 (fun phase => c phase time) : PiLp 2 (fun _ : Fin 2 => E))) =
      ∑ phase, gram (c phase) := by
  simp only [gram, PiLp.inner_apply, Fin.sum_univ_two, add_div, Finset.sum_add_distrib]

theorem phase_gram_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Fin 2 → Fin 3 → E) :
    gram (fun time => (WithLp.toLp 2 (fun phase => c phase time) : PiLp 2 (fun _ : Fin 2 => E))) =
      gram (c 0) + gram (c 1) := by
  rw [phase_gram, Fin.sum_univ_two]

def phaseL2Coefficients {n : ℕ} (c : Fin 2 → Fin 3 → Fin n → ℚ) : Fin 3 → PhaseL2 :=
  fun time => WithLp.toLp 2 (fun phase => rational (spatial (c phase time)))

theorem scalarL2_tensor_gram {n : ℕ} (c : Fin 3 → Fin n → ℚ) :
    gram (fun time => rational (spatial (c time))) = (tensorGram c : ℝ) := by
  have identity := spatial_path_integral c
  rw [norm_square_integral] at identity
  exact identity

/-- No spatial-width bound is needed for the pure rational polynomial identity. -/
theorem phaseL2_tensor_gram {n : ℕ} (c : Fin 2 → Fin 3 → Fin n → ℚ) :
    gram (phaseL2Coefficients c) = ∑ phase, (tensorGram (c phase) : ℝ) := by
  unfold phaseL2Coefficients
  rw [phase_gram]
  exact Finset.sum_congr rfl (fun phase _ => scalarL2_tensor_gram (c phase))

theorem phaseL2_tensor_gram_pair {n : ℕ} (c : Fin 2 → Fin 3 → Fin n → ℚ) :
    gram (phaseL2Coefficients c) = ((tensorGram (c 0) + tensorGram (c 1) : ℚ) : ℝ) := by
  rw [phaseL2_tensor_gram, Fin.sum_univ_two, Rat.cast_add]

theorem phaseL2_divisor {n : ℕ} (c : Fin 2 → Fin 3 → Fin n → ℚ) (d : ℚ) :
    gram (phaseL2Coefficients (fun phase time power => c phase time power / d)) =
      gram (phaseL2Coefficients c) / (d : ℝ)^2 := by
  rw [phaseL2_tensor_gram_pair, phaseL2_tensor_gram_pair,
    ResidualTensor.tensorGram_divisor, ResidualTensor.tensorGram_divisor]
  push_cast
  ring

/-- The fixed integer moment scale is exact for every spatial width at most
twelve. Division is algebraic even at zero; physical positivity is separate. -/
theorem phaseL2_integerMoment_scaled {n : ℕ} (size : n ≤ 12)
    (c : Fin 2 → Fin 3 → Fin n → ℤ) (d : ℚ) :
    gram (phaseL2Coefficients (fun phase time power => (c phase time power : ℚ) / d)) =
      (((ResidualTensor.integerMoment (c 0) + ResidualTensor.integerMoment (c 1) : ℤ) : ℚ) /
        ((ResidualScaling.momentScale : ℚ) * d^2) : ℝ) := by
  rw [phaseL2_tensor_gram_pair, ResidualTensor.integerMoment_scaled_meaning size (c 0) d,
    ResidualTensor.integerMoment_scaled_meaning size (c 1) d]
  push_cast
  ring

def phaseVectorCoefficients (c : Fin 2 → Fin 3 → ℚ) : Fin 3 → PhaseVector :=
  fun time => WithLp.toLp 2 (fun phase => (c phase time : ℝ))

/-- A scalar kinematic coefficient is the single constant spatial slot. Its
Gram still contains every temporal cross term. -/
theorem scalar_tensor_gram (c : Fin 3 → ℚ) :
    gram (fun time => (c time : ℝ)) =
      (tensorGram (fun time (_ : Fin 1) => c time) : ℝ) := by
  simp only [gram, tensorGram, Fin.sum_univ_one, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Fin.val_zero, Nat.zero_add, Nat.cast_one, mul_one, Real.inner_apply]

theorem phaseVector_tensor_gram (c : Fin 2 → Fin 3 → ℚ) :
    gram (phaseVectorCoefficients c) =
      ∑ phase, (tensorGram (fun time (_ : Fin 1) => c phase time) : ℝ) := by
  unfold phaseVectorCoefficients
  rw [phase_gram]
  exact Finset.sum_congr rfl (fun phase _ => scalar_tensor_gram (c phase))

theorem phaseVector_tensor_gram_pair (c : Fin 2 → Fin 3 → ℚ) :
    gram (phaseVectorCoefficients c) =
      ((tensorGram (fun time (_ : Fin 1) => c 0 time) +
        tensorGram (fun time (_ : Fin 1) => c 1 time) : ℚ) : ℝ) := by
  rw [phaseVector_tensor_gram, Fin.sum_univ_two, Rat.cast_add]

theorem phaseVector_divisor (c : Fin 2 → Fin 3 → ℚ) (d : ℚ) :
    gram (phaseVectorCoefficients (fun phase time => c phase time / d)) =
      gram (phaseVectorCoefficients c) / (d : ℝ)^2 := by
  rw [phaseVector_tensor_gram_pair, phaseVector_tensor_gram_pair,
    ResidualTensor.tensorGram_divisor, ResidualTensor.tensorGram_divisor]
  push_cast
  ring

theorem phaseVector_integerMoment_scaled (c : Fin 2 → Fin 3 → ℤ) (d : ℚ) :
    gram (phaseVectorCoefficients (fun phase time => (c phase time : ℚ) / d)) =
      (((ResidualTensor.integerMoment (fun time (_ : Fin 1) => c 0 time) +
        ResidualTensor.integerMoment (fun time (_ : Fin 1) => c 1 time) : ℤ) : ℚ) /
        ((ResidualScaling.momentScale : ℚ) * d^2) : ℝ) := by
  rw [phaseVector_tensor_gram_pair,
    ResidualTensor.integerMoment_scaled_meaning (by decide : 1 ≤ 12) (fun time (_ : Fin 1) => c 0 time) d,
    ResidualTensor.integerMoment_scaled_meaning (by decide : 1 ≤ 12) (fun time (_ : Fin 1) => c 1 time) d]
  push_cast
  ring

end
end Navier.FreeSurfaceResponse.ResidualPhaseGram
