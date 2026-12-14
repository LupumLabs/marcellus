import Max.BackwardEuler.BackwardEulerClockReplay
import Max.BackwardEuler.ImplicitEulerLossRelative

/-! # Order-sensitive backward Euler clock heat

The diagonal generator and the projection onto the constant direction have the same
deterministic Euler endpoint in either order for the initial state `(1, -4, 3)`. With
independent unit-rate exponential durations, their second moments distinguish the two orders.
-/

namespace Max.BackwardEulerClock.Controls

open Matrix
open scoped NNReal
open Max.LossRelative (implicitEuler implicitEuler_fixed_of_mem_kernel implicitEuler_solve_iff wordMap)
open Max.RemeshingProjectionPowers (drop)

set_option autoImplicit false
noncomputable section

/-- The generator with diagonal rates `(0, 1, 2)`. -/
def diagonalGenerator : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 2]

/-- The orthogonal projection onto the constant direction in three dimensions. -/
def meanProjection : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

/-- The common initial state. -/
def initialState : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -4, 3]

/-- The deterministic endpoint of both two-step Euler words. -/
def commonEndpoint : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 1]

theorem diagonalGenerator_posSemidef : diagonalGenerator.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem meanProjection_posSemidef : meanProjection.PosSemidef := by
  have rankOne : (Matrix.vecMulVec (fun _ : Fin 3 => (1 : ℝ)) (fun _ => 1)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 3 => (1 : ℝ))
  exact rankOne.smul (by norm_num)

theorem generators_do_not_commute :
    diagonalGenerator * meanProjection ≠ meanProjection * diagonalGenerator := by
  intro eq
  have entry := congrArg (fun L : Matrix (Fin 3) (Fin 3) ℝ => L 0 1) eq
  norm_num [diagonalGenerator, meanProjection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.vecMulVec_apply] at entry

private theorem generator_accretive {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L = diagonalGenerator ∨ L = meanProjection) : (L + Lᵀ).PosSemidef := by
  rcases hL with rfl | rfl
  · exact diagonalGenerator_posSemidef.add diagonalGenerator_posSemidef.transpose
  · exact meanProjection_posSemidef.add meanProjection_posSemidef.transpose

private theorem mean_mulVec_eq_zero {v : Fin 3 → ℝ} (hv : ∑ i, v i = 0) :
    meanProjection *ᵥ v = 0 := by
  simp [meanProjection, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct, hv]

private theorem mean_kills_initial : meanProjection *ᵥ initialState.ofLp = 0 :=
  mean_mulVec_eq_zero (by norm_num [initialState, Fin.sum_univ_three, Matrix.cons_val_two])

private theorem mean_kills_endpoint : meanProjection *ᵥ commonEndpoint.ofLp = 0 :=
  mean_mulVec_eq_zero (by norm_num [commonEndpoint, Fin.sum_univ_three, Matrix.cons_val_two])

private theorem mean_euler_fixed {v : EuclideanSpace ℝ (Fin 3)}
    (hv : meanProjection *ᵥ v.ofLp = 0) : implicitEuler meanProjection 1 v = v := by
  apply implicitEuler_fixed_of_mem_kernel meanProjection_posSemidef
  exact WithLp.ofLp_injective 2 hv

private theorem diagonal_euler : implicitEuler diagonalGenerator 1 initialState = commonEndpoint := by
  symm
  apply (implicitEuler_solve_iff diagonalGenerator_posSemidef 1 _ _).mp
  apply WithLp.ofLp_injective 2
  change (1 + ((1 : ℝ≥0) : ℝ) • diagonalGenerator) *ᵥ commonEndpoint.ofLp = initialState.ofLp
  rw [NNReal.coe_one, one_smul, Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  fin_cases i <;>
    norm_num [diagonalGenerator, initialState, commonEndpoint, Matrix.mulVec_diagonal]

private def initialMoment : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec initialState.ofLp initialState.ofLp

private def diagonalMoment : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 1; -2, 16 / 3, -3; 1, -3, 9 / 5]

private def diagonalMeanMoment : Matrix (Fin 3) (Fin 3) ℝ :=
  !![407 / 405, -1661 / 810, 841 / 810;
     -1661 / 810, 2117 / 405, -1222 / 405;
     841 / 810, -1222 / 405, 758 / 405]

private theorem initialMoment_hermitian : initialMoment.IsHermitian := by
  simpa [initialMoment] using (Matrix.posSemidef_vecMulVec_self_star initialState.ofLp).isHermitian

private theorem diagonalMoment_hermitian : diagonalMoment.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem diagonalMeanMoment_hermitian : diagonalMeanMoment.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem shifted_diagonal_initial : shifted diagonalGenerator diagonalMoment = initialMoment := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shifted, diagonalGenerator, diagonalMoment, initialMoment, initialState,
      Matrix.vecMulVec_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMul_diagonal]

private theorem shifted_mean_initial : shifted meanProjection initialMoment = initialMoment := by
  simp [shifted, initialMoment, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    mean_kills_initial]

private theorem shifted_mean_diagonal :
    shifted meanProjection diagonalMeanMoment = diagonalMoment := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shifted, meanProjection, diagonalMoment, diagonalMeanMoment, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem diagonal_heat : 268 / 15 = initialMoment.trace - diagonalMoment.trace := by
  norm_num [Matrix.trace, initialMoment, initialState, diagonalMoment, Matrix.vecMulVec_apply,
    Fin.sum_univ_three, Matrix.cons_val_two]

private theorem diagonal_mean_replay :
    clockReplay [diagonalGenerator, meanProjection] initialMoment =
      (diagonalMeanMoment, [268 / 15, 4 / 135]) := by
  apply ClockTrace.sound
  · refine .cons diagonalMoment_hermitian shifted_diagonal_initial diagonal_heat ?_
    refine .cons diagonalMeanMoment_hermitian shifted_mean_diagonal ?_ (.nil _)
    norm_num [Matrix.trace, diagonalMoment, diagonalMeanMoment, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    exact generator_accretive hL

private theorem mean_diagonal_replay :
    clockReplay [meanProjection, diagonalGenerator] initialMoment = (diagonalMoment, [0, 268 / 15]) := by
  apply ClockTrace.sound
  · exact .cons initialMoment_hermitian shifted_mean_initial (by simp)
      (.cons diagonalMoment_hermitian shifted_diagonal_initial diagonal_heat (.nil _))
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    exact generator_accretive (or_comm.mp hL)

/-- The two orders have the same Euler endpoint and energy drop. The chronological
heat and the terminal second-moment defect distinguish the orders. -/
theorem order_sensitive_clock_heat :
    let euler := fun L : Matrix (Fin 3) (Fin 3) ℝ => implicitEuler L 1
    let ap := [diagonalGenerator, meanProjection]
    let pa := [meanProjection, diagonalGenerator]
    let X := Matrix.vecMulVec initialState.ofLp initialState.ofLp
    let Y := Matrix.vecMulVec commonEndpoint.ofLp commonEndpoint.ofLp
    diagonalGenerator.PosSemidef ∧ meanProjection.PosSemidef ∧
    diagonalGenerator * meanProjection ≠ meanProjection * diagonalGenerator ∧
    wordMap euler ap initialState = commonEndpoint ∧ wordMap euler pa initialState = commonEndpoint ∧
    drop (wordMap euler ap) initialState = 20 ∧ drop (wordMap euler pa) initialState = 20 ∧
    (clockReplay ap X).2 = [268 / 15, 4 / 135] ∧ (clockReplay pa X).2 = [0, 268 / 15] ∧
    ((clockReplay ap X).1 - Y).trace = 284 / 135 ∧ ((clockReplay pa X).1 - Y).trace = 32 / 15 := by
  dsimp only
  have ap : wordMap (fun L => implicitEuler L 1) [diagonalGenerator, meanProjection]
      initialState = commonEndpoint := by
    simp only [wordMap, LinearMap.comp_apply, LinearMap.id_apply, diagonal_euler,
      mean_euler_fixed mean_kills_endpoint]
  have pa : wordMap (fun L => implicitEuler L 1) [meanProjection, diagonalGenerator]
      initialState = commonEndpoint := by
    simp only [wordMap, LinearMap.comp_apply, LinearMap.id_apply, diagonal_euler,
      mean_euler_fixed mean_kills_initial]
  have loss : ‖initialState‖ ^ 2 - ‖commonEndpoint‖ ^ 2 = 20 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, initialState, commonEndpoint, PiLp.toLp_apply,
      Fin.sum_univ_three, Matrix.cons_val_two]
  refine ⟨diagonalGenerator_posSemidef, meanProjection_posSemidef, generators_do_not_commute,
    ap, pa, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [drop, ap] using loss
  · simpa only [drop, pa] using loss
  · exact congrArg Prod.snd diagonal_mean_replay
  · exact congrArg Prod.snd mean_diagonal_replay
  · rw [← initialMoment, diagonal_mean_replay, Matrix.trace_sub, Matrix.trace_vecMulVec]
    norm_num [Matrix.trace, diagonalMeanMoment,
      commonEndpoint, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · rw [← initialMoment, mean_diagonal_replay, Matrix.trace_sub, Matrix.trace_vecMulVec]
    norm_num [Matrix.trace, diagonalMoment,
      commonEndpoint, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- info: 'Max.BackwardEulerClock.Controls.order_sensitive_clock_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_sensitive_clock_heat

end

end Max.BackwardEulerClock.Controls
