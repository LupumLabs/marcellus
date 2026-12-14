import Max.Whitney.WhitneySharpReturn
import Mathlib.Topology.Instances.Matrix

/-! # Independent integer depths and the sharp physical limit

Two center-bridged runs have one more center excursion than their peripheral repeat
depths. Holding the first at thirteen excursions and letting the second grow gives
the tight operator. Sending both depths to infinity gives a different coefficient.
-/

namespace Max.WhitneySharpReturn

open Matrix Filter Topology
open WhitneyFiniteReturnControls (Gram Coordinates U1 U3 A01 A10 A03 A30 etaSq)
open WhitneyReturnFanSpectrum (ReturnMatrix T projectors)
open WhitneyReturnFanTransfer (transfer)
open WhitneyReturnFanCover (centerRead_apply centerMetric_apply)
open WhitneyReturnRuns
open RemeshingWhitneyControls (realMat realVec)

set_option autoImplicit false
noncomputable section

def centerExcursion : Peripheral → Gram
  | .one => U1
  | .three => U3

private def enter : Peripheral → Gram
  | .one => A10
  | .three => A30

private def leave : Peripheral → Gram
  | .one => A01
  | .three => A03

private theorem center_factor (p : Peripheral) :
    centerExcursion p = leave p * enter p := by
  obtain ⟨a, b, c, d⟩ := WhitneyFiniteReturnControls.transfer_matrices
  cases p <;> simp only [centerExcursion, leave, enter, U1, U3, a, b, c, d]

private theorem peripheral_factor (p : Peripheral) :
    T p = realMat (enter p) * realMat (leave p) := by
  cases p
  · exact WhitneyReturnFanSpectrum.T_one
  · exact WhitneyReturnFanSpectrum.T_three

private theorem mul_pow_succ {M : Type*} [Monoid M] (A B : M) (n : ℕ) :
    (A * B) ^ (n + 1) = A * (B * A) ^ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A * B) (n + 1), ih, pow_succ (B * A) n]
    simp only [mul_assoc]

private theorem peripheral_limit (p : Peripheral) :
    Tendsto (fun n : ℕ => T p ^ n) atTop (𝓝 (projectors p 0)) := by
  obtain ⟨he, _, hT⟩ := WhitneyReturnFanSpectrum.spectral_decomposition p
  obtain ⟨ha, hab, hbc, hc⟩ := WhitneyReturnFanSpectrum.moving_order
  rw [hT]
  exact WhitneyReturnSpectralTail.tendsto_pow he ha hab hbc hc

/-- The moving part factors through one minus the excursion. The coefficients are
the exact quotient of one minus the fixed-projector polynomial by one minus its argument. -/
private def movingInverse (U : Gram) : Gram :=
  (4350196 / 2550559 : ℚ) • 1 - (997858225 / 346876024 : ℚ) • U +
    (1202980425 / 173438012 : ℚ) • (U * U)

private theorem fixed_relations (p : Peripheral) :
    centerExcursion p * fixedCenter p = fixedCenter p ∧
      (1 - centerExcursion p) * movingInverse (centerExcursion p) = 1 - fixedCenter p := by
  rw [center_factor]
  cases p <;> simp only [movingInverse, ← mulᵣ_eq] <;> decide +kernel

/-- The matrix limit in the actual center coordinates, for both peripheral labels. -/
theorem center_power_limit (p : Peripheral) :
    Tendsto (fun n : ℕ => realMat (centerExcursion p) ^ (n + 1)) atTop
      (𝓝 (realMat (fixedCenter p))) := by
  let A := realMat (leave p)
  let B := realMat (enter p)
  let U := realMat (centerExcursion p)
  let Q := realMat (fixedCenter p)
  let S := realMat (movingInverse (centerExcursion p))
  have converges : Tendsto (fun n : ℕ => U ^ (n + 1)) atTop (𝓝 (A * projectors p 0 * B)) := by
    have via := (tendsto_const_nhds (x := A)).mul (peripheral_limit p) |>.mul_const B
    convert via using 1
    ext n : 1
    change U ^ (n + 1) = A * T p ^ n * B
    rw [show U = A * B by simp only [U, A, B, center_factor, RemeshingWhitneyControls.realMat_mul], mul_pow_succ,
      peripheral_factor]
  obtain ⟨hQ, hS⟩ := fixed_relations p
  have fixed : U * Q = Q := (RemeshingWhitneyControls.realMat_mul _ _).symm.trans
    (congrArg realMat hQ)
  have rangeEq : (1 - U) * S = 1 - Q := by
    change (1 - (Rat.castHom ℝ).mapMatrix _) * (Rat.castHom ℝ).mapMatrix _ =
      1 - (Rat.castHom ℝ).mapMatrix _
    simpa only [map_mul, map_sub, map_one] using congrArg ((Rat.castHom ℝ).mapMatrix) hS
  have powers (n : ℕ) : U ^ n * Q = Q := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, fixed, ih]
  have residual (n : ℕ) : (U ^ n - U ^ (n+1)) * S + Q = U ^ n := by
    rw [pow_succ, show U ^ n - U ^ n * U = U ^ n * (1 - U) by rw [mul_sub, mul_one],
      mul_assoc, rangeEq]
    simp only [mul_sub, mul_one, powers, sub_add_cancel]
  have next := converges.comp (tendsto_add_atTop_nat 1)
  have diff := ((converges.sub next).mul_const S).add_const Q
  simp only [sub_self, zero_mul, zero_add] at diff
  exact diff.congr fun n => residual (n+1)

/-- Two independent repeat counts in the normalized chronological run grammar. -/
def twoCenterRuns (p : Peripheral) (n m : ℕ) : Runs p :=
  .next n .throughCenter (.last m)

private theorem single_center (p : Peripheral) :
    (transfer .center (.outer p)).comp (transfer (.outer p) .center) =
      Matrix.toLinAlgEquiv' (realMat (centerExcursion p)) := by
  rw [center_factor, RemeshingWhitneyControls.realMat_mul, map_mul]
  cases p <;> rfl

/-- The typed word executes the product with the second run on the left. -/
theorem twoCenterRuns_word (p : Peripheral) (n m : ℕ) :
    (twoCenterRuns p n m).linearReturn transfer =
      Matrix.toLinAlgEquiv' (realMat (centerExcursion p.other) ^ (m+1) *
        realMat (centerExcursion p) ^ (n+1)) := by
  have split : (twoCenterRuns p n m).linearReturn transfer =
      (Runs.last (p := p.other) m).linearReturn transfer *
      (Runs.last (p := p) n).linearReturn transfer := by
    simp only [twoCenterRuns, Runs.linearReturn, Runs.linearTail, LinearTransfer.bridge,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [split, Runs.linearReturn_last, Runs.linearReturn_last, single_center, single_center,
    ← map_pow, ← map_pow, ← map_mul]

/-- The physical family keeps thirteen center excursions in the first run, with
arbitrary independently chosen size in the second. -/
theorem physical_sharp_limit :
    Tendsto (fun m : ℕ => realMat U3 ^ (m+1) * realMat U1 ^ 13) atTop
      (𝓝 (realMat sharpReturn)) := by
  change Tendsto _ _ (𝓝 ((Rat.castHom ℝ).mapMatrix (fixedCenter .three * U1 ^ 13)))
  rw [map_mul, map_pow]
  exact (center_power_limit .three).mul_const _

/-- Sending both depths to infinity converges to the product of the two fixed projectors. -/
theorem synchronized_limit :
    Tendsto (fun n : ℕ => realMat U3 ^ (n+1) * realMat U1 ^ (n+1)) atTop
      (𝓝 (realMat (fixedCenter .three * fixedCenter .one))) := by
  rw [RemeshingWhitneyControls.realMat_mul]
  exact (center_power_limit .three).mul (center_power_limit .one)


private def diagonalReturn : Gram := fixedCenter .three * fixedCenter .one
private def diagonalWitness : Coordinates := (1 / 12540 : ℚ) • WhitneyFiniteReturnControls.witness

private theorem diagonal_posDef : (realMat (lossMatrix diagonalReturn)).PosDef := by
  let factors := FanBridgeGain.ldlL 5 (FanBridgeGain.rowsOf (lossMatrix diagonalReturn))
  apply WhitneyWriteHaloControlsMatrix.realPosDef_of_unit_upper_factor
    (U := (FanBridgeGain.ofL factors.1)ᵀ) (d := FanBridgeGain.vecL factors.2)
  · simp only [RemeshingWhitneyControls.pullback, transpose_transpose, ← mulᵣ_eq]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The simultaneous infinite-depth limit has the smaller exact squared gain.
Equality is attained on the nonzero physical 72-transfer control's input line. -/
theorem synchronized_boundary (x : Fin 5 → ℝ) :
    let W := realMat (fixedCenter .three * fixedCenter .one)
    let c := (191 / 4180 : ℝ)
    terminalDrift W x ^ 2 ≤ c * terminalLoss W x ∧
      (terminalDrift W x ^ 2 = c * terminalLoss W x ↔
        ∃ t : ℝ, x = t • realVec ((1 / 12540 : ℚ) • WhitneyFiniteReturnControls.witness)) := by
  dsimp only
  simp only [terminalDrift_cast, terminalLoss_cast]
  change _ ≤ (191 / 4180 : ℝ) * (x ⬝ᵥ (realMat (lossMatrix diagonalReturn) *ᵥ x)) ∧
    (_ = _ ↔ ∃ t : ℝ, x = t • realVec diagonalWitness)
  apply rankOne_boundary diagonal_posDef
  · rw [RemeshingWhitneyControls.realMat_mulVec]
    apply congrArg realVec
    simp only [diagonalReturn, lossMatrix, driftColumn, ← mulᵣ_eq, ← mulVecᵣ_eq]
    decide +kernel
  · have gain : driftColumn diagonalReturn ⬝ᵥ diagonalWitness = (191 / 4180 : ℚ) := by
      simp only [diagonalReturn, driftColumn, ← mulᵣ_eq, ← mulVecᵣ_eq, ← dotProductᵣ_eq]
      decide +kernel
    calc
      _ = (((driftColumn diagonalReturn ⬝ᵥ diagonalWitness : ℚ)) : ℝ) :=
        ((Rat.castHom ℝ).map_dotProduct _ _).symm
      _ = 191 / 4180 := by rw [gain]; norm_num
  · norm_num

theorem sharpGain_exceeds_synchronized :
    (12033 / 10285 : ℚ) * etaSq = 191 / 4180 ∧ 12033 / 10285 < sharpGain := by
  rw [WhitneyFiniteReturnControls.etaSq_value]
  decide +kernel

private theorem continuous_drift (x : Fin 5 → ℝ) : Continuous (fun W => terminalDrift W x) := by
  simp only [terminalDrift, centerRead_apply]
  exact (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).sub
    continuous_const

private theorem continuous_loss (x : Fin 5 → ℝ) : Continuous (fun W => terminalLoss W x) := by
  simp only [terminalLoss, centerMetric_apply]
  have hy : Continuous (fun W : ReturnMatrix => W *ᵥ x) := continuous_id.matrix_mulVec continuous_const
  exact continuous_const.sub (hy.dotProduct (continuous_const.matrix_mulVec hy))

/-- Every smaller coefficient is violated at the same nonzero input by all sufficiently
long *finite* second runs, while the first has exactly thirteen excursions. -/
theorem smaller_gain_eventually_fails {k : ℝ} (hk : k < (sharpGain : ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      let W := realMat U3 ^ (m+1) * realMat U1 ^ 13
      k * (etaSq : ℝ) * terminalLoss W (realVec representer) <
        terminalDrift W (realVec representer) ^ 2 := by
  let v := realVec representer
  have mass : 0 < terminalLoss (realMat sharpReturn) v := by
    rw [terminalLoss_cast]
    simpa [v] using sharpLoss_posDef.dotProduct_mulVec_pos representer_ne_zero
  have eta : (0 : ℝ) < etaSq := by rw [WhitneyFiniteReturnControls.etaSq_value]; norm_num
  have eq := (sharp_boundary v).2.mpr ⟨1, (one_smul ℝ v).symm⟩
  push_cast at eq
  have strict : k * (etaSq : ℝ) * terminalLoss (realMat sharpReturn) v <
      terminalDrift (realMat sharpReturn) v ^ 2 := by
    rw [eq]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk eta) mass
  have lo := ((continuous_loss v).continuousAt.tendsto.comp physical_sharp_limit).const_mul (k * etaSq)
  have hi := ((continuous_drift v).continuousAt.tendsto.comp physical_sharp_limit).pow 2
  exact lo.eventually_lt hi strict

end

end Max.WhitneySharpReturn

/-- info: 'Max.WhitneySharpReturn.smaller_gain_eventually_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneySharpReturn.smaller_gain_eventually_fails
