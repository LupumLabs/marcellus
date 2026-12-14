import Mathlib.LinearAlgebra.Matrix.ToLin
import Max.BackwardEuler.NeutralQuadraticEnvelopeDynamics

/-! # Amplitude coordinates for the Whitney rotation and reset menu -/

namespace Max.RemeshingWhitneyRotationReset

noncomputable section
set_option autoImplicit false

open NeutralQuadraticEnvelope (Label)
open scoped BigOperators Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

/-- The two electric coordinates followed by the two magnetic coordinates in one channel. -/
abbrev Base := Fin 4 → ℝ

abbrev Amplitude := Fin 3 → Base

def baseWeight : Fin 4 → ℝ := ![1, 1, 1, 7 / 2]

def baseEnergy (x : Base) : ℝ := ∑ j, baseWeight j * x j ^ 2

theorem baseEnergy_coordinates (x : Base) :
    baseEnergy x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (7 / 2) * x 3 ^ 2 := by
  norm_num [baseEnergy, baseWeight, Fin.sum_univ_four, Matrix.cons_val]

theorem baseWeight_pos (j : Fin 4) : 0 < baseWeight j := by
  fin_cases j <;> norm_num [baseWeight, Matrix.cons_val]

theorem baseWeight_nonneg (j : Fin 4) : 0 ≤ baseWeight j := (baseWeight_pos j).le

theorem baseEnergy_nonneg (x : Base) : 0 ≤ baseEnergy x := by
  rw [baseEnergy_coordinates]
  positivity

theorem baseEnergy_smul (a : ℝ) (x : Base) : baseEnergy (a • x) = a ^ 2 * baseEnergy x := by
  simp only [baseEnergy_coordinates, Pi.smul_apply, smul_eq_mul]
  ring

theorem baseEnergy_pos {x : Base} (hx : x ≠ 0) : 0 < baseEnergy x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  apply (mul_pos (baseWeight_pos j) (sq_pos_of_ne_zero hj)).trans_le
  exact Finset.single_le_sum (fun k _ => mul_nonneg (baseWeight_nonneg k) (sq_nonneg _))
    (Finset.mem_univ j)

def energy (x : Amplitude) : ℝ := ∑ i, baseEnergy (x i)

theorem energy_nonneg (x : Amplitude) : 0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => baseEnergy_nonneg (x i)

/-- The common base action, a synchronized step followed by the two local transfers. -/
def baseMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 5, 3 / 10, 2 / 5, -7 / 5;
     1 / 5, 3 / 10, 2 / 5, -7 / 5;
     -3 / 10, 1 / 20, 1 / 5, 3 / 10;
     -3 / 10, 1 / 20, 1 / 5, 3 / 10]

def baseAction : Base →ₗ[ℝ] Base := baseMatrix.mulVecLin

theorem baseAction_apply (x : Base) (j : Fin 4) :
    baseAction x j = ∑ k, baseMatrix j k * x k := rfl

/-- A common fixed direction in the base factor. -/
def baseFixed : Base := ![1, 1, -1 / 2, -1 / 2]

theorem baseAction_fixed : baseAction baseFixed = baseFixed := by
  funext j
  fin_cases j <;> norm_num [baseAction_apply, baseMatrix, baseFixed, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val]

theorem baseEnergy_fixed : baseEnergy baseFixed = 25 / 8 := by
  norm_num [baseEnergy_coordinates, baseFixed, Matrix.cons_val]

def channelMatrix : Label → Matrix (Fin 3) (Fin 3) ℝ
  | .rotation => !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]
  | .reset => !![0, 0, 0; 0, 0, 0; 1 / 4, 0, 1]

def stateCoordinates : NeutralQuadraticEnvelope.State →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi ![Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ),
    Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ), LinearMap.snd ℝ ℂ ℝ]

theorem stateCoordinates_apply (s : NeutralQuadraticEnvelope.State) :
    stateCoordinates s = ![s.1.re, s.1.im, s.2] := by
  funext i
  fin_cases i <;> rfl

theorem stateCoordinates_energy (s : NeutralQuadraticEnvelope.State) :
    (∑ i, stateCoordinates s i ^ 2) = NeutralQuadraticEnvelope.energy s := by
  simp [stateCoordinates_apply, NeutralQuadraticEnvelope.energy, Complex.sq_norm,
    Complex.normSq_apply, Fin.sum_univ_three]
  ring

theorem stateCoordinates_step (l : Label) (s : NeutralQuadraticEnvelope.State) (i : Fin 3) :
    stateCoordinates (NeutralQuadraticEnvelope.step l s) i =
      ∑ k, channelMatrix l i k * stateCoordinates s k := by
  cases l <;> fin_cases i <;>
    norm_num [stateCoordinates_apply, channelMatrix, NeutralQuadraticEnvelope.step,
      NeutralQuadraticEnvelope.rotate_coordinates, NeutralQuadraticEnvelope.reset,
      NeutralQuadraticEnvelope.resetWith, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] <;>
    ring

def baseOnChannels : Amplitude →ₗ[ℝ] Amplitude := LinearMap.piMap fun _ => baseAction

@[simp] theorem baseOnChannels_apply (x : Amplitude) (i : Fin 3) :
    baseOnChannels x i = baseAction (x i) := rfl

def channelOnColumns (l : Label) : Amplitude →ₗ[ℝ] Amplitude :=
  LinearMap.pi fun i => ∑ k, channelMatrix l i k • LinearMap.proj k

theorem channelOnColumns_apply (l : Label) (x : Amplitude) (i : Fin 3) (j : Fin 4) :
    channelOnColumns l x i j = ∑ k, channelMatrix l i k * x k j := by
  simp [channelOnColumns, LinearMap.sum_apply, LinearMap.proj_apply, Finset.sum_apply]

def ampAction (l : Label) : Amplitude →ₗ[ℝ] Amplitude :=
  (channelOnColumns l).comp baseOnChannels

theorem ampAction_apply (l : Label) (x : Amplitude) (i : Fin 3) (j : Fin 4) :
    ampAction l x i j = ∑ k, channelMatrix l i k * baseAction (x k) j := by
  simp [ampAction, channelOnColumns_apply]

/-- Run the labels in execution order. -/
def run : List Label → Amplitude → Amplitude
  | [], x => x
  | l :: p, x => run p (ampAction l x)

@[simp] theorem run_nil (x : Amplitude) : run [] x = x := rfl

@[simp] theorem run_cons (l : Label) (p : List Label) (x : Amplitude) :
    run (l :: p) x = run p (ampAction l x) := rfl

theorem run_append (p q : List Label) (x : Amplitude) :
    run (p ++ q) x = run q (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih => exact ih (ampAction l x)

@[simp] theorem run_snoc (p : List Label) (l : Label) (x : Amplitude) :
    run (p ++ [l]) x = ampAction l (run p x) := run_append p [l] x

/-- The sharp squared gain of one application of the base action. -/
def baseGainOne : ℝ := 13507 / 11200 + Real.sqrt 1550833 / 2240

/-- The squared gain of two applications of the base action. -/
def baseGainTwo : ℝ := 319 / 224

private theorem baseGainOne_gt_seven_quarters : 7 / 4 < baseGainOne := by
  have h : 1240 < Real.sqrt 1550833 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold baseGainOne
  linarith only [h]

theorem one_le_baseGainOne : 1 ≤ baseGainOne := by
  linarith only [baseGainOne_gt_seven_quarters]

theorem baseGainOne_lt_32_div_17 : baseGainOne < 32 / 17 := by
  have h : Real.sqrt 1550833 < 1250 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold baseGainOne
  linarith only [h]

theorem baseGainTwo_lt_baseGainOne : baseGainTwo < baseGainOne := by
  unfold baseGainTwo
  linarith only [baseGainOne_gt_seven_quarters]

private def electricRow (x : Base) : ℝ :=
  x 0 / 5 + (3 / 10) * x 1 + (2 / 5) * x 2 - (7 / 5) * x 3

private def magneticRow (x : Base) : ℝ :=
  -(3 / 10) * x 0 + x 1 / 20 + x 2 / 5 + (3 / 10) * x 3

private theorem baseAction_coordinates (x : Base) :
    baseAction x = ![electricRow x, electricRow x, magneticRow x, magneticRow x] := by
  funext j
  fin_cases j <;>
    norm_num [baseAction_apply, baseMatrix, electricRow, magneticRow, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val] <;> ring

-- Rescale the second output row so that the output energy is twice an ordinary sum of squares.
private def scaledMagneticRow (x : Base) : ℝ := (3 / 2) * magneticRow x

private theorem baseEnergy_action (x : Base) :
    baseEnergy (baseAction x) = 2 * (electricRow x ^ 2 + scaledMagneticRow x ^ 2) := by
  simp [baseAction_coordinates, baseEnergy_coordinates, scaledMagneticRow]
  ring

/-- The weighted adjoint of the two rescaled output rows. -/
private def dualRows (u v : ℝ) : Base :=
  ![u / 5 - (9 / 20) * v, (3 / 10) * u + (3 / 40) * v, (2 / 5) * u + (3 / 10) * v,
    -(2 / 5) * u + (9 / 70) * v]

private def gramElectric : ℝ := 17 / 20
private def gramMixed : ℝ := -51 / 400
private def gramMagnetic : ℝ := 3987 / 11200
private def rowGain : ℝ := baseGainOne / 2

private theorem two_mul_rowGain : 2 * rowGain = baseGainOne := by
  unfold rowGain
  ring

private theorem gram_pivot_pos : 0 < rowGain - gramElectric := by
  unfold rowGain gramElectric
  linarith only [baseGainOne_gt_seven_quarters]

private theorem rowGain_pos : 0 < rowGain := by
  unfold rowGain
  linarith only [baseGainOne_gt_seven_quarters]

private theorem rowGain_characteristic :
    (rowGain - gramElectric) * (rowGain - gramMagnetic) = gramMixed ^ 2 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (1550833 : ℝ))
  unfold rowGain baseGainOne gramElectric gramMixed gramMagnetic
  nlinarith only [h]

private theorem electricRow_dualRows (u v : ℝ) :
    electricRow (dualRows u v) = gramElectric * u + gramMixed * v := by
  simp [electricRow, dualRows, gramElectric, gramMixed]
  ring

private theorem scaledMagneticRow_dualRows (u v : ℝ) :
    scaledMagneticRow (dualRows u v) = gramMixed * u + gramMagnetic * v := by
  simp [scaledMagneticRow, magneticRow, dualRows, gramMixed, gramMagnetic]
  ring

private theorem baseEnergy_dualRows (u v : ℝ) :
    baseEnergy (dualRows u v) = gramElectric * u ^ 2 + 2 * gramMixed * u * v +
      gramMagnetic * v ^ 2 := by
  simp [baseEnergy_coordinates, dualRows, gramElectric, gramMixed, gramMagnetic]
  ring

private theorem baseEnergy_sub_dualRows (a u v : ℝ) (x : Base) :
    baseEnergy (a • x - dualRows u v) =
      a ^ 2 * baseEnergy x - 2 * a * (u * electricRow x + v * scaledMagneticRow x) +
        baseEnergy (dualRows u v) := by
  simp [baseEnergy_coordinates, dualRows, electricRow, scaledMagneticRow, magneticRow]
  ring

private theorem baseEnergy_dualRows_le (u v : ℝ) :
    baseEnergy (dualRows u v) ≤ rowGain * (u ^ 2 + v ^ 2) := by
  have hcert : (rowGain - gramElectric) *
      (rowGain * (u ^ 2 + v ^ 2) - baseEnergy (dualRows u v)) =
      ((rowGain - gramElectric) * u - gramMixed * v) ^ 2 := by
    rw [baseEnergy_dualRows]
    calc
      _ = ((rowGain - gramElectric) * u - gramMixed * v) ^ 2 +
          v ^ 2 * ((rowGain - gramElectric) * (rowGain - gramMagnetic) - gramMixed ^ 2) := by ring
      _ = _ := by rw [rowGain_characteristic]; ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ gram_pivot_pos
  rw [hcert]
  exact sq_nonneg _

theorem baseEnergy_action_le (x : Base) : baseEnergy (baseAction x) ≤ baseGainOne * baseEnergy x := by
  let u := electricRow x
  let v := scaledMagneticRow x
  have hdual := baseEnergy_dualRows_le u v
  have hs := baseEnergy_nonneg (rowGain • x - dualRows u v)
  rw [baseEnergy_sub_dualRows] at hs
  change 0 ≤ rowGain ^ 2 * baseEnergy x - 2 * rowGain * (u * u + v * v) +
    baseEnergy (dualRows u v) at hs
  have h : 0 ≤ rowGain * (rowGain * baseEnergy x - (u ^ 2 + v ^ 2)) := by
    nlinarith only [hs, hdual]
  have h' := sub_nonneg.mp (nonneg_of_mul_nonneg_right h rowGain_pos)
  rw [baseEnergy_action, ← two_mul_rowGain, mul_assoc]
  change 2 * (u ^ 2 + v ^ 2) ≤ 2 * (rowGain * baseEnergy x)
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

/-- A nonzero maximizing base state, obtained by applying the weighted adjoint
to the top eigenvector of the two-row Gram matrix. -/
def baseMaximizer : Base := dualRows gramMixed (rowGain - gramElectric)

private theorem electricRow_baseMaximizer : electricRow baseMaximizer = rowGain * gramMixed := by
  rw [baseMaximizer, electricRow_dualRows]
  ring

private theorem scaledMagneticRow_baseMaximizer :
    scaledMagneticRow baseMaximizer = rowGain * (rowGain - gramElectric) := by
  rw [baseMaximizer, scaledMagneticRow_dualRows]
  calc
    _ = rowGain * (rowGain - gramElectric) +
        (gramMixed ^ 2 - (rowGain - gramElectric) * (rowGain - gramMagnetic)) := by ring
    _ = _ := by rw [rowGain_characteristic]; ring

private theorem baseEnergy_baseMaximizer :
    baseEnergy baseMaximizer = rowGain * (gramMixed ^ 2 + (rowGain - gramElectric) ^ 2) := by
  have h (u v : ℝ) :
      baseEnergy (dualRows u v) =
        u * electricRow (dualRows u v) + v * scaledMagneticRow (dualRows u v) := by
    rw [baseEnergy_dualRows, electricRow_dualRows, scaledMagneticRow_dualRows]
    ring
  calc
    baseEnergy baseMaximizer =
        gramMixed * electricRow baseMaximizer +
          (rowGain - gramElectric) * scaledMagneticRow baseMaximizer := h ..
    _ = _ := by rw [electricRow_baseMaximizer, scaledMagneticRow_baseMaximizer]; ring

theorem baseMaximizer_ne_zero : baseMaximizer ≠ 0 := by
  intro h
  have hrow := electricRow_baseMaximizer
  rw [h, show electricRow 0 = 0 by simp [electricRow]] at hrow
  exact (mul_ne_zero rowGain_pos.ne' (by norm_num [gramMixed])) hrow.symm

theorem baseMaximizer_pos : 0 < baseEnergy baseMaximizer :=
  baseEnergy_pos baseMaximizer_ne_zero

theorem baseMaximizer_attains :
    baseEnergy (baseAction baseMaximizer) = baseGainOne * baseEnergy baseMaximizer := by
  rw [baseEnergy_action, electricRow_baseMaximizer, scaledMagneticRow_baseMaximizer,
    baseEnergy_baseMaximizer, ← two_mul_rowGain]
  ring

theorem baseAction_sharp_gain (g : ℝ) :
    (∀ x, baseEnergy (baseAction x) ≤ g * baseEnergy x) ↔ baseGainOne ≤ g := by
  constructor
  · intro h
    have hmax := h baseMaximizer
    rw [baseMaximizer_attains] at hmax
    exact le_of_mul_le_mul_right hmax baseMaximizer_pos
  · intro h x
    exact (baseEnergy_action_le x).trans (mul_le_mul_of_nonneg_right h (baseEnergy_nonneg x))

private def projectionCoordinate (x : Base) : ℝ := (2 / 5) * x 0 + x 1 / 10 - x 3

private theorem baseAction_twice (x : Base) :
    baseAction (baseAction x) = projectionCoordinate x • baseFixed := by
  rw [baseAction_coordinates x, baseAction_coordinates]
  funext j
  fin_cases j <;>
    simp [electricRow, magneticRow, projectionCoordinate, baseFixed] <;> ring

theorem baseAction_thrice (x : Base) :
    baseAction (baseAction (baseAction x)) = baseAction (baseAction x) := by
  rw [baseAction_twice x, map_smul, baseAction_fixed]

theorem baseAction_pow_add_two (n : ℕ) (x : Base) :
    (baseAction ^ (n + 2)) x = baseAction (baseAction x) := by
  induction n with
  | zero => simp [pow_two, Module.End.mul_apply]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ', Module.End.mul_apply, ih, baseAction_thrice]

theorem baseAction_cube_eq_sq : baseAction ^ 3 = baseAction ^ 2 := by
  apply LinearMap.ext
  intro x
  exact (baseAction_pow_add_two 1 x).trans (baseAction_pow_add_two 0 x).symm

theorem baseEnergy_action_twice_le (x : Base) :
    baseEnergy (baseAction (baseAction x)) ≤ baseGainTwo * baseEnergy x := by
  let dual : Base := ![2 / 5, 1 / 10, 0, -2 / 7]
  have h := baseEnergy_nonneg ((319 / 700 : ℝ) • x - projectionCoordinate x • dual)
  have hcert : baseEnergy ((319 / 700 : ℝ) • x - projectionCoordinate x • dual) =
      (319 / 700) * ((319 / 700) * baseEnergy x - projectionCoordinate x ^ 2) := by
    simp [baseEnergy_coordinates, projectionCoordinate, dual]
    ring
  rw [hcert] at h
  have h' := sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))
  rw [baseAction_twice, baseEnergy_smul, baseEnergy_fixed, baseGainTwo]
  nlinarith only [h']

end
end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.stateCoordinates_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.stateCoordinates_step

/-- info: 'Max.RemeshingWhitneyRotationReset.ampAction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.ampAction_apply

/-- info: 'Max.RemeshingWhitneyRotationReset.baseAction_sharp_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseAction_sharp_gain

/-- info: 'Max.RemeshingWhitneyRotationReset.baseMaximizer_attains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseMaximizer_attains

/-- info: 'Max.RemeshingWhitneyRotationReset.baseAction_cube_eq_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseAction_cube_eq_sq

/-- info: 'Max.RemeshingWhitneyRotationReset.baseEnergy_action_twice_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseEnergy_action_twice_le

/-- info: 'Max.RemeshingWhitneyRotationReset.baseGainTwo_lt_baseGainOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseGainTwo_lt_baseGainOne

/-- info: 'Max.RemeshingWhitneyRotationReset.baseGainOne_lt_32_div_17' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.baseGainOne_lt_32_div_17
