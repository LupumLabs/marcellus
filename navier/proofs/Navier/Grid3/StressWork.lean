import Navier.Grid3.StressFlux

/-!
Exact periodic stress power and signed stored-coefficient work on the actual
admitted `Layout3` finite fields. All identities hold for arbitrary velocity
fields, including nonzero divergence. The common volume and viscosity are exact
real inputs; nonnegativity is needed only for the strain-loss inequality.
No statement identifies these expressions with rounded native diagnostics.
-/

namespace Navier.Grid3.StressWork

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge StressFlux
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

/-- Two normal squares per component and one square per unordered pair-edge. -/
def strainNorm (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  2 * (∑ component : Fin 3, ∑ cell, normalStrain grid admitted s u component cell ^ 2) +
    (∑ cell, shearStrain grid admitted s u 0 1 cell ^ 2) +
    (∑ cell, shearStrain grid admitted s u 0 2 cell ^ 2) +
    ∑ cell, shearStrain grid admitted s u 1 2 cell ^ 2

def symmetricStrainDissipation (s : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) : ℝ := volume * nu * strainNorm grid admitted s u

/-- Directional weights may be signed. This is not declared a nonnegative loss. -/
def jumpLoss (weight : Fin 3 → ℝ) (u : Faces grid → ℝ) : ℝ :=
  ∑ component : Fin 3, ∑ direction : Fin 3, ∑ cell,
    weight direction * (faceValue grid admitted u component (shift grid admitted direction true cell) -
      faceValue grid admitted u component cell) ^ 2

def solverDissipation (rate : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume * (Viscosity.model grid admitted rate).dissipation u

def coefficientDissipation (s rate : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) : ℝ :=
  volume * jumpLoss grid admitted (coefficient s rate nu) u

def divergenceDissipation (s : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume * nu * divergenceNorm grid admitted s u

def stressPower (s : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) : ℝ :=
  volume * ∑ face, u face * force grid admitted s nu u p face

def pressurePower (s : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) : ℝ :=
  volume * ∑ cell, p cell * divergence grid admitted s u cell

private theorem square_add_sum (f g : Cells grid → ℝ) :
    (∑ cell, (f cell + g cell) ^ 2) =
      (∑ cell, f cell ^ 2) + (∑ cell, g cell ^ 2) + 2 * ∑ cell, f cell * g cell := by
  calc
    _ = ∑ cell, (f cell ^ 2 + g cell ^ 2 + 2 * (f cell * g cell)) := by
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by simp only [sum_add_distrib, mul_sum]

private theorem square_three_sum (f g h : Cells grid → ℝ) :
    (∑ cell, (f cell + g cell + h cell) ^ 2) =
      (∑ cell, f cell ^ 2) + (∑ cell, g cell ^ 2) + (∑ cell, h cell ^ 2) +
        2 * ((∑ cell, f cell * g cell) + (∑ cell, g cell * h cell) +
          ∑ cell, h cell * f cell) := by
  calc
    _ = ∑ cell, (f cell ^ 2 + g cell ^ 2 + h cell ^ 2 +
        2 * (f cell * g cell + g cell * h cell + h cell * f cell)) := by
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by simp only [sum_add_distrib, mul_sum, mul_add]

/-- The symmetric strain contains the full grad-div contribution. -/
theorem strain_identity (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    strainNorm grid admitted s u =
      gradientNorm grid admitted s u + divergenceNorm grid admitted s u := by
  have diagonalX := difference_norm grid admitted s 0 (faceValue grid admitted u 0)
  have diagonalY := difference_norm grid admitted s 1 (faceValue grid admitted u 1)
  have diagonalZ := difference_norm grid admitted s 2 (faceValue grid admitted u 2)
  have crossXY := mixed_product grid admitted s 1 0
    (faceValue grid admitted u 0) (faceValue grid admitted u 1)
  have crossXZ := mixed_product grid admitted s 2 0
    (faceValue grid admitted u 0) (faceValue grid admitted u 2)
  have crossYZ := mixed_product grid admitted s 2 1
    (faceValue grid admitted u 1) (faceValue grid admitted u 2)
  have commute_product (f g : Cells grid → ℝ) :
      (∑ cell, f cell * g cell) = ∑ cell, g cell * f cell := by
    apply sum_congr rfl
    intro cell _
    ring
  rw [commute_product (backward grid admitted s 1 (faceValue grid admitted u 1))
    (backward grid admitted s 0 (faceValue grid admitted u 0))] at crossXY
  rw [commute_product (backward grid admitted s 2 (faceValue grid admitted u 2))
    (backward grid admitted s 1 (faceValue grid admitted u 1))] at crossYZ
  simp only [strainNorm, normalStrain, shearStrain, gradientNorm, divergenceNorm,
    Fin.sum_univ_three]
  simp_rw [divergence_backward]
  rw [square_add_sum, square_add_sum, square_add_sum, square_three_sum]
  linarith

theorem strainNorm_nonnegative (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    0 ≤ strainNorm grid admitted s u := by
  unfold strainNorm
  positivity

theorem symmetricStrainDissipation_nonnegative (s : Axis3 → ℝ≥0) (nu volume : ℝ)
    (nu_nonnegative : 0 ≤ nu) (volume_nonnegative : 0 ≤ volume) (u : Faces grid → ℝ) :
    0 ≤ symmetricStrainDissipation grid admitted s nu volume u := by
  exact mul_nonneg (mul_nonneg volume_nonnegative nu_nonnegative)
    (strainNorm_nonnegative grid admitted s u)

theorem solver_loss (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    (Viscosity.model grid admitted rate).dissipation u =
      jumpLoss grid admitted (fun direction => (rate (axisOf direction) : ℝ)) u := by
  rw [Viscosity.dissipation_components]
  simp_rw [Stencils.face_sum grid admitted]
  simp only [FaceTable.axis, FaceTable.head, FaceTable.tail, decode_encode,
    jumpLoss, faceValue, shift]

theorem jumpLoss_add (left right : Fin 3 → ℝ) (u : Faces grid → ℝ) :
    jumpLoss grid admitted (fun direction => left direction + right direction) u =
      jumpLoss grid admitted left u + jumpLoss grid admitted right u := by
  simp only [jumpLoss, add_mul, sum_add_distrib]

theorem nominal_loss (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) :
    jumpLoss grid admitted (fun direction =>
      nu * (s (axisOf direction) : ℝ) * (s (axisOf direction) : ℝ)) u =
      nu * gradientNorm grid admitted s u := by
  simp only [jumpLoss, gradientNorm, forward, mul_sum]
  apply sum_congr rfl
  intro component _
  apply sum_congr rfl
  intro direction _
  apply sum_congr rfl
  intro cell _
  ring

theorem stored_coefficient_split (s rate : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) :
    solverDissipation grid admitted rate volume u +
      coefficientDissipation grid admitted s rate nu volume u =
      volume * nu * gradientNorm grid admitted s u := by
  unfold solverDissipation coefficientDissipation
  rw [solver_loss, ← mul_add, ← jumpLoss_add]
  have weights : (fun direction : Fin 3 => (rate (axisOf direction) : ℝ) +
      coefficient s rate nu direction) =
      fun direction => nu * (s (axisOf direction) : ℝ) * (s (axisOf direction) : ℝ) := by
    funext direction
    unfold coefficient
    ring
  rw [weights, nominal_loss]
  ring

/-- The coefficient contribution is signed, even when viscosity and volume are positive. -/
theorem dissipation_decomposition (s rate : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) :
    symmetricStrainDissipation grid admitted s nu volume u =
      solverDissipation grid admitted rate volume u +
      divergenceDissipation grid admitted s nu volume u +
      coefficientDissipation grid admitted s rate nu volume u := by
  have split := stored_coefficient_split grid admitted s rate nu volume u
  unfold symmetricStrainDissipation divergenceDissipation
  rw [strain_identity]
  nlinarith

theorem centered_work (direction : Fin 3) (f : Cells grid → ℝ) :
    (∑ cell, f cell * centeredJump grid admitted direction f cell) =
      -(∑ cell, (f (shift grid admitted direction true cell) - f cell) ^ 2) := by
  have paired := summation_by_parts grid admitted direction f
    (fun cell => f (shift grid admitted direction true cell) - f cell)
  simp only [shift_forward_backward] at paired
  calc
    _ = ∑ cell, f cell * ((f (shift grid admitted direction true cell) - f cell) -
        (f cell - f (shift grid admitted direction false cell))) := by
      apply sum_congr rfl
      intro cell _
      unfold centeredJump
      ring
    _ = ∑ cell, (f cell - f (shift grid admitted direction true cell)) *
        (f (shift grid admitted direction true cell) - f cell) := paired
    _ = _ := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro cell _
      ring

theorem weighted_work (weight : Fin 3 → ℝ) (f : Cells grid → ℝ) :
    (∑ cell, f cell * (∑ direction : Fin 3,
      weight direction * centeredJump grid admitted direction f cell)) =
      -(∑ direction : Fin 3, ∑ cell, weight direction *
        (f (shift grid admitted direction true cell) - f cell) ^ 2) := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro direction _
  calc
    _ = weight direction * ∑ cell, f cell * centeredJump grid admitted direction f cell := by
      rw [mul_sum]
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by rw [centered_work, mul_neg, mul_sum]

theorem correction_work (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) :
    (∑ face, u face * correction grid admitted s rate nu u face) =
      -jumpLoss grid admitted (coefficient s rate nu) u := by
  unfold jumpLoss
  rw [Stencils.face_sum grid admitted, ← sum_neg_distrib]
  apply sum_congr rfl
  intro component _
  simpa only [correction_encode, correctionComponent, faceValue] using
    weighted_work grid admitted (coefficient s rate nu) (faceValue grid admitted u component)

theorem gradient_work (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    (∑ face, u face * (FaceTable.model grid admitted s).gradient p face) =
      -(∑ cell, p cell * divergence grid admitted s u cell) := by
  have paired := FaceTable.model_pairing grid admitted s p u
  change (∑ cell, p cell * divergence grid admitted s u cell) =
    -(∑ face, (FaceTable.model grid admitted s).gradient p face * u face) at paired
  calc
    _ = ∑ face, (FaceTable.model grid admitted s).gradient p face * u face := by
      apply sum_congr rfl
      intro face _
      ring
    _ = _ := by linarith

private theorem force_work (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) :
    (∑ face, u face * force grid admitted s nu u p face) =
      (∑ face, u face * (Viscosity.model grid admitted rate).rhs u face) -
      (∑ face, u face * (FaceTable.model grid admitted s).gradient p face) +
      nu * (∑ face, u face * (FaceTable.model grid admitted s).gradient
        (divergence grid admitted s u) face) +
      ∑ face, u face * correction grid admitted s rate nu u face := by
  calc
    _ = ∑ face, (u face * (Viscosity.model grid admitted rate).rhs u face -
        u face * (FaceTable.model grid admitted s).gradient p face +
        nu * (u face * (FaceTable.model grid admitted s).gradient
          (divergence grid admitted s u) face) +
        u face * correction grid admitted s rate nu u face) := by
      apply sum_congr rfl
      intro face _
      rw [force_closure grid admitted s rate]
      ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, mul_sum]

/-- Complete arbitrary-field account before replacing its signed coefficient term. -/
theorem signed_work_account (s rate : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    stressPower grid admitted s nu volume u p =
      pressurePower grid admitted s volume u p - solverDissipation grid admitted rate volume u -
      divergenceDissipation grid admitted s nu volume u -
      coefficientDissipation grid admitted s rate nu volume u := by
  unfold stressPower pressurePower solverDissipation divergenceDissipation coefficientDissipation
  rw [force_work grid admitted s rate, Viscosity.work, gradient_work, gradient_work,
    correction_work]
  simp only [divergenceNorm, pow_two]
  ring

/-- Located Cauchy stress loses exactly the symmetric-gradient square sum. -/
theorem work_identity (s : Axis3 → ℝ≥0) (nu volume : ℝ)
    (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    stressPower grid admitted s nu volume u p =
      pressurePower grid admitted s volume u p -
      symmetricStrainDissipation grid admitted s nu volume u := by
  have signed := signed_work_account grid admitted s (fun _ => 0) nu volume u p
  have split := dissipation_decomposition grid admitted s (fun _ => 0) nu volume u
  linarith

/-- The periodic total divergence vanishes without a solenoidality premise. -/
theorem pressurePower_gauge (s : Axis3 → ℝ≥0) (volume value : ℝ)
    (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    pressurePower grid admitted s volume u (fun cell => p cell + value) =
      pressurePower grid admitted s volume u p := by
  have total : (∑ cell, divergence grid admitted s u cell) = 0 :=
    FaceTable.model_divergence_total grid admitted s u
  unfold pressurePower
  simp only [add_mul, sum_add_distrib, ← mul_sum, total, mul_zero, add_zero]

theorem stressPower_gauge (s : Axis3 → ℝ≥0) (nu volume value : ℝ)
    (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    stressPower grid admitted s nu volume u (fun cell => p cell + value) =
      stressPower grid admitted s nu volume u p := by
  unfold stressPower
  rw [force_gauge]

end
end Navier.Grid3.StressWork

/-- info: 'Navier.Grid3.StressWork.strain_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressWork.strain_identity

/-- info: 'Navier.Grid3.StressWork.dissipation_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressWork.dissipation_decomposition

/-- info: 'Navier.Grid3.StressWork.work_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressWork.work_identity

/-- info: 'Navier.Grid3.StressWork.symmetricStrainDissipation_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressWork.symmetricStrainDissipation_nonnegative

/-- info: 'Navier.Grid3.StressWork.pressurePower_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressWork.pressurePower_gauge
