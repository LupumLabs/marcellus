import Max.Whitney.WhitneyWriteHaloControls

/-! The inverse-mass gap of the edge that rules out radius one in the proper patch. -/

namespace Max.WhitneyWriteHaloControls

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat realMat_mul squaredEnergy squaredEnergy_pullback)
open WhitneyWriteHaloControlsMatrix

set_option autoImplicit false

private def edgeRow {n : ℕ} (e : Fin n) : Mat 1 n :=
  of fun _ j => if j = e then 1 else 0

private def coarseEdgeRiesz : Mat 10 1 :=
  !![55/87; -113/87; 6569/4872; -2335/4872; 0; -1593/1624; 3391/1624; 0; 0; 0]

private def fineEdgeRiesz : Mat 12 1 :=
  !![53/145; -227/145; 12031/8120; -2809/8120; 0; -4717/8120; 0; 20203/8120; 0; 0; 0; 0]

private theorem inverse_row_of_residual {n : ℕ} {H : Mat n n} {l : Mat 1 n} {z : Mat n 1}
    (positive : (realMat H).PosDef) (residual : H * z = lᵀ) :
    (realMat H)⁻¹ * (realMat l)ᵀ = realMat z := by
  have castResidual := congrArg realMat residual
  simp only [realMat_mul, realMat_transpose] at castResidual
  have detUnit : IsUnit (realMat H).det := (Matrix.isUnit_iff_isUnit_det _).mp positive.isUnit
  rw [← castResidual, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (A := realMat H) detUnit, Matrix.one_mul]

/-- The fine dual norm of the unchanged edge 03 exceeds the coarse one by exactly 2/15. -/
theorem edge03_gram_gap :
    ((realMat (edgeRow (2 : Fin 12)) * (realMat fineMass)⁻¹ * (realMat (edgeRow (2 : Fin 12)))ᵀ) -
      (realMat (edgeRow (2 : Fin 10)) * (realMat coarseMass)⁻¹ *
        (realMat (edgeRow (2 : Fin 10)))ᵀ)) 0 0 = (2 / 15 : ℝ) := by
  have fc : coarseMass * coarseEdgeRiesz = (edgeRow (2 : Fin 10))ᵀ := by decide +kernel
  have ff : fineMass * fineEdgeRiesz = (edgeRow (2 : Fin 12))ᵀ := by decide +kernel
  rw [Matrix.mul_assoc, inverse_row_of_residual fine_positive ff,
    Matrix.mul_assoc, inverse_row_of_residual coarse_positive fc]
  have result : edgeRow (2 : Fin 12) * fineEdgeRiesz - edgeRow (2 : Fin 10) * coarseEdgeRiesz =
      (!![2 / 15] : Mat 1 1) := by decide +kernel
  have realResult := congrArg realMat result
  simp only [realMat_sub, realMat_mul] at realResult
  rw [realResult]
  norm_num [realMat]

/-- Every nonzero injected coarse field attains gain one. -/
theorem injected_field_attains_gain_one {x : Fin 10 → ℝ} (nonzero : x ≠ 0) :
    0 < squaredEnergy (realMat fineMass) (realMat inject *ᵥ x) ∧
      squaredEnergy (realMat coarseMass) (realMat coarsen *ᵥ (realMat inject *ᵥ x)) =
        squaredEnergy (realMat fineMass) (realMat inject *ᵥ x) := by
  have gram : pullback (realMat inject) (realMat fineMass) = realMat coarseMass := by
    simpa only [realMat_pullback] using congrArg realMat inject_gram
  have energy := squaredEnergy_pullback (realMat inject) (realMat fineMass) x
  rw [gram] at energy
  have repro : realMat coarsen *ᵥ (realMat inject *ᵥ x) = x := by
    rw [mulVec_mulVec, ← realMat_mul, coarsen_inject, RemeshingWhitneyControls.realMat_one, one_mulVec]
  have positive : 0 < squaredEnergy (realMat coarseMass) x := by
    simpa only [squaredEnergy, star_trivial] using coarse_positive.dotProduct_mulVec_pos nonzero
  rw [← energy, repro]
  exact ⟨positive, rfl⟩

end Max.WhitneyWriteHaloControls

/-- info: 'Max.WhitneyWriteHaloControls.edge03_gram_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControls.edge03_gram_gap
