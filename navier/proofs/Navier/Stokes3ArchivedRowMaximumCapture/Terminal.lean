import Navier.Stokes3ArchivedRowMaximumCapture.Coverage
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Reference.PrescribedCosines

/-! Full projected normal row and signed terminal error from the accepted original maximum. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open Navier.Stokes3Analytic.Reference Navier.Stokes3Analytic.Trace

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row
open NavierStokes3MixedCoreCapture (fixtureNormalPatch)
open DegreeTwoFixtureNormal (primaryPatch)

set_option autoImplicit false

private theorem patch_matches :
    fixtureNormalPatch true (7 / 20) ![9 / 10, 22 / 25] = primaryPatch := by
  unfold fixtureNormalPatch Patch.ofTurns primaryPatch
  congr 1
  · change (2 : ℝ) * (7 / 20) = 7 / 10
    norm_num
  · funext j
    fin_cases j
    · change (3 : ℝ) * (9 / 10) = 27 / 10
      norm_num
    · change (5 : ℝ) * (22 / 25) = 22 / 5
      norm_num
  · funext j
    fin_cases j
    · change (3 : ℝ) * (4 / 15) = 4 / 5
      norm_num
    · change (5 : ℝ) * (6 / 25) = 6 / 5
      norm_num

private theorem patch_area : primaryPatch.area = 24 / 25 := by
  norm_num [Patch.area, primaryPatch]

private theorem viscous_edge (j : Mode) :
    ‖Bilinear.leray Lattice.fixtureLengths j
      (rowVisc (1 / 20) Lattice.fixtureLengths primaryPatch primaryPatch.axis j)‖ ≤ 289 / 1000 := by
  refine (norm_leray_rowVisc_normal_le Lattice.fixtureLengths primaryPatch j (by norm_num)).trans ?_
  change 4 * (1 / 20 : ℝ) * √((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) ≤ 289 / 1000
  have root : √((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) ≤ 289 / 200 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

private theorem core_near (out : mixed_core.Maximum)
    (success : mixed_core.fixture_maximum = ok (.Ok out))
    (j : Mode) (onLattice : j ∈ Lattice.fixtureLattice) (nonzero : j ≠ 0)
    (inside : ‖kappa Lattice.fixtureLengths j‖ ≤ 20) :
    ‖Bilinear.leray Lattice.fixtureLengths j
      (row (1 / 20) Lattice.fixtureLengths primaryPatch PrimarySeeds.velocity primaryPatch.axis j)‖ ≤
        289 / 1000 + 46 / 100 := by
  have member := SharpNormal.mem_candidateInputs.mpr ⟨onLattice, nonzero, inside⟩
  have pressure := fixture_maximum_physical out success true (7 / 20) ![9 / 10, 22 / 25] j member
  dsimp only at pressure
  rw [patch_matches] at pressure
  rw [row, leray_add]
  exact (norm_add_le _ _).trans (add_le_add (viscous_edge j) (pressure.1.trans pressure.2.le))

/-- The actual accepted maximum and the two same-core exterior operands bound the entire
projected normal row on the original error lattice. The correction is the exact difference
between the supplied terminal reference and the original primary velocity. -/
theorem fixture_projected_row_le (out : mixed_core.Maximum)
    (success : mixed_core.fixture_maximum = ok (.Ok out))
    {v : Coeff} (finite : InX 0 Lattice.fixtureLengths v)
    (correctionMass : normRho 0 Lattice.fixtureLengths (v - PrimarySeeds.velocity) ≤ 1 / 40)
    (coreMoment : H 0 Lattice.fixtureLengths PrimarySeeds.velocity ≤ 29 / 8)
    (coreWave : ∀ m ∈ Supplier.carrier Lattice.fixtureK 1,
      ‖kappa Lattice.fixtureLengths m‖ ≤ 27 / 4) :
    ∀ j ∈ Lattice.fixtureLattice, j ≠ 0 →
      ‖Bilinear.leray Lattice.fixtureLengths j
        (row (1 / 20) Lattice.fixtureLengths primaryPatch v primaryPatch.axis j)‖ ≤ 863 / 1000 := by
  have coreFinite := FinitePath.inX PrimarySeeds.velocity_onCarrier 0 Lattice.fixtureLengths
  have correction := finite.sub coreFinite
  have reference : PrimarySeeds.velocity + (v - PrimarySeeds.velocity) = v := by abel
  have gap : (27 / 4 : ℝ) < 20 := by norm_num
  have massCharge := mul_le_mul_of_nonneg_left correctionMass
    (by norm_num : (0 : ℝ) ≤ 2 * (24 / 25))
  have momentCharge := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left coreMoment (by norm_num : (0 : ℝ) ≤ 2 * (24 / 25)))
    (sub_pos.mpr gap).le
  have nearPrice : (289 / 1000 : ℝ) + 46 / 100 +
      2 * primaryPatch.area * normRho 0 Lattice.fixtureLengths (v - PrimarySeeds.velocity) ≤ 863 / 1000 := by
    rw [patch_area]
    exact (add_le_add le_rfl massCharge).trans (by norm_num)
  have farPrice : (289 / 1000 : ℝ) +
      (2 * primaryPatch.area * normRho 0 Lattice.fixtureLengths (v - PrimarySeeds.velocity) +
        2 * primaryPatch.area * H 0 Lattice.fixtureLengths PrimarySeeds.velocity / (20 - 27 / 4)) ≤
      863 / 1000 := by
    rw [patch_area]
    exact (add_le_add le_rfl (add_le_add massCharge momentCharge)).trans (by norm_num)
  have projected := SharpNormal.projected_le_of_near_far
    (Λ := Lattice.fixtureLattice) primaryPatch PrimarySeeds.velocity_onCarrier correction coreWave gap
    (core_near out success) (fun j _ _ _ => viscous_edge j) nearPrice farPrice
  simpa only [reference] using projected

/-- For the same original rectangle and all six common prescribed pressure cosines, the
accepted row price gives the signed normal traction error at supplied terminal fields.
The analytic memberships and error hypotheses apply to the same velocity and reference
as the continuation radius. -/
theorem fixture_terminal_normal_error_le (out : mixed_core.Maximum)
    (success : mixed_core.fixture_maximum = ok (.Ok out))
    {u v : Coeff} {r : ℝ}
    (fu : InX 0 Lattice.fixtureLengths u) (fv : InX 0 Lattice.fixtureLengths v)
    (hu : InH 0 Lattice.fixtureLengths u) (hv : InH 0 Lattice.fixtureLengths v)
    (solenoidal : Solenoidal Lattice.fixtureLengths (u - v))
    (mean : MeanZero (u - v)) (supported : Lattice.Supported Lattice.fixtureLattice (u - v))
    (correctionMass : normRho 0 Lattice.fixtureLengths (v - PrimarySeeds.velocity) ≤ 1 / 40)
    (coreMoment : H 0 Lattice.fixtureLengths PrimarySeeds.velocity ≤ 29 / 8)
    (coreWave : ∀ m ∈ Supplier.carrier Lattice.fixtureK 1, ‖kappa Lattice.fixtureLengths m‖ ≤ 27 / 4)
    (radius : normRho 0 Lattice.fixtureLengths (u - v) ≤ r) :
    let f := PrescribedCosines.fixturePressure
    (Pressure.pressure Lattice.fixtureLengths u u + f) 0 = 0 ∧
    (Pressure.pressure Lattice.fixtureLengths v v + f) 0 = 0 ∧
    |FinitePolynomialNormal.normalTraction (1 / 20) Lattice.fixtureLengths primaryPatch u f -
      FinitePolynomialNormal.normalTraction (1 / 20) Lattice.fixtureLengths primaryPatch v f| ≤
        (863 / 1000 : ℝ) * r + (12 / 25 : ℝ) * r ^ 2 := by
  have projected := fixture_projected_row_le out success fv correctionMass coreMoment coreWave
  have bounded := SharpNormal.physical_normal_error_le primaryPatch fu fv hu hv
    PrescribedCosines.fixturePressure_inS solenoidal mean supported (by norm_num) projected radius
  rw [patch_area] at bounded
  refine ⟨?_, ?_, ?_⟩
  · simp [Pressure.pressure_zero, PrescribedCosines.fixturePressure_zero]
  · simp [Pressure.pressure_zero, PrescribedCosines.fixturePressure_zero]
  · calc
      _ ≤ (863 / 1000 : ℝ) * r + (24 / 25 : ℝ) * r ^ 2 / 2 := bounded
      _ = _ := by ring

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_projected_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_projected_row_le

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_terminal_normal_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_terminal_normal_error_le
