import Max.Remeshing.RemeshingRecurrentObservationsControls
import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Native coefficient matrices of the recurrent alternating triangle

The basis columns identify every mode of the alternating control with the
displayed Whitney edge and face coefficients of the bisected triangle.
-/

namespace Max.RemeshingRecurrentObservations.Controls.Triangle

set_option autoImplicit false

open Matrix
open RemeshingWhitneyNoDwellGeometry (affineEdgeIntegral coarseFace coarseMesh curlMatrix electricMass
  fineMesh fineReadB magneticLift magneticMass whitneyQ)

abbrev Mat (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) ℚ

/-- The electric basis is ordered by circulation, protected gradient, and erased gradient.
The fine space appends the fine oscillator and a second fine gradient. -/
def coarseElectricBasis : Mat 3 3 := !![1/3, 1, 1; -1/3, -1, 1; 1/3, -2, 0]

def fineElectricBasis : Mat 5 5 :=
  !![1/3, 1, 1, 1, 1; -1/3, -1, 1, 1, 1; 0, 0, 1, -1, 0;
    1/6, -1, 0, 1, -1; -1/6, 1, 0, 1, -1]

def fineMagneticBasis : Mat 2 2 := !![1/2, 3; 1/2, -3]

def coarseElectricInverse : Mat 3 3 := !![1, -1, 1; 1/6, -1/6, -1/3; 1/2, 1/2, 0]

def fineElectricInverse : Mat 5 5 :=
  !![1, -1, 0, 1, -1; 1/6, -1/6, 0, -1/3, 1/3; 1/6, 1/6, 2/3, 1/6, 1/6;
    1/6, 1/6, -1/3, 1/6, 1/6; 1/6, 1/6, -1/3, -1/3, -1/3]

def fineMagneticInverse : Mat 2 2 := !![1, 1; 1/6, -1/6]

/-- The coordinates cover all admitted native fields. -/
theorem basis_inverses :
    coarseElectricBasis * coarseElectricInverse = 1 ∧ coarseElectricInverse * coarseElectricBasis = 1 ∧
    fineElectricBasis * fineElectricInverse = 1 ∧ fineElectricInverse * fineElectricBasis = 1 ∧
    fineMagneticBasis * fineMagneticInverse = 1 ∧ fineMagneticInverse * fineMagneticBasis = 1 := by
  decide +kernel

def coarseElectricMass : Mat 3 3 := !![6, 3, 0; 3, 6, 0; 0, 0, 3]

def fineElectricMass : Mat 5 5 :=
  !![3, 0, 0, 0, 0; 0, 3, 0, 0, 0; 0, 0, 12, 3, 3; 0, 0, 3, 6, 0; 0, 0, 3, 0, 6]

def coarseMagneticMass : Mat 1 1 := !![1]
def fineMagneticMass : Mat 2 2 := !![2, 0; 0, 2]

def coarseCurl : Mat 1 3 := !![1, -1, 1]
def fineCurl : Mat 2 5 := !![1, 0, -1, 1, 0; 0, -1, 1, 0, -1]
def fineFlux : Mat 1 2 := !![1, 1]

def modalCoarseCurl : Mat 1 3 := !![1, 0, 0]
def modalFineCurl : Mat 2 5 := !![1, 0, 0, 0, 0; 0, 0, 0, 1, 0]
def modalFineFlux : Mat 1 2 := !![1, 0]

def coarseAdjointMatrix : Mat 3 1 := !![1/3; -1/3; 1/3]
def fineAdjointMatrix : Mat 5 2 := !![2/3, 0; 0, -2/3; -1/3, 1/3; 1/2, -1/6; 1/6, -1/2]
def modalCoarseAdjoint : Mat 3 1 := !![1; 0; 0]
def modalFineAdjoint : Mat 5 2 := !![1, 0; 0, 0; 0, 0; 0, 2; 0, 0]

/-- Exact mass-adjoint and basis equations for both native curl adjoints. -/
theorem adjoint_matrix_equations :
    coarseElectricMass * coarseAdjointMatrix = coarseCurlᵀ * coarseMagneticMass ∧
    fineElectricMass * fineAdjointMatrix = fineCurlᵀ * fineMagneticMass ∧
    coarseAdjointMatrix = coarseElectricBasis * modalCoarseAdjoint ∧
    fineAdjointMatrix * fineMagneticBasis = fineElectricBasis * modalFineAdjoint := by
  decide +kernel

/-- The original Whitney assembly gives the report's weighted masses and oriented curls. -/
theorem weighted_coarse_assembly :
    (18 : ℚ) • electricMass coarseMesh = coarseElectricMass ∧
    (1/2 : ℚ) • magneticMass coarseMesh = coarseMagneticMass ∧ curlMatrix coarseMesh = coarseCurl := by
  obtain ⟨he, hb, hc⟩ := RemeshingWhitneyNoDwellGeometry.coarse_assembly
  rw [he, hb, hc]
  decide +kernel

theorem weighted_fine_assembly :
    (18 : ℚ) • electricMass fineMesh = fineElectricMass ∧
    (1/2 : ℚ) • magneticMass fineMesh = fineMagneticMass ∧ curlMatrix fineMesh = fineCurl := by
  obtain ⟨he, hb, hc⟩ := RemeshingWhitneyNoDwellGeometry.fine_assembly
  rw [he, hb, hc]
  decide +kernel

/-- The native physical masses, incidence curl, and flux agree with the control's coordinates. -/
theorem mass_curl_flux_in_basis :
    coarseElectricBasisᵀ * coarseElectricMass * coarseElectricBasis = diagonal ![1, 18, 18] ∧
    fineElectricBasisᵀ * fineElectricMass * fineElectricBasis = diagonal ![1, 18, 18, 18, 18] ∧
    coarseMagneticMass = diagonal ![1] ∧
    fineMagneticBasisᵀ * fineMagneticMass * fineMagneticBasis = diagonal ![1, 36] ∧
    coarseCurl * coarseElectricBasis = modalCoarseCurl ∧
    fineCurl * fineElectricBasis = fineMagneticBasis * modalFineCurl ∧
    fineFlux * fineMagneticBasis = modalFineFlux := by
  decide +kernel

def electricInclusion : Mat 5 3 := !![1, 0, 0; 0, 1, 0; 1/2, 1/2, 0; 0, 0, 1/2; 0, 0, -1/2]
def magneticInclusion : Mat 2 1 := !![1/2; 1/2]

/-- The inclusion and retained flux have their registered physical integral meanings. -/
theorem geometric_inclusion_and_flux :
    of (fun i j => affineEdgeIntegral (fineMesh.edge i) (whitneyQ coarseFace (coarseMesh.edge j))) =
      electricInclusion ∧
    of (fun i (_ : Fin 1) => magneticLift fineMesh i) = magneticInclusion ∧
    of (fun (_ : Fin 1) j => fineReadB j) = fineFlux := by
  obtain ⟨he, hb⟩ := RemeshingWhitneyNoDwellGeometry.geometric_refine
  rw [he, hb, RemeshingWhitneyNoDwellGeometry.fineReadB_eq]
  decide +kernel

def coarseGradientProjection : Mat 3 3 := !![1/2, -1/2, 0; -1/2, 1/2, 0; 0, 0, 1]

def electricProjection : Mat 3 5 :=
  !![2/3, -1/3, 2/3, 1/6, 1/6; -1/3, 2/3, 2/3, 1/6, 1/6; 0, 0, 0, 1, -1]

def electricExchange : Mat 3 5 :=
  !![2/3, -1/3, -1/3, 1/6, 1/6; -1/3, 2/3, -1/3, 1/6, 1/6; 0, 0, 0, 1, -1]

def modalRefineA : Mat 5 3 := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0]
def modalRefineB : Mat 5 3 := !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0]
def modalCoarsenA : Mat 3 5 := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0]
def modalCoarsenB : Mat 3 5 := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0]
def modalMagneticRefine : Mat 2 1 := !![1; 0]

/-- Both electric refinement labels and both electric coarsening labels intertwine
the native coordinates and the corresponding complete modal transfers. -/
theorem electric_transfers_in_basis :
    electricInclusion * coarseElectricBasis = fineElectricBasis * modalRefineA ∧
    electricInclusion * coarseGradientProjection * coarseElectricBasis = fineElectricBasis * modalRefineB ∧
    electricProjection * fineElectricBasis = coarseElectricBasis * modalCoarsenA ∧
    electricExchange * fineElectricBasis = coarseElectricBasis * modalCoarsenB := by
  decide +kernel

theorem magnetic_refinement_in_basis : magneticInclusion = fineMagneticBasis * modalMagneticRefine := by
  decide +kernel

end Max.RemeshingRecurrentObservations.Controls.Triangle

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.basis_inverses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.basis_inverses

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.adjoint_matrix_equations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.adjoint_matrix_equations

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.weighted_coarse_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.weighted_coarse_assembly

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.weighted_fine_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.weighted_fine_assembly

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.geometric_inclusion_and_flux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.geometric_inclusion_and_flux

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.mass_curl_flux_in_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.mass_curl_flux_in_basis

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.electric_transfers_in_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.electric_transfers_in_basis
