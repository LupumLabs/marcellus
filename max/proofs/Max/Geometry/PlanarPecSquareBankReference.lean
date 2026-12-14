import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Max.Whitney.WhitneyWriteHaloControlsMatrix

/-! # Physical reference for the planar PEC square bank

The original coordinates are the line integrals on the eight increasing free edges and the
oriented fluxes on the eight counterclockwise triangles. The chart drops one electric and one
magnetic pivot. The fixed coarse observation orders the diagonal line integral, the lower-right
triangle flux, and the upper-left triangle flux.
-/

namespace Max.PlanarPecSquareBankReference

open Matrix
open RemeshingWhitneyControls (Mat blockDiagonal blocks pullback realMat realMat_mul realMat_one)
open RemeshingWhitneyNoDwellGeometry (PointQ)
open WhitneyWriteHaloControlsGeometry
open WhitneyWriteHaloControlsMatrix (realMat_pullback realMat_transpose
  realPosDef_of_unit_upper_factor)

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private theorem blocks_mul {m n p q r s : ℕ} (A : Mat m p) (B : Mat m q) (C : Mat n p)
    (D : Mat n q) (E : Mat p r) (F : Mat p s) (G : Mat q r) (H : Mat q s) :
    blocks A B C D * blocks E F G H =
      blocks (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  simp only [blocks, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

private theorem blocks_transpose {m n p q : ℕ} (A : Mat m p) (B : Mat m q) (C : Mat n p)
    (D : Mat n q) : (blocks A B C D)ᵀ = blocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp only [blocks, transpose_reindex, fromBlocks_transpose]

private theorem blocks_add {m n p q : ℕ} (A E : Mat m p) (B F : Mat m q) (C G : Mat n p)
    (D H : Mat n q) : blocks A B C D + blocks E F G H = blocks (A + E) (B + F) (C + G) (D + H) := by
  rw [blocks, blocks, blocks, ← fromBlocks_add]
  rfl

def fine : Mesh 9 8 8 :=
  ⟨![(0, 0), (1/2, 0), (1, 0), (0, 1/2), (1/2, 1/2), (1, 1/2), (0, 1), (1/2, 1), (1, 1)],
   ![(0, 4), (1, 4), (1, 5), (3, 4), (3, 7), (4, 5), (4, 7), (4, 8)],
   ![![0, 1, 4], ![0, 4, 3], ![1, 2, 5], ![1, 5, 4],
     ![3, 4, 7], ![3, 7, 6], ![4, 5, 8], ![4, 8, 7]], fun _ => 1⟩

def coarse : Mesh 4 1 2 :=
  ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ![(0, 3)], ![![0, 1, 3], ![0, 3, 2]], fun _ => 1⟩

private abbrev squareBoundary (p q : PointQ) : Prop :=
  (p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1)) ∨ (p.2 = q.2 ∧ (p.2 = 0 ∨ p.2 = 1))

theorem fine_pec_edges : ∀ a b : Fin 9,
    (∃ i, fine.edge i = (a, b)) ↔
      a < b ∧ (∃ t, boundaryEntry (fine.face t) (a, b) ≠ 0) ∧
        ¬ squareBoundary (fine.vertex a) (fine.vertex b) := by decide +kernel

theorem cell_orientations : (∀ i, triangleDet (facePoints fine i) = 1/4) ∧
    (∀ i, triangleDet (facePoints coarse i) = 1) := by decide +kernel

/-- The off-diagonal entries are the two pairs of interior legs in a common cell. -/
private def electricBlock (diagonalEdge leg coupling : ℚ) : Mat 8 8 :=
  of fun i j =>
    if i = j then
      if (fine.edge i).2.val = (fine.edge i).1.val + 4 then diagonalEdge else leg
    else if (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨ (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) then
      coupling
    else 0

def electricEntries : Mat 8 8 := electricBlock (1/3) (2/3) (-1/6)
def electricInverse : Mat 8 8 := electricBlock 3 (8/5) (2/5)
def magneticEntries : Mat 8 8 := diagonal fun _ => 8

def curlEntries : Mat 8 8 :=
  !![-1, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, -1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0, 0;
     0, -1, 1, 0, 0, -1, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, -1, 1]

theorem original_assembly : electricMass fine = electricEntries ∧
    magneticMass fine 1 = magneticEntries ∧ curl fine = curlEntries := by decide +kernel

theorem original_electric_inverse : electricEntries * electricInverse = 1 := by decide +kernel

def originalMass : Mat 16 16 := blockDiagonal electricEntries magneticEntries

private def electricAdjoint : Mat 8 8 := electricInverse * curlEntriesᵀ * magneticEntries

def originalGenerator : Mat 16 16 :=
  blocks 0 electricAdjoint (-curlEntries) 0

theorem original_mass_physical :
    originalMass = blockDiagonal (electricMass fine) (magneticMass fine 1) := by
  rw [original_assembly.1, original_assembly.2.1]
  rfl

/-- The electric drift is the adjoint of signed curl in the original masses. -/
theorem original_generator_physical :
    originalGenerator = blocks 0 (electricInverse * (curl fine)ᵀ * magneticMass fine 1)
      (-curl fine) 0 ∧ electricMass fine * electricInverse = 1 := by
  rw [original_assembly.1, original_assembly.2.1, original_assembly.2.2]
  exact ⟨rfl, original_electric_inverse⟩

private def centerHat (v : Fin 9) : ℚ := if v = 4 then 1 else 0

def centerGradient : Mat 8 1 := of fun i _ => centerHat (fine.edge i).2 - centerHat (fine.edge i).1

private def electricConstraint : Mat 1 8 := !![1/3, 5/6, 0, 5/6, 0, -5/6, -5/6, -1/3]
private def magneticConstraint : Mat 1 8 := of fun _ _ => 1

def constraints : Mat 2 16 := blocks electricConstraint 0 0 magneticConstraint

theorem relative_constraints :
    constraints = blocks (centerGradientᵀ * electricMass fine) 0 0 magneticConstraint ∧
      curl fine * centerGradient = 0 ∧ magneticConstraint * curl fine = 0 := by
  rw [original_assembly.1, original_assembly.2.2]
  decide +kernel

private def retained : Mat 7 8 := of fun i j => if j.val = i.val + 1 then 1 else 0
private def electricPivot : Mat 1 7 := !![-5/2, 0, -5/2, 0, 5/2, 5/2, 1]
private def electricChart : Mat 8 7 := of fun i j =>
  if i = 0 then electricPivot 0 j else retainedᵀ i j
private def magneticChart : Mat 8 7 := of fun i j => if i = 0 then -1 else retainedᵀ i j

def chart : Mat 16 14 := blockDiagonal electricChart magneticChart
def selector : Mat 14 16 := blockDiagonal retained retained

private def pivotLift : Mat 16 2 := of fun i j =>
  if i = 0 ∧ j = 0 then 3 else if i = 8 ∧ j = 1 then 1 else 0

theorem chart_split : constraints * chart = 0 ∧ selector * chart = 1 ∧
    chart * selector + pivotLift * constraints = 1 := by decide +kernel

private def electricChartMass : Mat 7 7 :=
  !![11/4, 0, 25/12, 0, -9/4, -25/12, -5/6;
     0, 1/3, 0, 0, 0, 0, 0;
     25/12, 0, 11/4, 0, -25/12, -9/4, -5/6;
     0, 0, 0, 1/3, 0, 0, 0;
     -9/4, 0, -25/12, 0, 11/4, 25/12, 5/6;
     -25/12, 0, -9/4, 0, 25/12, 11/4, 5/6;
     -5/6, 0, -5/6, 0, 5/6, 5/6, 2/3]

private def magneticChartMass : Mat 7 7 := of fun i j => if i = j then 16 else 8

def mass : Mat 14 14 := blockDiagonal electricChartMass magneticChartMass

private def electricChartInverse : Mat 7 7 :=
  !![27/20, 0, -1/4, 0, 13/20, 1/4, 1/4;
     0, 3, 0, 0, 0, 0, 0;
     -1/4, 0, 27/20, 0, 1/4, 13/20, 1/4;
     0, 0, 0, 3, 0, 0, 0;
     13/20, 0, 1/4, 0, 27/20, -1/4, -1/4;
     1/4, 0, 13/20, 0, -1/4, 27/20, -1/4;
     1/4, 0, 1/4, 0, -1/4, -1/4, 11/4]

def inverseMass : Mat 14 14 :=
  blockDiagonal electricChartInverse (of fun i j : Fin 7 => if i = j then 7/64 else -1/64)

private def electricDrift : Mat 7 7 :=
  !![-64/5, -64/5, -144/5, -64/5, -64/5, -48/5, -64/5;
     0, -24, 24, 0, 0, 0, 0;
     -64/5, 0, 0, 16, 0, 0, -16/5;
     0, 0, 0, -24, 24, 0, 0;
     -16/5, -16/5, -96/5, -16/5, -16/5, 48/5, -16/5;
     -16/5, 0, 0, 16, 0, 0, -64/5;
     0, 0, 0, 0, 0, -24, 24]

private def magneticDrift : Mat 7 7 :=
  !![5/2, 0, 7/2, 0, -5/2, -5/2, -1;
     0, 1, 0, 0, 0, 0, 0;
     1, -1, 0, 0, 1, 0, 0;
     0, 0, -1, 1, 0, -1, 0;
     0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, -1, 0, 1;
     0, 0, 0, 0, 0, 1, -1]

def generator : Mat 14 14 := blocks 0 electricDrift magneticDrift 0

private def edgeOwner : Fin 8 → Fin 2 := ![0, 0, 0, 1, 1, 0, 1, 0]
private def cellOwner : Fin 8 → Fin 2 := ![0, 1, 0, 0, 1, 1, 0, 1]

private abbrev inParent (i : Fin 2) (p : PointQ) : Prop :=
  if i = 0 then 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 else 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1

theorem parent_containment :
    (∀ i, inParent (edgeOwner i) (fine.vertex (fine.edge i).1) ∧
      inParent (edgeOwner i) (fine.vertex (fine.edge i).2)) ∧
    (∀ i j, inParent (cellOwner i) (facePoints fine i j)) := by decide +kernel

def injection : Mat 8 1 := electricInjection coarse fine edgeOwner
def fluxProjection : Mat 2 8 := fluxSum coarse fine cellOwner

private def electricProjection : Mat 1 8 := !![1/2, 3/8, 1/4, 3/8, 1/4, 3/8, 3/8, 1/2]
private def fluxEntries : Mat 2 8 := !![1, 0, 1, 1, 0, 0, 1, 0; 0, 1, 0, 0, 1, 1, 0, 1]

def projection : Mat 3 16 := blockDiagonal electricProjection fluxEntries

theorem coarse_assembly : electricMass coarse = (!![1/3] : Mat 1 1) ∧
    magneticMass coarse 1 = diagonal (fun _ => 2) ∧
    injection = !![1/2; 1/4; 1/4; 1/4; 1/4; 1/4; 1/4; 1/2] ∧
    fluxProjection = fluxEntries := by decide +kernel

theorem projection_physical : projection = blockDiagonal electricProjection fluxProjection ∧
    electricMass coarse * electricProjection = injectionᵀ * electricMass fine ∧
    magneticMass coarse 1 * fluxProjection =
      (magneticInjection coarse fine cellOwner)ᵀ * magneticMass fine 1 := by
  rw [original_assembly.1, original_assembly.2.1, coarse_assembly.1, coarse_assembly.2.1,
    coarse_assembly.2.2.1, coarse_assembly.2.2.2]
  decide +kernel

private def electricOutput : Mat 1 7 := !![-7/8, 1/4, -7/8, 1/4, 13/8, 13/8, 1]
private def fluxOutput : Mat 2 7 := !![-1, 0, 0, -1, -1, 0, -1; 1, 0, 0, 1, 1, 0, 1]

def output : Mat 3 14 := blockDiagonal electricOutput fluxOutput

theorem mass_pullback : mass = pullback chart originalMass := by decide +kernel
theorem mass_inverse : mass * inverseMass = 1 := by decide +kernel

theorem generator_intertwines : originalGenerator * chart = chart * generator := by
  have electric : electricAdjoint * magneticChart = electricChart * electricDrift := by decide +kernel
  have magnetic : (-curlEntries) * electricChart = magneticChart * magneticDrift := by decide +kernel
  unfold originalGenerator chart generator RemeshingWhitneyControls.blockDiagonal
  rw [blocks_mul (0 : Mat 8 8), blocks_mul electricChart]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, electric, magnetic]

theorem generator_mass_skew : generatorᵀ * mass + mass * generator = 0 := by
  have electric : magneticDriftᵀ * magneticChartMass + electricChartMass * electricDrift = 0 :=
    by decide +kernel
  have magnetic : electricDriftᵀ * electricChartMass + magneticChartMass * magneticDrift = 0 :=
    by decide +kernel
  unfold generator mass RemeshingWhitneyControls.blockDiagonal
  rw [blocks_transpose (0 : Mat 7 7)]
  simp only [transpose_zero]
  rw [blocks_mul (0 : Mat 7 7), blocks_mul electricChartMass, blocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, electric, magnetic]
  rw [blocks, fromBlocks_zero]
  rfl

theorem output_pullback : output = projection * chart := by
  have electric : electricProjection * electricChart = electricOutput := by decide +kernel
  have magnetic : fluxEntries * magneticChart = fluxOutput := by decide +kernel
  unfold output projection chart RemeshingWhitneyControls.blockDiagonal
  rw [blocks_mul electricProjection]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, electric, magnetic]

theorem referenceIdentities : mass = pullback chart originalMass ∧ mass * inverseMass = 1 ∧
    originalGenerator * chart = chart * generator ∧ generatorᵀ * mass + mass * generator = 0 ∧
    output = projection * chart :=
  ⟨mass_pullback, mass_inverse, generator_intertwines, generator_mass_skew, output_pullback⟩

private theorem realMat_add {m n : ℕ} (A B : Mat m n) :
    realMat (A + B) = realMat A + realMat B := by
  ext i j
  exact Rat.cast_add _ _

private theorem realMat_zero {m n : ℕ} : realMat (0 : Mat m n) = 0 := by
  ext i j
  exact Rat.cast_zero

theorem original_mass_skew :
    originalGeneratorᵀ * originalMass + originalMass * originalGenerator = 0 := by
  have electric : (-curlEntries)ᵀ * magneticEntries + electricEntries * electricAdjoint = 0 :=
    by decide +kernel
  have magnetic : electricAdjointᵀ * electricEntries + magneticEntries * (-curlEntries) = 0 :=
    by decide +kernel
  unfold originalGenerator originalMass RemeshingWhitneyControls.blockDiagonal
  rw [blocks_transpose (0 : Mat 8 8)]
  simp only [transpose_zero]
  rw [blocks_mul (0 : Mat 8 8), blocks_mul electricEntries, blocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, electric, magnetic]
  rw [blocks, fromBlocks_zero]
  rfl

theorem original_mass_skew_real :
    (realMat originalGenerator)ᵀ * realMat originalMass + realMat originalMass *
      realMat originalGenerator = 0 := by
  rw [← realMat_transpose, ← realMat_mul, ← realMat_mul, ← realMat_add,
    original_mass_skew, realMat_zero]

theorem referenceIdentitiesReal : realMat mass = pullback (realMat chart) (realMat originalMass) ∧
    realMat mass * realMat inverseMass = 1 ∧
    realMat originalGenerator * realMat chart = realMat chart * realMat generator ∧
    (realMat generator)ᵀ * realMat mass + realMat mass * realMat generator = 0 ∧
    realMat output = realMat projection * realMat chart := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mass_pullback, realMat_pullback]
  · rw [← realMat_mul, mass_inverse, realMat_one]
  · rw [← realMat_mul, ← realMat_mul, generator_intertwines]
  · rw [← realMat_transpose, ← realMat_mul, ← realMat_mul, ← realMat_add,
      generator_mass_skew, realMat_zero]
  · rw [output_pullback, realMat_mul]

theorem chart_split_real : realMat constraints * realMat chart = 0 ∧
    realMat selector * realMat chart = 1 ∧
    realMat chart * realMat selector + realMat pivotLift * realMat constraints = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← realMat_mul, chart_split.1, realMat_zero]
  · rw [← realMat_mul, chart_split.2.1, realMat_one]
  · rw [← realMat_mul, ← realMat_mul, ← realMat_add, chart_split.2.2, realMat_one]

theorem chart_left_inverse (x : Fin 14 → ℝ) :
    realMat selector *ᵥ (realMat chart *ᵥ x) = x := by
  rw [mulVec_mulVec, chart_split_real.2.1, one_mulVec]

theorem chart_complete (x : Fin 16 → ℝ) (hx : realMat constraints *ᵥ x = 0) :
    realMat chart *ᵥ (realMat selector *ᵥ x) = x := by
  have h := congrArg (fun A : Matrix (Fin 16) (Fin 16) ℝ => A *ᵥ x) chart_split_real.2.2
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec] using h

private def originalUpper : Mat 16 16 := of fun i j =>
  if i = j then 1 else if (i = 1 ∧ j = 5) ∨ (i = 3 ∧ j = 6) then -1/4 else 0

private def originalWeights : Fin 16 → ℚ :=
  ![1/3, 2/3, 1/3, 2/3, 1/3, 5/8, 5/8, 1/3, 8, 8, 8, 8, 8, 8, 8, 8]

theorem original_mass_posDef : (realMat originalMass).PosDef :=
  realPosDef_of_unit_upper_factor (U := originalUpper) (d := originalWeights)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mass_posDef : (realMat mass).PosDef := by
  have injective : Function.Injective (fun x => realMat chart *ᵥ x) := by
    intro x y h
    simpa only [chart_left_inverse] using congrArg (fun v => realMat selector *ᵥ v) h
  rw [referenceIdentitiesReal.1]
  simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
    original_mass_posDef.conjTranspose_mul_mul_same injective

end Max.PlanarPecSquareBankReference

/-- info: 'Max.PlanarPecSquareBankReference.referenceIdentitiesReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarPecSquareBankReference.referenceIdentitiesReal

/-- info: 'Max.PlanarPecSquareBankReference.mass_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarPecSquareBankReference.mass_posDef
