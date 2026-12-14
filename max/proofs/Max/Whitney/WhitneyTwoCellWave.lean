import Max.BackwardEuler.StaggeredLeapfrog
import Max.Whitney.WhitneyPatchPhysicalSoundness
import Max.Whitney.WhitneyPatchTwoCellMesh
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Rational wave operators for the shared directed edge and the two private edges of
`WhitneyPatchTwoCellMesh`. The magnetic field is constant on each physical cell. -/

namespace Max.WhitneyTwoCellWave

open LinearMap (BilinForm)
open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchTwoCellMesh (cells frame mesh)
open WhitneyPatchPhysicalWork (cellWorkQ targetWork targetWork_apply)

set_option autoImplicit false

abbrev EdgeField := Fin 3 → ℚ
abbrev MagneticField := Bool × Fin 3 → ℚ

/-- Signed Whitney work in the common directed edge frame, summed over both cells. -/
def massMatrix : Matrix (Fin 3) (Fin 3) ℚ := fun i j => ∑ c, cellWorkQ frame c i j

/-- Each column lists the Cartesian curl of one edge basis field on both cells. -/
def curlMatrix : Matrix (Bool × Fin 3) (Fin 3) ℚ := fun p e =>
  curlColumnQ (cells p.1) (frame.incident p.1 e) p.2

/-- The mass of a constant Cartesian component is the volume of its cell. -/
def magneticMatrix : Matrix (Bool × Fin 3) (Bool × Fin 3) ℚ :=
  diagonal fun p => volumeQ (cells p.1)

def edgeMass : BilinForm ℚ EdgeField := massMatrix.toBilin'

def magneticMass : BilinForm ℚ MagneticField := magneticMatrix.toBilin'

def curlMap : EdgeField →ₗ[ℚ] MagneticField := curlMatrix.toLin'

def stiffnessMatrix : Matrix (Fin 3) (Fin 3) ℚ := curlMatrixᵀ * magneticMatrix * curlMatrix

theorem stiffness_eq : StaggeredLeapfrog.stiffness magneticMass curlMap =
    stiffnessMatrix.toBilin' := Matrix.toBilin'_comp _ _ _

theorem massMatrix_eq : massMatrix =
    !![1/6, 1/24, 1/24; 1/24, 1/12, 0; 1/24, 0, 1/12] := by decide +kernel

/-- Rows within each cell are ordered by Cartesian component. The lower cell is `true`. -/
theorem curlMatrix_eq : curlMatrix = fun p e =>
    (if p.1 then !![0, 0, 2; 2, 0, -2; 2, 0, 0]
     else !![0, -2, 0; -2, 2, 0; 2, 0, 0]) p.2 e := by decide +kernel

theorem volume_eq (c : Bool) : volumeQ (cells c) = 1/6 := by revert c; decide +kernel

theorem magneticMatrix_eq : magneticMatrix = (1/6 : ℚ) • 1 := by decide +kernel

theorem stiffnessMatrix_eq : stiffnessMatrix =
    !![8/3, -2/3, -2/3; -2/3, 4/3, 0; -2/3, 0, 4/3] := by
  rw [stiffnessMatrix, curlMatrix_eq, magneticMatrix_eq]
  decide +kernel

theorem edgeMass_apply (x y : EdgeField) : edgeMass x y =
    (x 0 * (4 * y 0 + y 1 + y 2) + x 1 * (y 0 + 2 * y 1) + x 2 * (y 0 + 2 * y 2)) / 24 := by
  rw [edgeMass, massMatrix_eq, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_three, of_apply, Matrix.cons_val]
  ring

theorem stiffness_apply (x y : EdgeField) : StaggeredLeapfrog.stiffness magneticMass curlMap x y =
    (x 0 * (8 * y 0 - 2 * y 1 - 2 * y 2) + x 1 * (-2 * y 0 + 4 * y 1) +
      x 2 * (-2 * y 0 + 4 * y 2)) / 3 := by
  rw [stiffness_eq, stiffnessMatrix_eq, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_three, of_apply, Matrix.cons_val]
  ring

theorem magneticMass_apply (u w : MagneticField) : magneticMass u w =
    ∑ c, volumeQ (cells c) * ∑ k, u (c, k) * w (c, k) := by
  rw [magneticMass, magneticMatrix, Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]

theorem edgeMass_isPosSemidef : edgeMass.IsPosSemidef := by
  refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
  · rw [edgeMass_apply, edgeMass_apply]; ring
  · rw [edgeMass_apply]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2),
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem magneticMass_isPosSemidef : magneticMass.IsPosSemidef := by
  refine ⟨⟨fun u w => ?_⟩, ⟨fun u => ?_⟩⟩
  · simp only [magneticMass_apply, mul_comm (u _)]
  · rw [magneticMass_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (volumeQ_pos _).le
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _)

/-- The two squares measure the slack from the top generalized eigenvalue. -/
theorem slack_eq (x : EdgeField) :
    48 * edgeMass x x - StaggeredLeapfrog.stiffness magneticMass curlMap x x =
      (8/3) * ((x 0 + x 1)^2 + (x 0 + x 2)^2) := by
  rw [edgeMass_apply, stiffness_apply]
  ring

theorem stiffness_le_mass (x : EdgeField) :
    StaggeredLeapfrog.stiffness magneticMass curlMap x x ≤ 48 * edgeMass x x := by
  apply sub_nonneg.mp
  rw [slack_eq]
  positivity

/-- Inverse of the assembled edge mass in shared, upper, lower edge order. -/
def massInverse : Matrix (Fin 3) (Fin 3) ℚ := !![8, -4, -4; -4, 14, 2; -4, 2, 14]

theorem massInverse_left : massInverse * massMatrixᵀ = 1 := by rw [massMatrix_eq]; decide +kernel

theorem massInverse_right : massMatrixᵀ * massInverse = 1 := by rw [massMatrix_eq]; decide +kernel

def solveMass (r : Module.Dual ℚ EdgeField) : EdgeField :=
  massInverse *ᵥ fun i => r (Pi.single i 1)

private theorem mass_coordinates (x : EdgeField) :
    (fun i => edgeMass x (Pi.single i 1)) = massMatrixᵀ *ᵥ x := by
  funext i
  simp [edgeMass, Matrix.toBilin'_apply', Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]

theorem solveMass_leftInverse : Function.LeftInverse solveMass edgeMass := by
  intro x
  rw [solveMass, mass_coordinates, Matrix.mulVec_mulVec, massInverse_left, Matrix.one_mulVec]

theorem edgeMass_solveMass (r : Module.Dual ℚ EdgeField) : edgeMass (solveMass r) = r := by
  apply (Pi.basisFun ℚ (Fin 3)).ext
  intro i
  rw [Pi.basisFun_apply]
  have coords := mass_coordinates (solveMass r)
  rw [solveMass, Matrix.mulVec_mulVec, massInverse_right, Matrix.one_mulVec] at coords
  exact congrFun coords i

section Physical

open MeasureTheory TetrahedronMoments WhitneyPatchPhysicalCurl WhitneyPatchMeshAssembly WhitneyPatchWeakCurl
open WhitneyPatchPhysicalSoundness (targetWork_physical curlForm_physical)

abbrev realEdges (x : EdgeField) : Fin 3 → ℝ := fun e => (x e : ℝ)

/-- The rational work pairing casts to the registered work row at unit tick. -/
theorem edgeMass_eq_targetWork (x y : EdgeField) :
    (edgeMass x y : ℝ) = targetWork frame (fun _ : Unit => realEdges x) Finset.univ 1
      (realEdges y) () := by
  simp only [edgeMass, Matrix.toBilin'_apply, massMatrix, targetWork_apply, realEdges,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul, one_mul, Fintype.sum_bool, mul_add, add_mul, Finset.sum_add_distrib]

/-- The cellwise rational curl gives the Cartesian rows in the oriented real frame. -/
theorem curlMap_cast (x : EdgeField) (c : Bool) (k : Fin 3) :
    (curlMap x (c, k) : ℝ) = curlRow cells frame.incident c k (realEdges x) := by
  simp [curlMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, curlMatrix, curlRow, realEdges,
    LinearMap.sum_apply, LinearMap.smul_apply]

theorem stiffness_eq_patchCurlForm (x y : EdgeField) :
    (StaggeredLeapfrog.stiffness magneticMass curlMap x y : ℝ) =
      patchCurlForm cells frame.incident Finset.univ 1 (realEdges x) (realEdges y) := by
  simp only [StaggeredLeapfrog.stiffness_apply, magneticMass_apply, Rat.cast_sum, Rat.cast_mul,
    patchCurlForm_apply, div_one, curlMap_cast]

/-- Edge mass is the physical work integral on the certified two-cell union. -/
theorem edgeMass_physical (x y : EdgeField) :
    (edgeMass x y : ℝ) = ∫ p in meshDomain cells 1,
      field frame 1 (realEdges x) p ⬝ᵥ field frame 1 (realEdges y) p :=
  (edgeMass_eq_targetWork x y).trans (targetWork_physical frame _ 1 mesh _ ())

/-- Stiffness pairs the weak curls of the two assembled fields on the same union. -/
theorem stiffness_physical (x y : EdgeField) :
    (StaggeredLeapfrog.stiffness magneticMass curlMap x y : ℝ) = ∫ p in meshDomain cells 1,
      fieldCurl frame 1 (realEdges x) p ⬝ᵥ fieldCurl frame 1 (realEdges y) p :=
  (stiffness_eq_patchCurlForm x y).trans (curlForm_physical frame 1 mesh _ _)

/-- Assemble a cellwise Cartesian field on the physical mesh. -/
noncomputable def assembledMagnetic (u : MagneticField) : Point → Vec :=
  assemble (fun c => cellDomain (cells c) 1) (fun c _ k => (u (c, k) : ℝ))

/-- The volume-weighted magnetic mass is the assembled constant-field pairing. -/
theorem magneticMass_physical (u w : MagneticField) :
    (magneticMass u w : ℝ) = ∫ p in meshDomain cells 1, assembledMagnetic u p ⬝ᵥ assembledMagnetic w p := by
  change _ = ∫ p in domain (fun c => cellDomain (cells c) 1), _
  unfold assembledMagnetic
  rw [assembled_pairing _ (fun c => cell_compact (cells c) 1) mesh.disjoint _ _
    (fun _ => continuous_const) (fun _ => continuous_const)]
  simp only [magneticMass_apply, Rat.cast_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro c _
  have unitDomain : cellDomain (cells c) 1 = carrier (cells c) := by simp [cellDomain]
  rw [unitDomain, integral_const]
  simp [measureReal_restrict_apply, realVolume, dotProduct, smul_eq_mul]

theorem assembled_curlMap (x : EdgeField) :
    assembledMagnetic (curlMap x) = fieldCurl frame 1 (realEdges x) := by
  unfold assembledMagnetic fieldCurl
  apply congrArg (assemble _)
  funext c p k
  simp only [cellField, field_curl, inv_one, one_pow, one_mul, curlMap_cast]

/-- The assembled rational curl is the weak curl across the shared face. -/
theorem curlMap_hasWeakCurl (x : EdgeField) :
    HasWeakCurl (meshDomain cells 1) (field frame 1 (realEdges x)) (assembledMagnetic (curlMap x)) := by
  rw [assembled_curlMap]
  exact mesh.hasWeakCurl frame 1 (realEdges x)

end Physical

/--
info: 'Max.WhitneyTwoCellWave.edgeMass_isPosSemidef' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgeMass_isPosSemidef

/--
info: 'Max.WhitneyTwoCellWave.magneticMass_isPosSemidef' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms magneticMass_isPosSemidef

/--
info: 'Max.WhitneyTwoCellWave.stiffness_le_mass' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stiffness_le_mass

/--
info: 'Max.WhitneyTwoCellWave.solveMass_leftInverse' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solveMass_leftInverse

/--
info: 'Max.WhitneyTwoCellWave.edgeMass_solveMass' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgeMass_solveMass

/--
info: 'Max.WhitneyTwoCellWave.edgeMass_physical' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgeMass_physical

/--
info: 'Max.WhitneyTwoCellWave.magneticMass_physical' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms magneticMass_physical

/--
info: 'Max.WhitneyTwoCellWave.stiffness_physical' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stiffness_physical

/--
info: 'Max.WhitneyTwoCellWave.curlMap_hasWeakCurl' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curlMap_hasWeakCurl

end Max.WhitneyTwoCellWave
