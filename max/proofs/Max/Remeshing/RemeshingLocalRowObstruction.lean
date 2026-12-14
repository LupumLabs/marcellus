import Max.Remeshing.RemeshingWhitneyNoDwellGeometry

/-!
# An unchanged edge can rule out physical contraction

The upper right triangle is bisected. The neighboring triangle is a clockwise
quarter-turn of the original, sharing edge 01 with it. The electric energy
uses both triangles' oriented coefficient gathers in the original Whitney mass.
-/

namespace Max.RemeshingLocalRowObstruction

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat squaredEnergy)

set_option autoImplicit false

private abbrev Geometry := RemeshingWhitneyNoDwellGeometry.PointQ
private abbrev Edge := Fin 5 × Fin 5

private def vertices : Fin 5 → Geometry := ![(0, 0), (1, 0), (0, 1), (1 / 2, 1 / 2), (0, -1)]
private def neighborVertices : Fin 3 → Fin 5 := ![0, 4, 1]

private def quarterTurn (x : Geometry) : Geometry := (x.2, -x.1)

theorem neighbor_quarter_turn (i : Fin 3) :
    vertices (neighborVertices i) =
      quarterTurn (RemeshingWhitneyNoDwellGeometry.facePoint RemeshingWhitneyNoDwellGeometry.coarseFace i) := by
  revert i
  decide +kernel

private theorem quarterTurn_dot (x y : Geometry) :
    RemeshingWhitneyNoDwellGeometry.dot (quarterTurn x) (quarterTurn y) =
      RemeshingWhitneyNoDwellGeometry.dot x y := by
  simp [RemeshingWhitneyNoDwellGeometry.dot, quarterTurn, add_comm]

private def coarseEdges : Fin 5 → Edge := ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)]
private def fineEdges : Fin 7 → Edge := ![(0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)]
private def neighborEdges : Fin 3 → Edge := ![(0, 4), (0, 1), (4, 1)]

private def gather {m n : Nat} (localEdges : Fin m → Edge) (fieldEdges : Fin n → Edge) : Mat m n :=
  of fun i j => if localEdges i = fieldEdges j then 1 else
    if localEdges i = (fieldEdges j).swap then -1 else 0

private def patchEdges {e f : Nat} (mesh : RemeshingWhitneyNoDwellGeometry.Mesh e f)
    (i : Fin e) : Edge :=
  ((mesh.edge i).1.castLE (by decide), (mesh.edge i).2.castLE (by decide))

private def rightMass : Mat 3 3 :=
  (18 : ℚ) • RemeshingWhitneyNoDwellGeometry.electricMass RemeshingWhitneyNoDwellGeometry.coarseMesh

private def neighborMass : Mat 3 3 := of fun i j =>
  let face := RemeshingWhitneyNoDwellGeometry.coarseFace
  let edge := RemeshingWhitneyNoDwellGeometry.coarseMesh.edge
  let sample k v := quarterTurn (RemeshingWhitneyNoDwellGeometry.whitneyQ face (edge k)
    (RemeshingWhitneyNoDwellGeometry.facePoint face v))
  18 * RemeshingWhitneyNoDwellGeometry.affineMass face (sample i) (sample j)

theorem neighbor_mass_eq : neighborMass = rightMass := by
  ext i j
  simp [neighborMass, rightMass, RemeshingWhitneyNoDwellGeometry.electricMass,
    RemeshingWhitneyNoDwellGeometry.faceElectricMass, RemeshingWhitneyNoDwellGeometry.affineMass,
    RemeshingWhitneyNoDwellGeometry.coarseMesh, quarterTurn_dot]

private def coarseMass : Mat 5 5 :=
  pullback (gather (patchEdges RemeshingWhitneyNoDwellGeometry.coarseMesh) coarseEdges) rightMass +
    pullback (gather neighborEdges coarseEdges) neighborMass

private def fineMass : Mat 7 7 :=
  pullback (gather (patchEdges RemeshingWhitneyNoDwellGeometry.fineMesh) fineEdges)
    ((18 : ℚ) • RemeshingWhitneyNoDwellGeometry.electricMass RemeshingWhitneyNoDwellGeometry.fineMesh) +
    pullback (gather neighborEdges fineEdges) neighborMass

private theorem coarse_mass_entries :
    coarseMass = !![12, 3, 0, 3, 0; 3, 6, 0, 0, 0; 0, 0, 3, 0, 0;
      3, 0, 0, 6, 0; 0, 0, 0, 0, 3] := by
  rw [coarseMass, neighbor_mass_eq, rightMass, RemeshingWhitneyNoDwellGeometry.coarse_assembly.1]
  decide +kernel

private theorem fine_mass_entries :
    fineMass = !![9, 0, 0, 0, 0, 3, 0; 0, 3, 0, 0, 0, 0, 0; 0, 0, 12, 3, 3, 0, 0;
      0, 0, 3, 6, 0, 0, 0; 0, 0, 3, 0, 6, 0, 0; 3, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 0, 0, 3] := by
  rw [fineMass, neighbor_mass_eq, rightMass, RemeshingWhitneyNoDwellGeometry.coarse_assembly.1,
    RemeshingWhitneyNoDwellGeometry.fine_assembly.1]
  decide +kernel

noncomputable def coarseEnergy (x : Fin 5 → ℝ) : ℝ := squaredEnergy (realMat coarseMass) x
noncomputable def fineEnergy (x : Fin 7 → ℝ) : ℝ := squaredEnergy (realMat fineMass) x

private theorem coarse_energy (x : Fin 5 → ℝ) :
    coarseEnergy x = 12 * x 0 ^ 2 + 6 * x 1 ^ 2 + 3 * x 2 ^ 2 + 6 * x 3 ^ 2 + 3 * x 4 ^ 2 +
      6 * x 0 * x 1 + 6 * x 0 * x 3 := by
  rw [coarseEnergy, coarse_mass_entries]
  norm_num [realMat, Matrix.map_apply, squaredEnergy, mulVec, dotProduct, Fin.sum_univ_succ]
  rw [show (2 : Fin 4).succ = (3 : Fin 5) by decide,
    show (2 : Fin 3).succ.succ = (4 : Fin 5) by decide]
  ring

private theorem exterior_minimum (x : Fin 5 → ℝ) :
    (36 / 7 : ℝ) * x 3 ^ 2 ≤ coarseEnergy x := by
  rw [coarse_energy, show
    12 * x 0 ^ 2 + 6 * x 1 ^ 2 + 3 * x 2 ^ 2 + 6 * x 3 ^ 2 + 3 * x 4 ^ 2 +
      6 * x 0 * x 1 + 6 * x 0 * x 3 =
      (36 / 7 : ℝ) * x 3 ^ 2 + (21 / 2) * (x 0 + 2 * x 3 / 7) ^ 2 +
        6 * (x 1 + x 0 / 2) ^ 2 + 3 * x 2 ^ 2 + 3 * x 4 ^ 2 by ring]
  nlinarith only [sq_nonneg (x 0 + 2 * x 3 / 7), sq_nonneg (x 1 + x 0 / 2),
    sq_nonneg (x 2), sq_nonneg (x 4)]

private def exteriorProbe : Fin 7 → ℝ := ![-1, 0, 0, 0, 0, 3, 0]

theorem exterior_edge_registered : coarseEdges 3 = (0, 4) ∧ fineEdges 5 = (0, 4) := by decide

private theorem exteriorProbe_energy : fineEnergy exteriorProbe = 45 := by
  rw [fineEnergy, fine_mass_entries]
  norm_num [exteriorProbe, realMat, Matrix.map_apply, squaredEnergy, mulVec, dotProduct, Fin.sum_univ_succ]

/-- Copying the unchanged exterior edge 04 forces squared gain at least 36/35.
The lower bound depends only on this row, even for an output using the entire input field. -/
theorem exterior_row_gain (remap : (Fin 7 → ℝ) → Fin 5 → ℝ)
    (copied : ∀ x, remap x 3 = x 5) :
    ∃ x, 0 < fineEnergy x ∧ (36 / 35 : ℝ) * fineEnergy x ≤ coarseEnergy (remap x) := by
  refine ⟨exteriorProbe, by rw [exteriorProbe_energy]; norm_num, ?_⟩
  have cost := exterior_minimum (remap exteriorProbe)
  rw [exteriorProbe_energy]
  rw [copied, show exteriorProbe 5 = 3 by rfl] at cost
  norm_num at cost ⊢
  exact cost

private theorem fine_exterior_minimum (x : Fin 7 → ℝ) : 5 * x 5 ^ 2 ≤ fineEnergy x := by
  have energy : fineEnergy x =
      5 * x 5 ^ 2 + 9 * (x 0 + x 5 / 3) ^ 2 + 3 * x 1 ^ 2 + 9 * x 2 ^ 2 +
        6 * (x 3 + x 2 / 2) ^ 2 + 6 * (x 4 + x 2 / 2) ^ 2 + 3 * x 6 ^ 2 := by
    rw [fineEnergy, fine_mass_entries]
    norm_num [realMat, Matrix.map_apply, squaredEnergy, mulVec, dotProduct, Fin.sum_univ_succ]
    rw [show (2 : Fin 6).succ = (3 : Fin 7) by decide,
      show (2 : Fin 5).succ.succ = (4 : Fin 7) by decide,
      show (2 : Fin 4).succ.succ.succ = (5 : Fin 7) by decide,
      show (2 : Fin 3).succ.succ.succ.succ = (6 : Fin 7) by decide]
    ring
  rw [energy]
  nlinarith only [sq_nonneg (x 0 + x 5 / 3), sq_nonneg (x 1), sq_nonneg (x 2),
    sq_nonneg (x 3 + x 2 / 2), sq_nonneg (x 4 + x 2 / 2), sq_nonneg (x 6)]

private noncomputable def leastEnergyCopy : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := x 5 • ![-2 / 7, 1 / 7, 0, 1, 0]
  map_add' x y := add_smul (x 5) (y 5) _
  map_smul' a x := mul_smul a (x 5) _

/-- The lower bound is sharp for the single copied row. Other output constraints can increase it. -/
theorem exterior_row_feasible (gain : ℝ) :
    (∃ remap : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), (∀ x, remap x 3 = x 5) ∧
      ∀ x, coarseEnergy (remap x) ≤ gain * fineEnergy x) ↔
      (36 / 35 : ℝ) ≤ gain := by
  constructor
  · rintro ⟨remap, copied, bound⟩
    obtain ⟨x, positive, lower⟩ := exterior_row_gain remap copied
    exact le_of_mul_le_mul_right (lower.trans (bound x)) positive
  · intro gainBound
    refine ⟨leastEnergyCopy, fun x => ?_, fun x => ?_⟩
    · change x 5 * 1 = x 5
      exact mul_one _
    · have minEnergy := fine_exterior_minimum x
      have positive : 0 ≤ fineEnergy x := (by positivity : 0 ≤ 5 * x 5 ^ 2).trans minEnergy
      have attained : coarseEnergy (leastEnergyCopy x) = (36 / 35 : ℝ) * (5 * x 5 ^ 2) := by
        rw [coarse_energy]
        change 12 * (x 5 * (-2 / 7)) ^ 2 + 6 * (x 5 * (1 / 7)) ^ 2 + 3 * (x 5 * 0) ^ 2 +
          6 * (x 5 * 1) ^ 2 + 3 * (x 5 * 0) ^ 2 +
          6 * (x 5 * (-2 / 7)) * (x 5 * (1 / 7)) + 6 * (x 5 * (-2 / 7)) * (x 5 * 1) = _
        ring
      rw [attained]
      exact (mul_le_mul_of_nonneg_left minEnergy (by norm_num)).trans
        (mul_le_mul_of_nonneg_right gainBound positive)

end Max.RemeshingLocalRowObstruction

/-- info: 'Max.RemeshingLocalRowObstruction.exterior_row_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingLocalRowObstruction.exterior_row_gain

/-- info: 'Max.RemeshingLocalRowObstruction.exterior_row_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingLocalRowObstruction.exterior_row_feasible
