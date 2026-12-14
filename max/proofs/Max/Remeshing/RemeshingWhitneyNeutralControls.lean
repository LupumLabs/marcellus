import Max.Remeshing.RemeshingNeutralPhase
import Max.Remeshing.RemeshingWhitneyCertificate
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Neutral transport on the two supplied Whitney coefficient spaces

The physical pairing uses the registered electric and magnetic mass blocks.
The two menus use the same synchronized dwell at step `1/5` with different
rectangular transfers.
-/

namespace Max.RemeshingWhitneyNeutralControls

open Matrix
open RemeshingNeutralPhase (outgoingKernels not_mem_kernel_span_of_observation)
open RemeshingWhitneyCertificate
open RemeshingWhitneyControls

set_option autoImplicit false

/-- The second column of each mass-orthogonal basis is the retained curl-free field. -/
def neutralCoordinates : (v : Mesh) → Fin (dimension v) → ℚ
  | .coarse => fun i => coarseBasis i 1
  | .fine => fun i => fineBasis i 1

noncomputable def neutral (v : Mesh) : State v := realVec (neutralCoordinates v)

/-- The electric and magnetic parts lie in the two spatial kernels at each node. -/
theorem neutral_curls :
    coarseCurl *ᵥ (fun i => neutralCoordinates .coarse (Fin.castAdd 1 i)) = 0 ∧
    coarseAdjoint *ᵥ (fun i => neutralCoordinates .coarse (Fin.natAdd 3 i)) = 0 ∧
    fineCurl *ᵥ (fun i => neutralCoordinates .fine (Fin.castAdd 2 i)) = 0 ∧
    fineAdjoint *ᵥ (fun i => neutralCoordinates .fine (Fin.natAdd 5 i)) = 0 := by decide +kernel

private theorem realVec_zero {n : ℕ} : realVec (0 : Fin n → ℚ) = 0 :=
  funext fun _ => Rat.cast_zero

private theorem real_mulVec_eq_zero {m n : ℕ} {C : Mat m n} {x : Fin n → ℚ}
    (h : C *ᵥ x = 0) : realMat C *ᵥ realVec x = 0 := by
  rw [realMat_mulVec, h, realVec_zero]

theorem neutral_real_curls :
    realMat coarseCurl *ᵥ (fun i => neutral .coarse (Fin.castAdd 1 i)) = 0 ∧
    realMat coarseAdjoint *ᵥ (fun i => neutral .coarse (Fin.natAdd 3 i)) = 0 ∧
    realMat fineCurl *ᵥ (fun i => neutral .fine (Fin.castAdd 2 i)) = 0 ∧
    realMat fineAdjoint *ᵥ (fun i => neutral .fine (Fin.natAdd 5 i)) = 0 :=
  ⟨real_mulVec_eq_zero neutral_curls.1, real_mulVec_eq_zero neutral_curls.2.1,
    real_mulVec_eq_zero neutral_curls.2.2.1, real_mulVec_eq_zero neutral_curls.2.2.2⟩

theorem neutral_dwell_coordinates :
    coarseStep (1 / 5) *ᵥ neutralCoordinates .coarse = neutralCoordinates .coarse ∧
    fineStep (1 / 5) *ᵥ neutralCoordinates .fine = neutralCoordinates .fine := by decide +kernel

theorem neutral_safe_transfer_coordinates :
    refineTransfer *ᵥ neutralCoordinates .coarse = neutralCoordinates .fine ∧
    coarsenTransfer *ᵥ neutralCoordinates .fine = neutralCoordinates .coarse := by decide +kernel

theorem neutral_unstable_transfer_coordinates :
    unstableRefine *ᵥ neutralCoordinates .coarse = neutralCoordinates .fine ∧
    unstableCoarsen *ᵥ neutralCoordinates .fine = neutralCoordinates .coarse := by decide +kernel

theorem neutral_safe_transport {v w : Mesh} (e : Edge v w) :
    action (1 / 5) v w e (neutral v) = neutral w := by
  cases e <;>
    simp only [action, toLin'_apply, neutral, realMat_mulVec, ← mulVec_mulVec,
      neutral_dwell_coordinates.1, neutral_dwell_coordinates.2,
      neutral_safe_transfer_coordinates.1, neutral_safe_transfer_coordinates.2]

theorem neutral_unstable_transport {v w : Mesh} (e : Edge v w) :
    unstableAction v w e (neutral v) = neutral w := by
  cases e with
  | coarseDwell => exact neutral_safe_transport Edge.coarseDwell
  | fineDwell => exact neutral_safe_transport Edge.fineDwell
  | refine =>
    simp only [unstableAction, unstableForwardEdge, toLin'_apply, neutral, realMat_mulVec,
      ← mulVec_mulVec, neutral_dwell_coordinates.1, neutral_unstable_transfer_coordinates.1]
  | coarsen =>
    simp only [unstableAction, unstableBackwardEdge, toLin'_apply, neutral, realMat_mulVec,
      ← mulVec_mulVec, neutral_dwell_coordinates.2, neutral_unstable_transfer_coordinates.2]

/-- The real bilinear form of the registered electric and magnetic masses. -/
noncomputable def mass : (v : Mesh) → LinearMap.BilinForm ℝ (State v)
  | .coarse => (realMat coarseH).toBilin'
  | .fine => (realMat fineH).toBilin'

private theorem block_mass_apply {e b : ℕ} (M : Mat e e) (N : Mat b b)
    (x y : Fin (e + b) → ℝ) :
    (realMat (blockDiagonal M N)).toBilin' x y =
      (realMat M).toBilin' (fun i => x (Fin.castAdd b i)) (fun i => y (Fin.castAdd b i)) +
      (realMat N).toBilin' (fun i => x (Fin.natAdd e i)) (fun i => y (Fin.natAdd e i)) := by
  unfold RemeshingWhitneyControls.blockDiagonal blocks
  simp only [toBilin'_apply, Fin.sum_univ_add, realMat, map_apply, reindex_apply,
    submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, map_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]

theorem coarse_mass_blocks (x y : State .coarse) :
    mass .coarse x y =
      (realMat coarseElectricMass).toBilin' (fun i => x (Fin.castAdd 1 i))
        (fun i => y (Fin.castAdd 1 i)) +
      (realMat coarseMagneticMass).toBilin' (fun i => x (Fin.natAdd 3 i))
        (fun i => y (Fin.natAdd 3 i)) :=
  block_mass_apply coarseElectricMass coarseMagneticMass x y

theorem fine_mass_blocks (x y : State .fine) :
    mass .fine x y =
      (realMat fineElectricMass).toBilin' (fun i => x (Fin.castAdd 2 i))
        (fun i => y (Fin.castAdd 2 i)) +
      (realMat fineMagneticMass).toBilin' (fun i => x (Fin.natAdd 5 i))
        (fun i => y (Fin.natAdd 5 i)) :=
  block_mass_apply fineElectricMass fineMagneticMass x y

theorem mass_self_eq_physical (v : Mesh) (x : State v) : mass v x x = physical v x := by
  cases v <;> apply toBilin'_apply'

private theorem neutral_unit_coordinates :
    squaredEnergy coarseH (neutralCoordinates .coarse) = 1 ∧
    squaredEnergy fineH (neutralCoordinates .fine) = 1 := by decide +kernel

theorem neutral_unit (v : Mesh) : physical v (neutral v) = 1 := by
  cases v <;> simp only [physical, neutral, squaredEnergy_realVec, neutral_unit_coordinates.1,
    neutral_unit_coordinates.2, Rat.cast_one]

theorem neutral_ne_zero (v : Mesh) : neutral v ≠ 0 := by
  intro hz
  have h := neutral_unit v
  rw [← mass_self_eq_physical, hz, map_zero] at h
  exact zero_ne_one h

/-- The physical row of the neutral field is the reported Whitney observation divided by six. -/
theorem neutral_mass_rows :
    replicateRow (Fin 1) (neutralCoordinates .coarse) * coarseH = (1 / 6 : ℚ) • coarseObservation ∧
    replicateRow (Fin 1) (neutralCoordinates .fine) * fineH = (1 / 6 : ℚ) • fineObservation :=
  by decide +kernel

def observation : (v : Mesh) → Mat 1 (dimension v)
  | .coarse => coarseObservation
  | .fine => fineObservation

/-- The measured quantity is the physical mass pairing against the unit neutral field. -/
noncomputable def neutralPairing (v : Mesh) : State v →ₗ[ℝ] ℝ := mass v (neutral v)

private theorem real_mass_row {n : ℕ} {H : Mat n n} {q : Fin n → ℚ} {O : Mat 1 n}
    (row : replicateRow (Fin 1) q * H = (1 / 6 : ℚ) • O) (x : Fin n → ℝ) :
    (realMat H).toBilin' (realVec q) x = (1 / 6 : ℝ) * ((realMat O) *ᵥ x) 0 := by
  have rowR : replicateRow (Fin 1) (realVec q) * realMat H = (1 / 6 : ℝ) • realMat O := by
    change realMat (replicateRow (Fin 1) q) * realMat H = _
    rw [← realMat_mul, row]
    ext i j
    simp only [realMat, map_apply, Matrix.smul_apply, smul_eq_mul, Rat.coe_castHom,
      Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [toBilin'_apply']
  change (replicateRow (Fin 1) (realVec q) *ᵥ (realMat H *ᵥ x)) 0 = _
  simp only [mulVec_mulVec, rowR, smul_mulVec, Pi.smul_apply, smul_eq_mul]

theorem neutral_pairing_observation (v : Mesh) (x : State v) :
    neutralPairing v x = (1 / 6 : ℝ) * ((realMat (observation v)) *ᵥ x) 0 := by
  cases v with
  | coarse => exact real_mass_row neutral_mass_rows.1 x
  | fine => exact real_mass_row neutral_mass_rows.2 x

theorem neutral_pairing_self (v : Mesh) : neutralPairing v (neutral v) = 1 :=
  (mass_self_eq_physical v _).trans (neutral_unit v)

private theorem observation_after_step {m n : ℕ} {O : Mat 1 n} {P : Mat 1 m}
    {J : Mat m n} {S : Mat n n} (jump : P * J = O) (step : O * S = O) :
    P * (J * S) = O := by rw [← Matrix.mul_assoc, jump, step]

private theorem real_observation_transport {m n : ℕ} {O : Mat 1 n} {P : Mat 1 m} {A : Mat m n}
    (h : P * A = O) (x : Fin n → ℝ) :
    ((realMat P) *ᵥ ((realMat A).toLin' x)) 0 = ((realMat O) *ᵥ x) 0 := by
  rw [toLin'_apply, mulVec_mulVec, ← realMat_mul, h]

theorem neutral_pairing_safe {v w : Mesh} (e : Edge v w) (x : State v) :
    neutralPairing w (action (1 / 5) v w e x) = neutralPairing v x := by
  simp only [neutral_pairing_observation]
  apply congrArg ((1 / 6 : ℝ) * ·)
  cases e with
  | coarseDwell => exact real_observation_transport fifth_steps_preserve_observation.1 x
  | fineDwell => exact real_observation_transport fifth_steps_preserve_observation.2 x
  | refine => exact real_observation_transport (observation_after_step
      safe_transfer_identities.2.2.2.2.1 fifth_steps_preserve_observation.1) x
  | coarsen => exact real_observation_transport (observation_after_step
      safe_transfer_identities.2.2.2.2.2 fifth_steps_preserve_observation.2) x

theorem neutral_pairing_unstable {v w : Mesh} (e : Edge v w) (x : State v) :
    neutralPairing w (unstableAction v w e x) = neutralPairing v x := by
  simp only [neutral_pairing_observation]
  apply congrArg ((1 / 6 : ℝ) * ·)
  cases e with
  | coarseDwell => exact real_observation_transport fifth_steps_preserve_observation.1 x
  | fineDwell => exact real_observation_transport fifth_steps_preserve_observation.2 x
  | refine => exact real_observation_transport (observation_after_step
      unstable_transfer_identities.2.2.1 fifth_steps_preserve_observation.1) x
  | coarsen => exact real_observation_transport (observation_after_step
      unstable_transfer_identities.2.2.2 fifth_steps_preserve_observation.2) x

/-- The physical pairing detects the neutral field at each mesh in either menu. -/
theorem neutral_not_mem_outgoing_kernel_span (v : Mesh) :
    neutral v ∉ Submodule.span ℝ (outgoingKernels (action (1 / 5)) v) ∧
    neutral v ∉ Submodule.span ℝ (outgoingKernels unstableAction v) := by
  have seen : neutralPairing v (neutral v) ≠ 0 := by
    rw [neutral_pairing_self]
    exact one_ne_zero
  exact ⟨not_mem_kernel_span_of_observation _ neutralPairing v (neutral v) seen
      (fun _ e x => neutral_pairing_safe e x),
    not_mem_kernel_span_of_observation _ neutralPairing v (neutral v) seen
      (fun _ e x => neutral_pairing_unstable e x)⟩

/-- The fourth fine basis column is curl-free and both coarsenings delete it. -/
def fineDeletedCoordinates : Fin 7 → ℚ := fun i => fineBasis i 3

noncomputable def fineDeleted : State .fine := realVec fineDeletedCoordinates

private theorem fine_deleted_coordinates :
    squaredEnergy fineH fineDeletedCoordinates = 1 ∧
    fineStep (1 / 5) *ᵥ fineDeletedCoordinates = fineDeletedCoordinates ∧
    coarsenTransfer *ᵥ fineDeletedCoordinates = 0 ∧
    unstableCoarsen *ᵥ fineDeletedCoordinates = 0 := by decide +kernel

theorem fine_deleted_unit : physical .fine fineDeleted = 1 := by
  simp only [physical, fineDeleted, squaredEnergy_realVec, fine_deleted_coordinates.1, Rat.cast_one]

theorem fine_deleted_ne_zero : fineDeleted ≠ 0 := by
  intro hz
  have h := fine_deleted_unit
  rw [← mass_self_eq_physical, hz, map_zero] at h
  exact zero_ne_one h

theorem fine_deleted_dwell : action (1 / 5) .fine .fine .fineDwell fineDeleted = fineDeleted := by
  simp only [action, toLin'_apply, fineDeleted, realMat_mulVec, fine_deleted_coordinates.2.1]

theorem fine_deleted_outgoing :
    action (1 / 5) .fine .coarse .coarsen fineDeleted = 0 ∧
    unstableAction .fine .coarse .coarsen fineDeleted = 0 := by
  constructor <;>
    simp only [action, unstableAction, unstableBackwardEdge, toLin'_apply, fineDeleted,
      realMat_mulVec, ← mulVec_mulVec, fine_deleted_coordinates.2.1,
      fine_deleted_coordinates.2.2.1, fine_deleted_coordinates.2.2.2, realVec_zero]

theorem fine_deleted_mem_outgoing :
    fineDeleted ∈ outgoingKernels (action (1 / 5)) .fine ∧
    fineDeleted ∈ outgoingKernels unstableAction .fine :=
  ⟨⟨.coarse, .coarsen, fine_deleted_outgoing.1⟩, ⟨.coarse, .coarsen, fine_deleted_outgoing.2⟩⟩

theorem fine_deleted_pairing : neutralPairing .fine fineDeleted = 0 := by
  rw [← neutral_pairing_safe Edge.coarsen, fine_deleted_outgoing.1, map_zero]

/-- The adverse reverse edge increases phase energy within the zero-pairing subspaces. -/
theorem unstable_phase_increase_in_complement :
    let x := realVec reverseEdgeProbe
    let y := unstableAction .fine .coarse .coarsen x
    neutralPairing .fine x = 0 ∧ neutralPairing .coarse y = 0 ∧
      phase (1 / 5) .fine x < phase (1 / 5) .coarse y := by
  dsimp only
  have row : fineObservation *ᵥ reverseEdgeProbe = 0 := by decide +kernel
  have hx : neutralPairing .fine (realVec reverseEdgeProbe) = 0 := by
    rw [neutral_pairing_observation .fine]
    change (1 / 6 : ℝ) * ((realMat fineObservation) *ᵥ realVec reverseEdgeProbe) 0 = 0
    rw [realMat_mulVec, row, realVec_zero, Pi.zero_apply, mul_zero]
  exact ⟨hx, (neutral_pairing_unstable Edge.coarsen _).trans hx,
    unstable_reverse_edge_increases_real_phase⟩

/-- The canonical safe coarsening deletes the same fine probe after the same dwell. -/
theorem safe_coarsen_deletes_phase_probe :
    action (1 / 5) .fine .coarse .coarsen (realVec reverseEdgeProbe) = 0 ∧
      phase (1 / 5) .fine (realVec reverseEdgeProbe) = (7 / 25 : ℝ) := by
  constructor
  · have deleted : coarsenTransfer *ᵥ fineHighElectric = 0 := by decide +kernel
    simp only [action, toLin'_apply, realMat_mulVec, ← mulVec_mulVec, reverse_edge_probe_arrives,
      deleted, realVec_zero]
  · have energy : squaredEnergy (fineQ (1 / 5)) reverseEdgeProbe = 7 / 25 := by decide +kernel
    simp only [phase, squaredEnergy_realVec, energy, Rat.cast_div, Rat.cast_ofNat]

end Max.RemeshingWhitneyNeutralControls

/-- info: 'Max.RemeshingWhitneyNeutralControls.neutral_real_curls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.neutral_real_curls

/-- info: 'Max.RemeshingWhitneyNeutralControls.coarse_mass_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.coarse_mass_blocks

/-- info: 'Max.RemeshingWhitneyNeutralControls.fine_mass_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.fine_mass_blocks

/-- info: 'Max.RemeshingWhitneyNeutralControls.neutral_safe_transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.neutral_safe_transport

/-- info: 'Max.RemeshingWhitneyNeutralControls.neutral_unstable_transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.neutral_unstable_transport

/-- info: 'Max.RemeshingWhitneyNeutralControls.neutral_not_mem_outgoing_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.neutral_not_mem_outgoing_kernel_span

/-- info: 'Max.RemeshingWhitneyNeutralControls.fine_deleted_mem_outgoing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.fine_deleted_mem_outgoing

/-- info: 'Max.RemeshingWhitneyNeutralControls.unstable_phase_increase_in_complement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.unstable_phase_increase_in_complement

/-- info: 'Max.RemeshingWhitneyNeutralControls.safe_coarsen_deletes_phase_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNeutralControls.safe_coarsen_deletes_phase_probe
