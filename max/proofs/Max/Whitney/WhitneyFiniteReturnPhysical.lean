import Max.Whitney.WhitneyFanSpace
import Max.Whitney.WhitneyFiniteReturnControls

/-! # The finite-return counterexample on the square Whitney fans

The finite rational witness is expressed in the active field coordinates of the certified
Whitney tables. Its 72 projections take place in the spans of the full Whitney edge fields.
-/

namespace Max.WhitneyFiniteReturnPhysical

open Matrix
open FanCenterGain (comb)
open FanConstantOne (block mesh)
open FanConstantOneData (middleGram middleLoad)
open PlanarL2 (Plane)
open RemeshingProjectionCycle (Projection wordMap wordMap_append wordMap_cons word_loss loss)
open WhitneyFanGeometry (activeField box commonSpace read tables activeField_orthogonal)
open WhitneyFanSpace (whitneySpace whitneySpace_eq)
open WhitneyFiniteReturnControls
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The five blocks and center load of the finite-return benchmark in the certified table. -/
theorem benchmark_tables :
    G0 = block middleGram 0 0 ∧ G1 = block middleGram 1 1 ∧ G3 = block middleGram 3 3 ∧
    G10 = block middleGram 1 0 ∧ G30 = block middleGram 3 0 ∧ f = middleLoad := by
  decide +kernel

theorem witness_eq_sharpZ : witness = FanCenterGain.sharpZ := by
  decide +kernel

noncomputable section

local instance whitneySpaceHasOrthogonalProjection (i : Fin 4) :
    (whitneySpace i).HasOrthogonalProjection := by
  rw [← whitneySpace_eq]
  infer_instance

/-- Orthogonal projection onto the span of the Whitney edge fields of fan `i`. -/
def fanProjection (i : Fin 4) : Projection (Plane box) := Projection.ofSubmodule (whitneySpace i)

theorem fanProjection_eq_mesh (i : Fin 4) :
    fanProjection i = mesh commonSpace activeField i := by
  unfold fanProjection mesh
  congr 1
  exact (whitneySpace_eq i).symm

private theorem center_gram (k l : Fin 5) :
    ⟪activeField 0 k, activeField 0 l⟫_ℝ = G0 k l := by
  rw [benchmark_tables.1]
  exact tables.gram 0 k l

private theorem project_comb {s t : Fin 4} {G B A : Gram}
    (gram : ∀ k l, ⟪activeField t k, activeField t l⟫_ℝ = G k l)
    (cross : ∀ k l, ⟪activeField t k, activeField s l⟫_ℝ = B k l)
    (rows : G * A = B) (x : Coordinates) :
    fanProjection t (comb activeField s x) = comb activeField t (A *ᵥ x) := by
  rw [fanProjection_eq_mesh]
  exact FanConstantOne.mesh_sum commonSpace activeField_orthogonal gram cross
    (by rw [Matrix.mulVec_mulVec, rows])

private theorem excursion_action {i : Fin 4} {G B Aout Aback : Gram}
    (gram : ∀ k l, ⟪activeField i k, activeField i l⟫_ℝ = G k l)
    (cross : ∀ k l, ⟪activeField i k, activeField 0 l⟫_ℝ = B k l)
    (outRows : G * Aout = B) (backRows : G0 * Aback = Bᵀ) (x : Coordinates) :
    fanProjection 0 (fanProjection i (comb activeField 0 x)) =
      comb activeField 0 ((Aback * Aout) *ᵥ x) := by
  have reverse (k l : Fin 5) : ⟪activeField 0 k, activeField i l⟫_ℝ = Bᵀ k l :=
    (real_inner_comm _ _).trans (cross l k)
  rw [project_comb gram cross outRows, project_comb center_gram reverse backRows,
    Matrix.mulVec_mulVec]

private theorem excursion_one (x : Coordinates) :
    fanProjection 0 (fanProjection 1 (comb activeField 0 x)) =
      comb activeField 0 (U1 *ᵥ x) := by
  rw [U1, transfer_matrices.2.1, transfer_matrices.1]
  apply excursion_action (G := G1) (B := G10) ?_ ?_ transfer_rows.1 transfer_rows.2.1
  · rw [benchmark_tables.2.1]
    exact tables.gram 1
  · rw [benchmark_tables.2.2.2.1]
    simpa only [zero_add] using tables.cross 0

private theorem excursion_three (x : Coordinates) :
    fanProjection 0 (fanProjection 3 (comb activeField 0 x)) =
      comb activeField 0 (U3 *ᵥ x) := by
  rw [U3, transfer_matrices.2.2.2, transfer_matrices.2.2.1]
  apply excursion_action (G := G3) (B := G30) ?_ ?_ transfer_rows.2.2.1 transfer_rows.2.2.2
  · rw [benchmark_tables.2.2.1]
    exact tables.gram 3
  · rw [benchmark_tables.2.2.2.2.1]
    exact FanConstantOne.inner_adjacent tables FanConstantOne.middle_symm
      (Or.inr (by decide : (0 : Fin 4) = 3 + 1))

private def excursionTargets (i : Fin 4) : ℕ → List (Fin 4)
  | 0 => []
  | n + 1 => i :: 0 :: excursionTargets i n

/-- Targets in chronological order, starting from fan 0. -/
def returnTargets : List (Fin 4) := excursionTargets 1 13 ++ excursionTargets 3 23

/-- Thirteen excursions through fan 1 followed by twenty-three through fan 3. -/
def physicalWord : List (Projection (Plane box)) := returnTargets.map fanProjection

theorem physicalWord_length : physicalWord.length = 72 := by
  rw [physicalWord, List.length_map]
  decide +kernel

private theorem repeated_excursions (i : Fin 4) (U : Gram)
    (step : ∀ x, fanProjection 0 (fanProjection i (comb activeField 0 x)) =
      comb activeField 0 (U *ᵥ x)) (n : ℕ) (x : Coordinates) :
    wordMap ((excursionTargets i n).map fanProjection) (comb activeField 0 x) =
      comb activeField 0 (U ^ n *ᵥ x) := by
  induction n generalizing x with
  | zero => simp [excursionTargets]
  | succ n ih =>
    simp only [excursionTargets, List.map_cons, wordMap_cons, step, ih, Matrix.mulVec_mulVec,
      pow_succ]

/-- The benchmark matrix represents the full Whitney projection word on active center inputs. -/
theorem physical_replay (x : Coordinates) :
    wordMap physicalWord (comb activeField 0 x) = comb activeField 0 (returnWord *ᵥ x) := by
  rw [physicalWord, returnTargets, List.map_append, wordMap_append,
    repeated_excursions 1 U1 excursion_one, repeated_excursions 3 U3 excursion_three,
    Matrix.mulVec_mulVec, returnWord]

/-- The benchmark's signed difference is the physical read applied to the endpoint difference. -/
theorem physical_drift (x : Coordinates) :
    ⟪read, wordMap physicalWord (comb activeField 0 x) - comb activeField 0 x⟫_ℝ =
      (signedDrift returnWord x : ℝ) := by
  simp only [physical_replay, inner_sub_right, FanCenterGain.read_comb tables,
    ← benchmark_tables.2.2.2.2.2, signedDrift_apply, Rat.cast_sub]

/-- Twice the summed projection energy loss is the full benchmark norm loss. -/
theorem physical_loss (x : Coordinates) :
    2 * loss physicalWord (comb activeField 0 x) = (fullLoss returnWord x x : ℝ) := by
  simp only [word_loss, physical_replay, ← real_inner_self_eq_norm_sq,
    FanCenterGain.inner_comb tables, ← benchmark_tables.1, fullLoss_apply, Rat.cast_sub]

/-- The fixed squared dual normalization is the squared norm of the center read projection. -/
theorem physical_eta_sq :
    ‖(Submodule.span ℝ (Set.range (activeField 0))).starProjection read‖ ^ 2 = (etaSq : ℝ) := by
  rw [FanCenterGain.center_eta_sq tables, etaSq_value]
  norm_num

/-- The witness from the limiting two-plane comparison, used here on a finite physical word. -/
def physicalWitness : Plane box := comb activeField 0 witness

theorem physical_endpoints_in_center :
    physicalWitness ∈ Submodule.span ℝ (Set.range (activeField 0)) ∧
      wordMap physicalWord physicalWitness ∈ Submodule.span ℝ (Set.range (activeField 0)) := by
  rw [physicalWitness, physical_replay]
  exact ⟨FanCenterGain.comb_mem activeField _, FanCenterGain.comb_mem activeField _⟩

/-- The 72 physical projections have positive full norm loss on the witness and violate the
proposed squared-gain bound `12033 / 10285`. -/
theorem physical_counterexample : 0 < 2 * loss physicalWord physicalWitness ∧
    (12033 / 10285 : ℝ) * ‖(Submodule.span ℝ (Set.range (activeField 0))).starProjection read‖ ^ 2 *
      (2 * loss physicalWord physicalWitness) <
      ⟪read, wordMap physicalWord physicalWitness - physicalWitness⟫_ℝ ^ 2 := by
  rw [physicalWitness, physical_loss, physical_drift, physical_eta_sq]
  have coefficient : (12033 / 10285 : ℝ) * (etaSq : ℝ) = 191 / 4180 := by
    simpa only [squaredGainThreshold, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) normalized_threshold
  rw [coefficient]
  refine ⟨Rat.cast_pos.mpr finite_counterexample.1, ?_⟩
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using
    (Rat.cast_lt (K := ℝ)).mpr finite_counterexample.2

end

end Max.WhitneyFiniteReturnPhysical

/-- info: 'Max.WhitneyFiniteReturnPhysical.physical_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnPhysical.physical_replay

/-- info: 'Max.WhitneyFiniteReturnPhysical.physical_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnPhysical.physical_counterexample
