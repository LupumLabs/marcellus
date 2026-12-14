import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Max.Frontiers.MaskedPairing
import Max.Whitney.ProjectedResidual

/-! A signed omission and compatibility repair on two unit-mass atoms, with
explicit field evaluations in a nonorthogonal coordinate basis. The discrete
curl evaluations are supplied exactly. Realizing them as a continuum mesh curl
would require a separate reconstruction argument. -/

namespace Max.MaskedProjectionFixture

open MeasureTheory Matrix Max.MixedPairing Max.MaskedPairing Max.ProjectedResidual
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def physical : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1

private instance : IsFiniteMeasure physical := by
  unfold physical
  infer_instance

private def omitted : Set (Fin 2) := {0}
private def defect (x : Fin 2) : ℝ := if x = 0 then -1 else 0
private def current (i : Fin 1 → ℝ) (_ : Fin 2) : ℝ := i 0
private def field (e : Fin 2 → ℝ) (x : Fin 2) : ℝ := if x = 0 then e 0 + 2 * e 1 else -e 0
private def curl (e : Fin 2 → ℝ) (_ : Fin 2) : ℝ := e 1

private def row (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![a, b]
private def mass : Matrix (Fin 1) (Fin 1) ℝ := !![2]
private def graph : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 2, 41 / 8]
private def projector : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

private theorem integrate (f : Fin 2 → ℝ) : (∫ x, f x ∂physical) = f 0 + f 1 := by
  unfold physical
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [integral_dirac]

private theorem restricted_measure : physical.restrict omitted = Measure.dirac 0 := by
  classical
  unfold physical
  rw [Measure.restrict_add, restrict_dirac, restrict_dirac]
  norm_num [omitted]

private theorem row_action (a b : ℝ) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (row a b) i e = i 0 * (a * e 0 + b * e 1) := by
  simp [row, mixed, dotProduct, mulVec, Fin.sum_univ_two]

private theorem current_energy (i : Fin 1 → ℝ) : energy mass i = 2 * (i 0) ^ 2 := by
  simp [mass, mixed, dotProduct, mulVec]
  ring

private theorem graph_energy (e : Fin 2 → ℝ) :
    energy graph e = 2 * (e 0 + e 1) ^ 2 + (25 / 8) * (e 1) ^ 2 := by
  simp [graph, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private theorem physical_graph (e : Fin 2 → ℝ) :
    energy graph e = graphEnergy physical (3 / 4) (field e) (curl e) := by
  rw [graph_energy, graphEnergy, volumeEnergy, integrate, volumeEnergy, integrate]
  norm_num [field, curl, Real.norm_eq_abs, sq_abs]
  ring

private theorem projected_gradient (e : Fin 2 → ℝ) :
    projector *ᵥ e = ![e 0 + e 1, 0] ∧ curl (projector *ᵥ e) = fun _ => 0 := by
  have coordinates : projector *ᵥ e = ![e 0 + e 1, 0] := by
    funext k
    fin_cases k <;> norm_num [projector, dotProduct, mulVec, Fin.sum_univ_two]
  refine ⟨coordinates, ?_⟩
  rw [coordinates]
  rfl

private theorem complement (e : Fin 2 → ℝ) : (1 - projector) *ᵥ e = ![-e 1, e 1] := by
  rw [sub_mulVec, one_mulVec, (projected_gradient e).1]
  funext k
  fin_cases k <;> simp

/-- The reference row is the unmasked action of the same physical fields. -/
theorem reference_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (row 0 2) i e = ∫ x, ⟪current i x, field e x⟫_ℝ ∂physical := by
  rw [row_action, integrate]
  norm_num [current, field, Real.inner_apply]
  ring

private theorem mask_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (row (-1) (-2)) i e = masked physical omitted defect (current i) (field e) := by
  rw [row_action, masked, restricted_measure, integral_dirac]
  norm_num [current, field, defect, Real.inner_apply]
  ring

private theorem complementary_mask :
    ComponentBound (row (-1) (-2)) mass graph (1 - projector) ((2 / 5 : ℝ) ^ 2) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  let q := (1 - projector) *ᵥ e
  have magnitude : ∀ᵐ x ∂physical.restrict omitted, |defect x| ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun x => by simp only [defect]; split <;> norm_num
  have certified := masked_squared_le (j := current i) (E := field q) (a := 1 / 2)
    (b := 8 / 25) (fullCurrent := energy mass i) (fullField := energy graph q)
    MemLp.of_discrete MemLp.of_discrete StronglyMeasurable.of_discrete.aestronglyMeasurable
    zero_le_one magnitude
    (by
      rw [current_energy, volumeEnergy, integrate]
      norm_num [current, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl)
    (by rw [physical_graph]; exact volumeEnergy_le_graphEnergy _ _ _ _)
    (by
      rw [current_energy, volumeEnergy, restricted_measure, integral_dirac]
      norm_num [current, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl)
    (by
      rw [graph_energy, volumeEnergy, restricted_measure, integral_dirac]
      dsimp only [q]
      rw [complement]
      norm_num [field, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl)
  rw [← mask_action] at certified
  norm_num [min_def] at certified ⊢
  exact certified

private theorem raw_row : row 0 2 + row (-1) (-2) = row (-1) 0 := by
  ext i e
  fin_cases i
  fin_cases e <;> norm_num [row]

private theorem storage_deviation :
    row 0 (1 / 2) - (row 0 2 + row (-1) (-2)) * (1 - projector) = row 0 (-1 / 2) := by
  have ideal : row (-1) 0 * (1 - projector) = row 0 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i e
    fin_cases i
    fin_cases e <;> norm_num [row, projector, Matrix.mul_apply, Fin.sum_univ_two]
  rw [raw_row, ideal]
  ext i e
  fin_cases i
  fin_cases e <;> norm_num [row]

private theorem complementary_storage :
    ComponentBound (row 0 (-1 / 2)) mass graph (1 - projector) ((1 / 5 : ℝ) ^ 2) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  rw [complement, row_action, current_energy, graph_energy]
  norm_num
  ring_nf
  exact le_rfl

/-- The storage deviation is compatible with the first-coordinate gradient. -/
private theorem storage_leakage : ComponentBound (row 0 (-1 / 2)) mass graph projector (0 ^ 2) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  rw [(projected_gradient e).1, row_action]
  norm_num

/-- The physical omission contributes `2/5` and the complementary repair `1/5`
in the graph norm. The final residual has squared normalized bound `9/25`. -/
theorem masked_projection_graph_certificate :
    UniformBound (row 0 (1 / 2) - row 0 2) mass graph (9 / 25) := by
  have idempotent : projector * projector = projector := by
    ext i e
    fin_cases i <;> fin_cases e <;> norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two]
  have adjoint : projectorᵀ * graph = graph * projector := by
    ext i e
    fin_cases i <;> fin_cases e <;>
      norm_num [projector, graph, Matrix.mul_apply, Fin.sum_univ_two]
  have compatible : row 0 2 * projector = 0 := by
    ext i e
    fin_cases i
    fin_cases e <;> norm_num [row, projector, Matrix.mul_apply, Fin.sum_univ_two]
  have checked := stored_projected_raw_bound (row 0 (1 / 2)) (row 0 2)
    (row (-1) (-2)) mass graph projector (2 / 5) (1 / 5) 0
    (fun i => by rw [current_energy]; positivity) (fun e => by rw [graph_energy]; positivity)
    idempotent adjoint compatible (by norm_num) (by norm_num) le_rfl complementary_mask
    (by rw [storage_deviation]; exact complementary_storage)
    (by rw [storage_deviation]; exact storage_leakage)
  norm_num at checked
  exact checked

/-- A gradient probe sees opposite signed actions from the mask and the actual repair.
The complementary probe attains `9/25`, ruling out a mask-only budget. -/
theorem gradient_cancellation_and_sharp_complement :
    masked physical omitted defect (current ![1]) (field ![1, 0]) = -1 ∧
      mixed (row 0 (1 / 2) - (row 0 2 + row (-1) (-2))) ![1] ![1, 0] = 1 ∧
      ∀ b < (9 / 25 : ℝ), ¬ UniformBound (row 0 (1 / 2) - row 0 2) mass graph b := by
  refine ⟨by rw [← mask_action, row_action]; norm_num, ?_, ?_⟩
  · rw [raw_row, mixed_sub, row_action, row_action]
    norm_num
  · intro b smaller accepted
    have probe := accepted ![1] ![-1, 1]
    rw [mixed_sub, row_action, row_action, current_energy, graph_energy] at probe
    norm_num at probe
    linarith only [probe, smaller]

end

end Max.MaskedProjectionFixture

/-- info: 'Max.MaskedProjectionFixture.masked_projection_graph_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MaskedProjectionFixture.masked_projection_graph_certificate

/-- info: 'Max.MaskedProjectionFixture.gradient_cancellation_and_sharp_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MaskedProjectionFixture.gradient_cancellation_and_sharp_complement
