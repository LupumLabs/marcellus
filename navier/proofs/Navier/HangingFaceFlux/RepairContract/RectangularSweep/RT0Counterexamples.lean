import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Control

/-! Exact RT₀ sweep losses on the physical five-cell patch. The two target parameters
multiply the signed tent witness and the unit horizontal load on the lower-right child. -/

open MeasureTheory InnerProductSpace
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Counterexamples

open OldOptimum (Faces)
open PhysicalRT0 (Coeff)
open FiniteComparison (affineMinimizer minimumError)
open FiniteComparison.SplitRT0 (coefficientIndex horizontalComponent verticalComponent zReal z)
open RT0Schedule (Target run facesOf PatchData Solution)
open RT0Representation (anchorField faceField faceField_ae field_tent localStreams native_eq_line
  runField targetField targetFaces tent)
open RT0Control (zeroData zeroData_admissible tentCoeff)
open Reflection (field square)

noncomputable section

/-- For `b=1, l=0` this is `4g 1_{K00} - g`. For `b=0, l=1` it is the
horizontal unit field on the lower-right child. Mode eight is its constant x mode. -/
def probe (b l : ℝ) : Target :=
  ⟨zeroData.coarse, fun i => b * (if i.val < 4 then 3 else -1) * tentCoeff 1 i +
    if i.val = 8 then l else 0⟩

private theorem zero_admits : PhysicalRT0.Admits zeroData.childData (0 : Coeff) := by
  constructor <;> intros <;>
    norm_num [zeroData, PatchData.childData, PatchData.coarse, FiniteComparison.SplitRT0.cellDivergence,
      horizontalComponent, verticalComponent]

theorem zero_anchor : anchorField zeroData (0 : Coeff) = 0 := by
  apply PiLp.ext
  intro i
  let p := targetFaces ⟨zeroData.coarse, (0 : Coeff)⟩ i
  change faceField i p = 0
  rw [← zero_smul ℝ (faceField i p), ← RT0Representation.faceField_smul]
  congr 1
  fin_cases i <;> ext <;> norm_num [p, targetFaces, facesOf, zeroData, PatchData.coarse,
    horizontalComponent, verticalComponent, RT0Representation.faceSmul]

private theorem amplitude_field (t : ℝ) :
    anchorField zeroData (tentCoeff t) = t • field tent := by
  have h := RT0Representation.anchor_difference zeroData (tentCoeff t) (0 : Coeff)
    (t := -t) (sub_zero _)
  simpa only [zero_anchor, sub_zero, neg_neg, map_smul] using h

private theorem cell_mass (i : Cell) (p r : Faces) :
    ‖faceField i p - faceField i r‖ ^ 2 =
      (square i).side ^ 2 * (p.difference r).meanSq := by
  rw [← Faces.difference_integral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [faceField_ae i p, faceField_ae i r,
    Lp.coeFn_sub (faceField i p) (faceField i r)] with x hp hr hs
  rw [hs, Pi.sub_apply, hp, hr, real_inner_self_eq_norm_sq]

private theorem target_mass (q r : Target) :
    ‖targetField q - targetField r‖ ^ 2 =
      ∑ i, (square i).side ^ 2 * ((targetFaces q i).difference (targetFaces r i)).meanSq := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => cell_mass i _ _

/-- The full physical least-squares quadratic in every native degree of freedom. -/
theorem probe_quadratic (b l t : ℝ) :
    ‖targetField (probe b l) - t • field tent‖ ^ 2 =
      8 / 3 * (t - 3*l/32) ^ 2 + (8*b^2 + 29*l^2/128 - b*l/2) := by
  rw [← amplitude_field, anchorField, target_mass]
  norm_num [Fin.sum_univ_succ, targetFaces, probe, tentCoeff, square, zeroData, PatchData.coarse,
    facesOf, horizontalComponent, verticalComponent, coefficientIndex, zReal, z,
    Faces.difference, Faces.meanSq]
  ring

/-- The actual chronological driver takes its amplitude from the first fine cell. -/
theorem probe_run (b l : ℝ) :
    runField zeroData zeroData_admissible (probe b l) = (3*b) • field tent := by
  have h := RT0Representation.run_minus_anchor zero_admits (probe b l)
  rw [zero_anchor, sub_zero, RT0Representation.repairState, map_smul] at h
  have h₁₅ := ((run zeroData zeroData_admissible (probe b l)).coefficients 1 1).2.2.2
  change (run zeroData _ (probe b l)).coeff 15 = _ at h₁₅
  rw [h, h₁₅]
  congr 1
  norm_num [Solution.child, run, RT0Schedule.lowerLeft, zeroData, PatchData.coarse, facesOf,
    horizontalComponent, verticalComponent, coefficientIndex, probe, tentCoeff, zReal, z]
  ring

/-- The physical affine minimizer is characterized by the global tent normal equation. -/
theorem probe_native (b l : ℝ) :
    affineMinimizer (PhysicalComparison.native localStreams) (anchorField zeroData (0 : Coeff))
      (targetField (probe b l)) = (3*l/32) • field tent := by
  let N := PhysicalComparison.native localStreams
  let a := anchorField zeroData (0 : Coeff)
  let q := targetField (probe b l)
  have h := FiniteComparison.affineMinimizer_feasible N a q
  change affineMinimizer N a q - anchorField zeroData 0 ∈ PhysicalComparison.native localStreams at h
  rw [zero_anchor, sub_zero, native_eq_line, Submodule.mem_span_singleton] at h
  obtain ⟨s, hs⟩ := h
  have hfeas : (3*l/32) • field tent - a ∈ N := by
    change _ - anchorField zeroData 0 ∈ PhysicalComparison.native localStreams
    rw [zero_anchor, sub_zero, native_eq_line, Submodule.mem_span_singleton]
    exact ⟨_, rfl⟩
  have hmin := FiniteComparison.minimumError_le N (q := q) hfeas
  change ‖q - affineMinimizer N a q‖ ≤ ‖q - _‖ at hmin
  rw [← hs] at hmin
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin
  dsimp only [q] at hsq
  rw [probe_quadratic, probe_quadratic, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add] at hsq
  have hz : (s - 3*l/32)^2 = 0 := by nlinarith only [hsq, sq_nonneg (s - 3*l/32)]
  exact hs.symm.trans (by rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz)])

/-- The native objective is measured in the same physical norm as the actual sweep. -/
theorem probe_minimum_sq (b l : ℝ) :
    minimumError (PhysicalComparison.native localStreams) (anchorField zeroData (0 : Coeff))
      (targetField (probe b l)) ^ 2 = 8*b^2 + 29*l^2/128 - b*l/2 := by
  rw [minimumError, probe_native, probe_quadratic]
  ring

/-- On the original first-child control the absolute squared budget passes for the
native minimizer and fails for the chronological field. -/
theorem first_cell_budget :
    minimumError (PhysicalComparison.native localStreams) (anchorField zeroData 0)
      (targetField RT0Control.localized)^2 ≤ 1/4 ∧
    1/4 < ‖targetField RT0Control.localized -
      runField zeroData zeroData_admissible RT0Control.localized‖^2 := by
  rw [RT0Control.localized_run_errors.2.2, RT0Control.localized_run_errors.2.1]
  norm_num

/-- The later-cell input has both horizontal traces equal to one on K10 only. -/
theorem later_target_faces (i : Cell) :
    targetFaces (probe 0 1) i = if i = 2 then ⟨1,1,0,0⟩ else ⟨0,0,0,0⟩ := by
  fin_cases i <;> ext <;>
    norm_num [targetFaces, probe, zeroData, PatchData.coarse, facesOf, horizontalComponent,
      verticalComponent, coefficientIndex, Fin.ext_iff]

/-- The represented loss witness agrees with the rotated tent times three on K00,
and with its negative on every remaining cell. -/
theorem loss_target_cell (i : Cell) :
    targetField (probe 1 0) i = (if i = 1 then (3 : ℝ) else -1) • field tent i := by
  rw [field_tent]
  change faceField i _ = _ • faceField i _
  rw [← RT0Representation.faceField_smul]
  congr 1
  fin_cases i <;> ext <;>
    norm_num [targetFaces, probe, zeroData, PatchData.coarse, facesOf, horizontalComponent,
      verticalComponent, coefficientIndex, tentCoeff, zReal, z, RT0Representation.faceSmul,
      Fin.ext_iff] <;> rfl

theorem tent_norm_sq : ‖field tent‖ ^ 2 = 8 / 3 := by
  have hzero : targetField (probe 0 0) = anchorField zeroData 0 := by
    unfold anchorField
    congr 1
    unfold probe
    congr 1
    funext j
    simp
  have h := probe_quadratic 0 0 1
  rw [hzero, zero_anchor] at h
  norm_num at h
  exact h

/-- Every rescaling of the actual zero sweep has squared error 1/4. The strict
improvement to 29/128 uses the nonzero native solution. -/
theorem later_run_errors :
    runField zeroData zeroData_admissible (probe 0 1) = 0 ∧
    affineMinimizer (PhysicalComparison.native localStreams) (anchorField zeroData 0)
      (targetField (probe 0 1)) ≠ 0 ∧
    minimumError (PhysicalComparison.native localStreams) (anchorField zeroData 0)
      (targetField (probe 0 1)) ^ 2 = 29/128 ∧
    ∀ t : ℝ, ‖targetField (probe 0 1) - t • runField zeroData zeroData_admissible (probe 0 1)‖^2
      = 1/4 := by
  have hr : runField zeroData zeroData_admissible (probe 0 1) = 0 := by
    simp [probe_run]
  refine ⟨hr, ?_, by norm_num [probe_minimum_sq], ?_⟩
  · rw [probe_native, smul_ne_zero_iff]
    refine ⟨by norm_num, ?_⟩
    intro h
    have hn := tent_norm_sq
    norm_num [h] at hn
  · intro t
    rw [hr, smul_zero, sub_zero]
    have h := probe_quadratic 0 1 0
    norm_num at h
    exact h

/-- The two objectives on the signed tent are the global native minimum and
the output of the specified chronological run. -/
theorem loss_run_errors :
    minimumError (PhysicalComparison.native localStreams) (anchorField zeroData 0)
      (targetField (probe 1 0)) ^ 2 = 8 ∧
    ‖targetField (probe 1 0) - runField zeroData zeroData_admissible (probe 1 0)‖ ^ 2 = 32 := by
  constructor
  · norm_num [probe_minimum_sq]
  · rw [probe_run, probe_quadratic]
    norm_num

theorem no_smaller_native_factor (c : ℝ) (hc : c < 2) :
    c * minimumError (PhysicalComparison.native localStreams) (anchorField zeroData 0)
      (targetField (probe 1 0)) <
    ‖targetField (probe 1 0) - runField zeroData zeroData_admissible (probe 1 0)‖ := by
  let n := minimumError (PhysicalComparison.native localStreams) (anchorField zeroData 0)
    (targetField (probe 1 0))
  have hn : 0 ≤ n := norm_nonneg _
  have hsq : n ^ 2 = 8 := loss_run_errors.1
  have heq : ‖targetField (probe 1 0) - runField zeroData zeroData_admissible (probe 1 0)‖ =
      2 * n := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [loss_run_errors.2, mul_pow, hsq]
    norm_num
  rw [heq]
  have hpos : 0 < n := lt_of_le_of_ne hn (by rintro h; rw [← h] at hsq; norm_num at hsq)
  exact mul_lt_mul_of_pos_right hc hpos

/-- The global load used by the one-dimensional native normal equation. -/
theorem probe_tent_pairing (b l : ℝ) :
    inner ℝ (targetField (probe b l)) (field tent) = l/4 := by
  have h := probe_quadratic b l 1
  have h₀ := probe_quadratic b l 0
  rw [one_smul, norm_sub_sq_real, tent_norm_sq] at h
  rw [zero_smul, sub_zero] at h₀
  nlinarith only [h, h₀]

private theorem first_tent : field tent 1 = faceField 1 ⟨0,2,0,-2⟩ := by
  rw [field_tent]
  apply congrArg (faceField 1)
  ext <;> norm_num [targetFaces, facesOf, horizontalComponent, verticalComponent,
    coefficientIndex, zReal, z]

private theorem first_mass (p : Faces) : ‖faceField 1 p‖ ^ 2 = p.meanSq/4 := by
  let o : Faces := ⟨0,0,0,0⟩
  have ho : faceField 1 o = 0 := by
    rw [← zero_smul ℝ (faceField 1 o), ← RT0Representation.faceField_smul]
    congr 1
    ext <;> simp [o,RT0Representation.faceSmul]
  have h := cell_mass 1 p o
  rw [ho, sub_zero] at h
  rw [h]
  norm_num [o, square, Faces.difference, Faces.meanSq]
  ring

private theorem first_pairing (p : Faces) :
    inner ℝ (faceField 1 p) (field tent 1) =
      (2*p.east + p.west - 2*p.north - p.south)/12 := by
  rw [first_tent]
  have h := cell_mass 1 p ⟨0,2,0,-2⟩
  rw [norm_sub_sq_real, first_mass, first_mass] at h
  dsimp [square, Faces.difference, Faces.meanSq] at h
  linarith only [h]

/-- The lower-left load in the driver's normal equation uses only the signed-tent input. -/
theorem probe_lowerLeft_pairing (b l : ℝ) :
    inner ℝ (targetField (probe b l) 1) (field tent 1) = 2*b := by
  change inner ℝ (faceField 1 _) _ = _
  rw [first_pairing]
  norm_num [targetFaces, probe, facesOf, horizontalComponent, verticalComponent, coefficientIndex,
    tentCoeff, zReal, z]
  ring

private def otherTent : Broken Reflection.V :=
  WithLp.toLp 2 fun i => if i = 1 then 0 else field tent i

private theorem five (v : Cell → ℝ) : ∑ i, v i = v 0 + (v 1 + (v 2 + (v 3 + v 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem other_norm_sq : ‖otherTent‖ ^ 2 = 2 := by
  have h := tent_norm_sq
  have h₁ : ‖field tent 1‖^2 = 2/3 := by
    rw [first_tent, first_mass]
    norm_num [Faces.meanSq]
  rw [PiLp.norm_sq_eq_of_L2, five, h₁] at h
  rw [PiLp.norm_sq_eq_of_L2, five]
  norm_num [otherTent, Fin.ext_iff]
  change ‖field tent 0‖^2 + (‖field tent 2‖^2 + (‖field tent 3‖^2 + ‖field tent 4‖^2)) = 2
  linarith only [h]

private theorem run_other_pairing (d : PatchData) (ha : d.Admissible) (q : Target) :
    let r := targetField q - runField d ha q
    inner ℝ r (field tent) = inner ℝ r otherTent := by
  let r := targetField q - runField d ha q
  have h₁ : inner ℝ (r 1) (field tent 1) = 0 := by
    rw [show r 1 = _ from RT0Representation.run_residual d ha q 1, first_pairing]
    linarith only [RT0Representation.residual_stationary d ha q]
  change inner ℝ r (field tent) = inner ℝ r otherTent
  rw [PiLp.inner_apply, PiLp.inner_apply, five, five, h₁]
  norm_num [otherTent, Fin.ext_iff]

/-- The exact uniform upper factor, for every admissible affine datum and every
represented five-cell RT₀ target. The first-cell normal equation removes a quarter
of the tent's mass from the residual pairing. -/
theorem run_le_twice_native {d : PatchData} {a : Coeff} (ha : PhysicalRT0.Admits d.childData a)
    (q : Target) : ‖targetField q - runField d ⟨a,ha⟩ q‖ ≤
      2 * minimumError (PhysicalComparison.native localStreams) (anchorField d a) (targetField q) := by
  let N := PhysicalComparison.native localStreams
  let y := runField d ⟨a,ha⟩ q
  let n := affineMinimizer N (anchorField d a) (targetField q)
  let r := targetField q - y
  have hy : y - anchorField d a ∈ N :=
    (RT0Representation.mem_native_iff ha _).2
      ⟨_, RT0Schedule.run_admits ⟨a,ha⟩ q, RT0Representation.runField_eq_anchorField ..⟩
  have hdiff := N.sub_mem (FiniteComparison.affineMinimizer_feasible N (anchorField d a)
    (targetField q)) hy
  change (n - anchorField d a) - (y - anchorField d a) ∈ PhysicalComparison.native localStreams at hdiff
  rw [sub_sub_sub_cancel_right, native_eq_line, Submodule.mem_span_singleton] at hdiff
  obtain ⟨t, ht⟩ := hdiff
  have he : targetField q - n = r - t • field tent := by rw [ht]; dsimp [r]; abel
  change ‖r‖ ≤ 2 * ‖targetField q - n‖
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hp := sq_nonneg ‖r - (4/3*t) • otherTent‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, other_norm_sq] at hp
  have hi : inner ℝ r (field tent) = inner ℝ r otherTent := run_other_pairing d ⟨a,ha⟩ q
  rw [mul_pow, norm_sub_sq_real r (t • field tent), real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, tent_norm_sq, hi]
  nlinarith only [hp]


end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Counterexamples
