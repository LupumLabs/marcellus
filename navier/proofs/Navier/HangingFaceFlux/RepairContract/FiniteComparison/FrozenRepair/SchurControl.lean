import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.QuotientControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.TraceCertificate

/-! A one-trace Schur certificate with positive parent and exterior energies for the
same finite-dimensional old, frozen and fresh projections. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.SchurControl

open ProjectionControl
open scoped Matrix

noncomputable section

abbrev Face := EuclideanSpace ℝ (Fin 2)
abbrev Scalar := Fin 1 → ℝ

private def restrictPair (i j : Fin 4) : Field →ₗ[ℝ] Face where
  toFun x := WithLp.toLp 2 ![x i, x j]
  map_add' x y := by ext k; fin_cases k <;> rfl
  map_smul' c x := by ext k; fin_cases k <;> rfl

def split : PhysicalSplit Field Face Face where
  parent := restrictPair 0 1
  exterior := restrictPair 2 3
  inner_eq x y := by
    simp [PiLp.inner_apply, restrictPair, Fin.sum_univ_succ]
    ring

private theorem coupled_repr (z : CoupledDirections frozen fresh) :
    (z : Field) = (z : Field) 0 • traceLift := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp z.property.1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_span_singleton_self (axis 1)) z.property.2
  change inner ℝ (axis 1) (z : Field) = 0 at h
  rw [← hxy] at h ⊢
  norm_num [axis, traceLift, EuclideanSpace.inner_single_left, Fin.ext_iff] at h
  rw [h, zero_smul, add_zero]
  norm_num [traceLift, axis, Fin.ext_iff]

private theorem trace_mem : traceLift ∈ CoupledDirections frozen fresh := by
  refine ⟨(show ℝ ∙ traceLift ≤ fresh from le_sup_left) (Submodule.mem_span_singleton_self _), ?_⟩
  change traceLift ∈ (ℝ ∙ axis 1)ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  norm_num [traceLift, axis, EuclideanSpace.inner_single_left, Fin.ext_iff]

def localLifts : LocalTraceLifts split old frozen fresh (Fin 1) where
  old_le_fresh := ProjectionControl.layout.1 ▸ le_sup_left
  frozen_le_fresh := le_sup_right
  frozen_exterior_zero := by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    ext i
    fin_cases i <;> norm_num [split, restrictPair, axis, Fin.ext_iff]
  trace := LinearMap.pi fun _ => (PiLp.projₗ 2 (fun _ : Fin 4 => ℝ) 0).comp
    (CoupledDirections frozen fresh).subtype
  coarse := fun _ => split.parent oldLift
  fine := fun _ => split.parent traceLift
  fine_covers z := by
    simpa [synthesis] using congrArg split.parent (coupled_repr z)
  coarsen z := by
    let c := (z : Field) 0
    refine ⟨c • oldLift, old.smul_mem _ (Submodule.mem_span_singleton_self _), ?_, ?_⟩
    · simp [synthesis, c]
    · rw [show (z : Field) = c • traceLift from coupled_repr z]
      simp only [oldLift, smul_add, add_sub_cancel_left]
      exact frozen.smul_mem _ (Submodule.mem_span_singleton_self _)

def coupled : CoupledTraceLifts localLifts where
  exteriorLift := fun _ => split.exterior traceLift
  lift := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight ⟨traceLift, trace_mem⟩
  trace_lift x := by ext i; fin_cases i; norm_num [localLifts, traceLift, axis, Fin.ext_iff]
  exterior_lift x := by simp [synthesis]
  exterior_stationary _ z hz := by
    have h0 : (z : Field) 0 = 0 := congrFun hz 0
    rw [coupled_repr z, h0, zero_smul, map_zero, inner_zero_left]

def datum : Scalar →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).prod 0

def anchorMap : Scalar →ₗ[ℝ] Field := (anchor 1).comp datum
def targetMap : Scalar →ₗ[ℝ] Field := target.comp datum

def forcingMatrix : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 2/3
def responseMatrix : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1/3
def residualGram : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem grams :
    localLifts.parentGram = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    coupled.exteriorGram = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j
  · change inner ℝ (split.parent traceLift) (split.parent traceLift) = 1
    rw [PiLp.inner_apply]
    norm_num [split, restrictPair, traceLift, axis, Fin.sum_univ_two, Fin.ext_iff]
  · change inner ℝ (split.exterior traceLift) (split.exterior traceLift) = 1
    rw [PiLp.inner_apply]
    norm_num [split, restrictPair, traceLift, axis, Fin.sum_univ_two, Fin.ext_iff]

private theorem residual_columns (j : Fin 1) :
    freshResidualMap fresh anchorMap targetMap (Pi.single j 1) = -axis 3 := by
  fin_cases j
  rw [freshResidualMap_apply]
  change target (datum _) - affineMinimizer fresh (anchor 1 (datum _)) (target (datum _)) = _
  rw [(solutions 1 _).2.1]
  norm_num [target, offset, datum, Pi.single_apply]

private theorem forcing_columns (i j : Fin 1) : forcingMatrix i j =
    localLifts.forcing (anchorMap (Pi.single j 1)) (targetMap (Pi.single j 1)) i := by
  fin_cases i; fin_cases j
  let d := datum (Pi.single (0 : Fin 1) (1 : ℝ))
  change 2/3 = inner ℝ
    (split.parent (affineMinimizer old (anchor 1 d) (target d) -
      exactFrozenMinimizer old frozen (anchor 1 d) (target d)))
    (split.parent oldLift - split.parent traceLift)
  have h : affineMinimizer old (anchor 1 d) (target d) -
      exactFrozenMinimizer old frozen (anchor 1 d) (target d) = (2/3 : ℝ) • axis 1 := by
    rw [exactFrozenMinimizer, (solutions 1 d).2.2, (solutions 1 d).1]
    norm_num [d, datum, Pi.single_apply, anchor, target, offset, oldLift]
    module
  rw [h, oldLift, map_add, add_sub_cancel_left, map_smul, real_inner_smul_left, PiLp.inner_apply]
  norm_num [split, restrictPair, axis, Fin.sum_univ_two, Fin.ext_iff]

private theorem residual_mass (i j : Fin 1) :
    residualGram i j = inner ℝ (-axis 3) (-axis 3) := by
  fin_cases i; fin_cases j
  simp [residualGram, axis]

private theorem solve_columns :
    (localLifts.parentGram + coupled.exteriorGram) * responseMatrix = forcingMatrix := by
  rw [grams.1, grams.2, Matrix.add_mul, Matrix.one_mul]
  ext i j
  norm_num [responseMatrix, forcingMatrix]

private theorem comparison :
    ((1/2 : ℝ)^2 • residualGram - forcingMatrixᵀ * responseMatrix).PosSemidef := by
  have he : (1/2 : ℝ)^2 • residualGram - forcingMatrixᵀ * responseMatrix =
      Matrix.diagonal (fun _ : Fin 1 => (1/36 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal,
      residualGram, forcingMatrix, responseMatrix]
  rw [he]
  exact Matrix.PosSemidef.diagonal (fun _ => by norm_num)

/-- Both halves of the checked coupled response carry one ninth of the energy
of a unit datum. -/
theorem energies (d : Scalar) :
    let gap := affineMinimizer fresh (anchorMap d) (targetMap d) -
      exactFrozenMinimizer old frozen (anchorMap d) (targetMap d)
    ‖split.parent gap‖^2 = (d 0)^2/9 ∧ ‖split.exterior gap‖^2 = (d 0)^2/9 := by
  obtain ⟨_, hg, hf⟩ := solutions 1 (datum d)
  dsimp only
  simp only [anchorMap, targetMap, LinearMap.comp_apply, exactFrozenMinimizer, hg, hf, sub_sub_cancel]
  simp only [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hp : ‖split.parent traceLift‖^2 = 1 := by
    simpa [LocalTraceLifts.parentGram, localLifts, real_inner_self_eq_norm_sq] using
      congrFun (congrFun grams.1 (0 : Fin 1)) (0 : Fin 1)
  have he : ‖split.exterior traceLift‖^2 = 1 := by
    simpa [CoupledTraceLifts.exteriorGram, coupled, real_inner_self_eq_norm_sq] using
      congrFun (congrFun grams.2 (0 : Fin 1)) (0 : Fin 1)
  norm_num [hp, he, datum, div_pow]

/-- Applying the physical Schur PSD wrapper gives a norm bound for every
datum, while the checked exterior energy is strictly positive for nonzero
trace input. -/
theorem certified (d : Scalar) :
    let gap := affineMinimizer fresh (anchorMap d) (targetMap d) -
      exactFrozenMinimizer old frozen (anchorMap d) (targetMap d)
    ‖gap‖ ≤ (1/2 : ℝ) * minimumError fresh (anchorMap d) (targetMap d) ∧
    ‖split.exterior gap‖^2 = (d 0)^2/9 ∧ (d 0 ≠ 0 → 0 < ‖split.exterior gap‖^2) := by
  dsimp only
  refine ⟨coupled.frozen_gap_le_of_schur_psd anchorMap targetMap (fun _ => -axis 3)
    forcingMatrix responseMatrix residualGram (by norm_num) residual_columns forcing_columns
    residual_mass solve_columns comparison d, (energies d).2, ?_⟩
  intro hd
  rw [(energies d).2]
  positivity

/-- At the explicit unit datum the fresh residual has squared norm one
and the certified gap moves the exterior with squared norm one ninth. -/
theorem unit_control :
    let d : Scalar := fun _ => 1
    let gap := affineMinimizer fresh (anchorMap d) (targetMap d) -
      exactFrozenMinimizer old frozen (anchorMap d) (targetMap d)
    minimumError fresh (anchorMap d) (targetMap d)^2 = 1 ∧
      ‖gap‖ ≤ (1/2 : ℝ) * minimumError fresh (anchorMap d) (targetMap d) ∧
      ‖split.exterior gap‖^2 = 1/9 := by
  let d : Scalar := fun _ => 1
  refine ⟨?_, (certified d).1, ?_⟩
  · simpa [anchorMap, targetMap, datum, d] using (gap_and_residual_squares 1 (datum d)).1
  · simpa [d] using (certified d).2.1

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.SchurControl
