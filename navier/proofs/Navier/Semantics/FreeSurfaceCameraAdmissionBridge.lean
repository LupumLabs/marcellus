import Navier.FreeSurface.CameraAccessors
import Navier.Semantics.FreeSurfaceAffineCameraFinite
import Navier.Semantics.FreeSurfaceAffineCameraGeometry

/-! Successful public admission gives an original-mass affine camera and observation. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource

namespace Navier.Semantics.FreeSurfaceCameraAdmissionBridge

open Set MeasureTheory Navier.FreeSurface FreeSurfaceHorizontalRealization
open FreeSurfacePhysicalFourier FreeSurfaceAffineCameraMeasure FreeSurfaceAffineCameraFinite
open FreeSurfaceCamera FreeSurfaceWeightedObservationMeasure
open scoped NNReal ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Choices (branches : Slice CameraSource.Branch) := Fin branches.length → Fin 6 → ℝ

def branch (branches : Slice CameraSource.Branch) (j : Fin branches.length) : CameraSource.Branch :=
  CameraSource.inputBranch branches j.val

/-- A branch chooses six constants once, before varying the source point. -/
def Selected (branches : Slice CameraSource.Branch) (choices : Choices branches) : Prop :=
  ∀ j, FreeSurfaceAffineCameraGeometry.selection (CameraSource.coefficients (branch branches j))
    (choices j)

def originalWeights (branches : Slice CameraSource.Branch) : Fin branches.length → ℝ≥0 :=
  fun j => (branch branches j).original_weight.val

def retainedWeights (branches : Slice CameraSource.Branch) : Fin branches.length → ℝ≥0 :=
  fun j => (branch branches j).retained_weight.val

def matrices {branches : Slice CameraSource.Branch} (choices : Choices branches) :
    Fin branches.length → Matrix2 := fun j => FreeSurfaceAffineCameraGeometry.matrix (choices j)

def offsets {branches : Slice CameraSource.Branch} (choices : Choices branches) :
    Fin branches.length → Horizontal := fun j => FreeSurfaceAffineCameraGeometry.offset (choices j)

def times (origin : ℝ) (branches : Slice CameraSource.Branch) : Fin branches.length → ℝ :=
  fun j => origin + (branch branches j).time_q32.val / (CameraModel.scale : ℝ)

def first (origin : ℝ) (window : CameraSource.Window) : ℝ :=
  origin + window.first_q32.val / (CameraModel.scale : ℝ)

def last (origin : ℝ) (window : CameraSource.Window) : ℝ :=
  origin + window.last_q32.val / (CameraModel.scale : ℝ)

def densityBound (receipt : CameraSource.Receipt) : ℝ≥0 :=
  ⟨receipt.density_cap.«raw».val / (CameraModel.scale : ℝ),
    div_nonneg (Nat.cast_nonneg _) FreeSurfaceAffineCameraGeometry.scale_real_pos.le⟩

theorem originalWeights_sum (branches : Slice CameraSource.Branch) :
    (∑ j, (originalWeights branches j : ℝ)) =
      (CameraSource.originalSum branches branches.length : ℝ) := by
  simp only [originalWeights, NNReal.coe_natCast, branch]
  simpa only [CameraSource.originalSum, Nat.cast_sum] using
    Fin.sum_univ_eq_sum_range (fun i =>
      ((CameraSource.inputBranch branches i).original_weight.val : ℝ)) branches.length

theorem retainedWeights_sum (branches : Slice CameraSource.Branch) :
    (∑ j, (retainedWeights branches j : ℝ)) =
      (CameraSource.retainedSum branches branches.length : ℝ) := by
  simp only [retainedWeights, NNReal.coe_natCast, branch]
  simpa only [CameraSource.retainedSum, Nat.cast_sum] using
    Fin.sum_univ_eq_sum_range (fun i =>
      ((CameraSource.inputBranch branches i).retained_weight.val : ℝ)) branches.length

theorem retainedWeights_le (branches : Slice CameraSource.Branch) (window : CameraSource.Window)
    (receipt : CameraSource.Receipt) (meaning : CameraSource.Meaning branches window receipt) :
    ∀ j, retainedWeights branches j ≤ originalWeights branches j := by
  intro j
  have bound := (meaning.certified j.val j.isLt).valid.retention
  change ((branch branches j).retained_weight.val : ℝ≥0) ≤
    ((branch branches j).original_weight.val : ℝ≥0)
  exact_mod_cast bound

theorem positive_original {branches : Slice CameraSource.Branch} {j : Fin branches.length}
    (positive : originalWeights branches j ≠ 0) :
    (branch branches j).original_weight.val ≠ 0 := by
  change ((branch branches j).original_weight.val : ℝ≥0) ≠ 0 at positive
  exact_mod_cast positive

theorem branch_density_le (branches : Slice CameraSource.Branch) (window : CameraSource.Window)
    (receipt : CameraSource.Receipt) (meaning : CameraSource.Meaning branches window receipt)
    (j : Fin branches.length) (positive : (branch branches j).original_weight.val ≠ 0) :
    CameraModel.density (CameraSource.coefficients (branch branches j)) ≤
      receipt.density_cap.«raw».val := by
  rw [meaning.density]
  have bound : CameraSource.branchDensity (branch branches j) ≤
      CameraSource.densityMaximum branches branches.length :=
    Finset.le_sup (f := fun i => CameraSource.branchDensity
      (CameraSource.inputBranch branches i)) (Finset.mem_range.mpr j.isLt)
  rw [CameraSource.branchDensity, if_neg positive] at bound
  exact bound

theorem admissible_of_meaning (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    Admissible (matrices choices) (offsets choices) (times origin branches)
      (originalWeights branches) (densityBound receipt) (first origin window) (last origin window) := by
  constructor
  · rw [originalWeights_sum, ← meaning.original_mass]
    exact_mod_cast meaning.positive_mass
  · intro j _
    have valid := (meaning.certified j.val j.isLt).valid
    have lower : (window.first_q32.val : ℝ) ≤ (branch branches j).time_q32.val := by
      exact_mod_cast valid.time_lower
    have upper : ((branch branches j).time_q32.val : ℝ) ≤ window.last_q32.val := by
      exact_mod_cast valid.time_upper
    exact ⟨add_le_add_right (div_le_div_of_nonneg_right lower
      FreeSurfaceAffineCameraGeometry.scale_real_pos.le) origin,
      add_le_add_right (div_le_div_of_nonneg_right upper
        FreeSurfaceAffineCameraGeometry.scale_real_pos.le) origin⟩
  · intro j nonzero
    exact (FreeSurfaceAffineCameraGeometry.geometry_sound _
      ((meaning.certified j.val j.isLt).geometry (positive_original nonzero)) _ (selected j)).1
  · intro j nonzero
    exact (FreeSurfaceAffineCameraGeometry.geometry_sound _
      ((meaning.certified j.val j.isLt).geometry (positive_original nonzero)) _ (selected j)).2.2
  · intro j nonzero
    have geometric := (FreeSurfaceAffineCameraGeometry.geometry_sound _
      ((meaning.certified j.val j.isLt).geometry (positive_original nonzero)) _ (selected j)).2.1
    have bound : (CameraModel.density (CameraSource.coefficients (branch branches j)) : ℝ) ≤
        receipt.density_cap.«raw».val := by
      exact_mod_cast branch_density_le branches window receipt meaning j (positive_original nonzero)
    exact geometric.trans (div_le_div_of_nonneg_right bound
      FreeSurfaceAffineCameraGeometry.scale_real_pos.le)

def cameraOfMeaning (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    Camera (Source branches.length) (first origin window) (last origin window) :=
  camera (matrices choices) (offsets choices) (times origin branches) (originalWeights branches)
    (densityBound receipt) (first origin window) (last origin window)
    (admissible_of_meaning origin branches window receipt meaning choices selected)

def coverageOfMeaning (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    Coverage (cameraOfMeaning origin branches window receipt meaning choices selected) :=
  coverage (matrices choices) (offsets choices) (times origin branches) (originalWeights branches)
    (retainedWeights branches) (densityBound receipt) (first origin window) (last origin window)
    (admissible_of_meaning origin branches window receipt meaning choices selected)
    (retainedWeights_le branches window receipt meaning)

def observationOfMeaning (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    Observation (Source branches.length) (first origin window) (last origin window) :=
  Observation.ofCamera (cameraOfMeaning origin branches window receipt meaning choices selected)
    (coverageOfMeaning origin branches window receipt meaning choices selected)

theorem camera_mass_eq (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    (cameraOfMeaning origin branches window receipt meaning choices selected).mass =
      (receipt.original_mass.val : ℝ) := by
  rw [cameraOfMeaning, camera_mass, originalWeights_sum, ← meaning.original_mass]

theorem retained_mass_eq (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    (coverageOfMeaning origin branches window receipt meaning choices selected).retained.real univ =
      (receipt.retained_mass.val : ℝ) := by
  change (sourceMeasure (retainedWeights branches)).real univ = _
  rw [sourceMeasure_real_univ, retainedWeights_sum, ← meaning.retained_mass]

theorem coverage_fraction_eq (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    (coverageOfMeaning origin branches window receipt meaning choices selected).fraction =
      (receipt.retained_mass.val : ℝ) / receipt.original_mass.val := by
  change (sourceMeasure (retainedWeights branches)).real univ /
    (sourceMeasure (originalWeights branches)).real univ = _
  rw [sourceMeasure_real_univ, sourceMeasure_real_univ, retainedWeights_sum, originalWeights_sum,
    ← meaning.original_mass, ← meaning.retained_mass]

structure RealizationFacts (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) : Prop where
  original : (cameraOfMeaning origin branches window receipt meaning choices selected).original =
    sourceMeasure (originalWeights branches)
  retained : (coverageOfMeaning origin branches window receipt meaning choices selected).retained =
    sourceMeasure (retainedWeights branches)
  time : (cameraOfMeaning origin branches window receipt meaning choices selected).time =
    FreeSurfaceAffineCameraFinite.time (times origin branches)
  hit : (cameraOfMeaning origin branches window receipt meaning choices selected).hit =
    FreeSurfaceAffineCameraFinite.hit (matrices choices) (offsets choices)
  beta : (cameraOfMeaning origin branches window receipt meaning choices selected).beta = fun _ => densityBound receipt
  time_marginal : (cameraOfMeaning origin branches window receipt meaning choices selected).timeMarginal =
    Measure.sum (fun j => (originalWeights branches j : ℝ≥0∞) • Measure.dirac (times origin branches j))
  mass : (cameraOfMeaning origin branches window receipt meaning choices selected).mass =
    (receipt.original_mass.val : ℝ)
  retained_mass : (coverageOfMeaning origin branches window receipt meaning choices selected).retained.real univ =
    (receipt.retained_mass.val : ℝ)
  omitted_mass : (cameraOfMeaning origin branches window receipt meaning choices selected).mass -
    (coverageOfMeaning origin branches window receipt meaning choices selected).retained.real univ =
      (receipt.omitted_mass.val : ℝ)
  fraction : (coverageOfMeaning origin branches window receipt meaning choices selected).fraction =
    (receipt.retained_mass.val : ℝ) / receipt.original_mass.val
  observation :
    let o := observationOfMeaning origin branches window receipt meaning choices selected
    o.original = sourceMeasure (originalWeights branches) ∧
      o.retained = sourceMeasure (retainedWeights branches) ∧
      o.time = FreeSurfaceAffineCameraFinite.time (times origin branches) ∧
      o.hit = FreeSurfaceAffineCameraFinite.hit (matrices choices) (offsets choices) ∧
      o.mass = (receipt.original_mass.val : ℝ) ∧
      o.fraction = (receipt.retained_mass.val : ℝ) / receipt.original_mass.val
  branch_bound : branches.length ≤ 16
  ordered_window : first origin window ≤ last origin window

theorem meaning_realizes (origin : ℝ) (branches : Slice CameraSource.Branch)
    (window : CameraSource.Window) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt) (choices : Choices branches)
    (selected : Selected branches choices) :
    RealizationFacts origin branches window receipt meaning choices selected := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_,
    camera_mass_eq origin branches window receipt meaning choices selected,
    retained_mass_eq origin branches window receipt meaning choices selected, ?_,
    coverage_fraction_eq origin branches window receipt meaning choices selected, ?_, ?_, ?_⟩
  · exact camera_timeMarginal _ _ _ _ _ _ _ _
  · rw [camera_mass_eq, retained_mass_eq]
    have total : (receipt.omitted_mass.val : ℝ) + receipt.retained_mass.val = receipt.original_mass.val := by
      exact_mod_cast meaning.omitted_mass
    linarith
  · exact ⟨rfl, rfl, rfl, rfl, camera_mass_eq origin branches window receipt meaning choices selected,
      coverage_fraction_eq origin branches window receipt meaning choices selected⟩
  · have bound := meaning.length_bound
    rw [meaning.length_eq, Slice.len_val] at bound
    exact bound
  · have ordered : (window.first_q32.val : ℝ) ≤ window.last_q32.val := by
      exact_mod_cast meaning.ordered
    exact add_le_add_right (div_le_div_of_nonneg_right ordered
      FreeSurfaceAffineCameraGeometry.scale_real_pos.le) origin

/-- This terminal starts at the actual public call and retains every public getter contact. -/
theorem admit_realization (origin : ℝ) (window : CameraSource.Window)
    (branches : Slice CameraSource.Branch) (receipt : CameraSource.Receipt)
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
    (choices : Choices branches) (selected : Selected branches choices) :
    ∃ meaning : CameraSource.Meaning branches window receipt,
      CameraSource.PublicView branches window receipt ∧
        RealizationFacts origin branches window receipt meaning choices selected := by
  obtain ⟨meaning, view⟩ := CameraSource.admit_public_success window branches receipt actual
  exact ⟨meaning, view, meaning_realizes origin branches window receipt meaning choices selected⟩

end
end Navier.Semantics.FreeSurfaceCameraAdmissionBridge
