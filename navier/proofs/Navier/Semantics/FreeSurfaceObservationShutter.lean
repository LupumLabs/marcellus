import Navier.FreeSurface.ObservationHistory
import Navier.Semantics.FreeSurfaceSourceObservationEnvelope

/-! Uniform finite density shutters and exact affine source readouts. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceObservationSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceObservationShutter

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceSourceCell
  FreeSurfaceSourcePrefix FreeSurfaceSourceHeightExposure FreeSurfaceSourceSpatialObservation
  FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def density {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (Ico (cellStart start i.val) (cellStart start i.val + step)).indicator
    (fun _ => weight i) t

theorem density_integrable {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) :
    Integrable (density start weight) := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (C := weight i) (μ := volume)
    (s := Ico (cellStart start i.val) (cellStart start i.val + step))
    (measure_Ico_lt_top.ne))

theorem density_integral {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) :
    (∫ t, density start weight t) = step * ∑ i : Fin n, weight i := by
  simp only [density]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (C := weight i) (μ := volume)
      (s := Ico (cellStart start i.val) (cellStart start i.val + step))
      (measure_Ico_lt_top.ne)))]
  simp only [integral_indicator measurableSet_Ico, integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num [step] : 0 ≤ step), smul_eq_mul,
    add_sub_cancel_left, Finset.mul_sum]

theorem density_coverage {n : ℕ} (start : ℝ) (original covered : Fin n → ℝ)
    (coverage : ∀ i, 0 ≤ covered i ∧ covered i ≤ original i) :
    ∀ t, 0 ≤ density start covered t ∧ density start covered t ≤ density start original t := by
  intro t
  constructor
  · exact Finset.sum_nonneg (fun i _ => by
      by_cases inside : t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)
      · simpa only [indicator_of_mem inside] using (coverage i).1
      · simp only [indicator_of_notMem inside, le_refl])
  · apply Finset.sum_le_sum
    intro i _
    by_cases inside : t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)
    · simpa only [indicator_of_mem inside] using (coverage i).2
    · simp only [indicator_of_notMem inside, le_refl]

theorem density_cell {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (inside : t ∈ Ioo (cellStart start i.val) (cellStart start i.val + step)) :
    density start weight t = weight i := by
  have off (j : Fin n) (different : j ≠ i) :
      t ∉ Ico (cellStart start j.val) (cellStart start j.val + step) := by
    intro other
    have differentValue : j.val ≠ i.val := fun h => different (Fin.ext h)
    rcases lt_or_gt_of_ne differentValue with before | after
    · have ordered : cellStart start j.val + step ≤ cellStart start i.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans inside.1.le)) other.2
    · have ordered : cellStart start i.val + step ≤ cellStart start j.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans other.1)) inside.2
  rw [density, Finset.sum_eq_single i]
  · exact indicator_of_mem (show t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)
      from ⟨inside.1.le, inside.2⟩) _
  · intro j _ different
    exact indicator_of_notMem (off j different) _
  · simp

theorem density_nonzero_cell {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) (t : ℝ)
    (nonzero : density start weight t ≠ 0) :
    ∃ i : Fin n, t ∈ Ico (cellStart start i.val) (cellStart start i.val + step) := by
  by_contra none
  apply nonzero
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (fun inside => none ⟨i, inside⟩) _

theorem density_outside {n : ℕ} (start : ℝ) (weight : Fin n → ℝ) {t : ℝ}
    (outside : t ∉ Icc start (cellStart start n)) : density start weight t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply indicator_of_notMem
  intro inside
  apply outside
  constructor
  · exact (show start ≤ cellStart start i.val from by
      simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)).trans inside.1
  · apply inside.2.le.trans
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt

theorem affine_integral (start : ℝ) (first last : PhaseVector) :
    (∫ t in start..start + step, affine start first last t) = (step / 2) • (first + last) := by
  have scalarIntegral : (∫ t in start..start + step, (t - start) / step) = step / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => start) (continuous_id.intervalIntegrable _ _)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num [step]
    ring
  have cont : Continuous (fun t : ℝ => ((t - start) / step) • (last - first)) := by fun_prop
  simp only [affine]
  rw [intervalIntegral.integral_add intervalIntegrable_const (cont.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const, scalarIntegral]
  simp only [add_sub_cancel_left]
  module

theorem source_cell_integral (r : free_surface.CellReconstruction) (start : ℝ) :
    (∫ t in start..start + step, height r start t) =
      (step / 2) • (decode r.eta_start + decode r.eta_end) := affine_integral _ _ _

theorem weighted_cell_integral {n : ℕ} (start : ℝ) (weight : Fin n → ℝ)
    (i : Fin n) (r : free_surface.CellReconstruction) :
    (∫ t in cellStart start i.val..cellStart start i.val + step,
      density start weight t • height r (cellStart start i.val) t) =
      (weight i * (step / 2)) • (decode r.eta_start + decode r.eta_end) := by
  have ordered : cellStart start i.val ≤ cellStart start i.val + step := by norm_num [step]
  rw [intervalIntegral.integral_congr_Ioo_of_le ordered
    (fun t ht => congrArg (fun w : ℝ => w • height r (cellStart start i.val) t)
      (density_cell start weight i ht)), intervalIntegral.integral_smul, source_cell_integral, smul_smul]

def weights (n : ℕ) (shutter : free_surface.observation.Shutter)
    (field : free_surface.observation.CellMass → Std.U32) (i : Fin n) : ℝ :=
  (field (ObservationHistory.cellAt shutter i.val)).val

theorem admitted_mass (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (n : ℕ) (length : n = shutter.length.val) (start : ℝ) :
    originalMass (density start (weights n shutter ObservationShutter.originalWord)) =
      step * shutter.original.val ∧
    originalMass (density start (weights n shutter ObservationShutter.coveredWord)) =
      step * shutter.covered.val := by
  subst n
  obtain ⟨original, covered⟩ := ObservationHistory.shutter_mass_sum cells shutter actual
  have originalReal : (∑ i : Fin shutter.length.val,
      weights shutter.length.val shutter ObservationShutter.originalWord i) = shutter.original.val := by
    simp only [weights, ObservationShutter.originalWord]
    exact_mod_cast original
  have coveredReal : (∑ i : Fin shutter.length.val,
      weights shutter.length.val shutter ObservationShutter.coveredWord i) = shutter.covered.val := by
    simp only [weights, ObservationShutter.coveredWord]
    exact_mod_cast covered
  simp only [originalMass, density_integral, originalReal, coveredReal, and_self]

theorem admitted_coverage (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (n : ℕ) (length : n = shutter.length.val) (start : ℝ) :
    ∀ t, 0 ≤ density start (weights n shutter ObservationShutter.coveredWord) t ∧
      density start (weights n shutter ObservationShutter.coveredWord) t ≤
        density start (weights n shutter ObservationShutter.originalWord) t := by
  have admitted := ObservationShutter.new_success cells shutter actual
  apply density_coverage
  intro i
  have inside : i.val < cells.length := by
    have eq := congrArg UScalar.val admitted.length_eq
    simp only [Slice.len_val] at eq
    omega
  have copied := admitted.cells_eq i.val inside
  constructor
  · exact Nat.cast_nonneg _
  · simp only [weights, ObservationShutter.coveredWord, ObservationShutter.originalWord,
      ObservationHistory.cellAt, copied]
    exact_mod_cast admitted.cell_coverage i.val inside

section Source
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem heightHistory_cell_Ico (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length)
    {t : ℝ} (inside : t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)) :
    heightHistory view start t = height (view.receipt i).reconstruction (cellStart start i.val) t := by
  have off (j : Fin receipts.length) (different : j ≠ i) :
      t ∉ Ico (cellStart start j.val) (cellStart start j.val + step) := by
    intro other
    have differentValue : j.val ≠ i.val := fun h => different (Fin.ext h)
    rcases lt_or_gt_of_ne differentValue with before | after
    · have ordered : cellStart start j.val + step ≤ cellStart start i.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans inside.1)) other.2
    · have ordered : cellStart start i.val + step ≤ cellStart start j.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans other.1)) inside.2
  rw [heightHistory, Finset.sum_eq_single i]
  · exact indicator_of_mem inside _
  · intro j _ different
    exact indicator_of_notMem (off j different) _
  · simp

/-- Exact returned phase numerators denote affine source integration under the
retained density, divided by original mass. No scalar trigonometry is rounded. -/
theorem sourceExposure_coefficients (view : ExecutionView execution)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (length : receipts.length = shutter.length.val) (start : ℝ) (phase : Fin 2) :
    sourceExposure view start
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.coveredWord)) phase =
      (ObservationHistory.phaseSum shutter 0 receipts phase : ℝ) /
        ((shutter.original.val : ℝ) * 2 ^ 45) := by
  rw [sourceExposure_partition view start _ _ (density_integrable _ _)]
  simp_rw [weighted_cell_integral]
  rw [(admitted_mass cells shutter actual receipts.length length start).1]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.add_apply, decode_apply, ObservationHistory.phaseSum_eq_fin,
    ObservationAccumulation.phaseIncrement, weights, ObservationShutter.coveredWord, Nat.zero_add]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [step]
  ring

end Source

def wholePeriod : Rectangle :=
  ⟨![0, 0], ![2 * Real.pi, 2 * Real.pi], by intro i; fin_cases i <;> simpa using Real.pi_pos⟩

theorem wholePeriod_moment : moment wholePeriod primaryWavevector = 0 := by
  have cosOne : cosWindow 1 0 (2 * Real.pi) = 0 := by
    rw [cosWindow_nonzero 1 (by decide)]
    norm_num
  have sinOne : sinWindow 1 0 (2 * Real.pi) = 0 := by
    rw [sinWindow_nonzero 1 (by decide)]
    norm_num
  ext i
  fin_cases i <;> simp [moment, wholePeriod, primaryWavevector, cosOne, sinOne, sinWindow_zero]

theorem wholePeriod_null (observable : Observable) (a : PhaseVector) :
    observation wholePeriod observable a = 0 := by
  have rotatedZero : rotate (0 : PhaseVector) = 0 := by
    ext i
    fin_cases i <;> simp [rotate]
  cases observable with
  | height => simp [observation, observationRow, wholePeriod_moment]
  | slope direction => simp [observation, observationRow, slopeMoment, wholePeriod_moment, rotatedZero]

end
end Navier.Semantics.FreeSurfaceObservationShutter
