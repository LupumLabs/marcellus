import Navier.Semantics.FreeSurfaceFiniteFootprint
import Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions

/-! Exact rectangle attenuation, scalar reinforcement, and finite omitted-row controls. -/

namespace Navier.Semantics.FreeSurfaceFiniteFootprintRegressions

open MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
  FreeSurfaceModeFamilyRegressions FreeSurfaceHorizontalRealization
  FreeSurfaceHorizontalRealizationRegressions FreeSurfaceFiniteFootprint
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def quarterPatch : Rectangle where
  lower := 0
  upper := ![Real.pi / 2, Real.pi / 2]
  positive := by intro i; fin_cases i <;> simp <;> positivity

def wholePatch : Rectangle where
  lower := 0
  upper := ![period, period]
  positive := by intro i; fin_cases i <;> exact period_pos

private theorem quarter_cos_one : cosWindow 1 0 (Real.pi / 2) = 2 / Real.pi := by
  rw [cosWindow_nonzero 1 (by norm_num)]
  norm_num

private theorem quarter_sin_one : sinWindow 1 0 (Real.pi / 2) = 2 / Real.pi := by
  rw [sinWindow_nonzero 1 (by norm_num)]
  norm_num

private theorem quarter_cos_two : cosWindow 2 0 (Real.pi / 2) = 0 := by
  rw [cosWindow_nonzero 2 (by norm_num)]
  norm_num [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]

private theorem quarter_sin_two : sinWindow 2 0 (Real.pi / 2) = 2 / Real.pi := by
  rw [sinWindow_nonzero 2 (by norm_num)]
  norm_num [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    show (Real.pi / 2) * (2 : ℝ) = Real.pi by ring]

theorem quarter_rectangle_actual_phase_moments :
    moment quarterPatch unitX.wavevector = WithLp.toLp 2 ![2 * Real.sqrt 2 / Real.pi, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch unitY.wavevector = WithLp.toLp 2 ![2 * Real.sqrt 2 / Real.pi, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch doubleX.wavevector = WithLp.toLp 2 ![0, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch diagonal.wavevector = WithLp.toLp 2 ![0, 8 * Real.sqrt 2 / Real.pi ^ 2] := by
  have positive : (0 : ℝ) < Real.pi / 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [moment, quarterPatch, unitX, unitY, doubleX, diagonal,
      quarter_cos_one, quarter_sin_one, quarter_cos_two, quarter_sin_two,
      cosWindow_zero positive, sinWindow_zero] <;> ring

theorem rectangle_attenuation_uses_both_signed_phases :
    quarterPatch.mean (height unitX.wavevector signedPhases) = 0 ∧
      quarterPatch.mean (height doubleX.wavevector signedPhases) = -(2 * Real.sqrt 2 / Real.pi) ∧
      quarterPatch.mean (height diagonal.wavevector signedPhases) = -(8 * Real.sqrt 2 / Real.pi ^ 2) := by
  simp only [mean_height, heightFunctional]
  rw [quarter_rectangle_actual_phase_moments.1,
    quarter_rectangle_actual_phase_moments.2.2.1,
    quarter_rectangle_actual_phase_moments.2.2.2]
  norm_num [signedPhases, PiLp.inner_apply, Fin.sum_univ_two]

private theorem whole_cos (n : ℤ) : cosWindow n 0 period = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simpa [hn] using cosWindow_zero period_pos
  · rw [cosWindow_nonzero n hn, if_neg hn]
    have sine : Real.sin ((n : ℝ) * period) = 0 := by
      simpa [period] using Real.sin_add_int_mul_two_pi (0 : ℝ) n
    simp [sine]

private theorem whole_sin (n : ℤ) : sinWindow n 0 period = 0 := by
  by_cases hn : n = 0
  · simp [hn, sinWindow_zero]
  · rw [sinWindow_nonzero n hn]
    simp [period, Real.cos_int_mul_two_pi]

theorem whole_period_moment_vanishes (k : Frequency) : moment wholePatch k.wavevector = 0 := by
  by_cases h0 : k.wavevector 0 = 0
  · have h1 : k.wavevector 1 ≠ 0 := by
      intro h1
      apply k.nonzero
      funext i
      fin_cases i <;> simp [h0, h1]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [moment, wholePatch, whole_cos, whole_sin, h0, h1]
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [moment, wholePatch, whole_cos, whole_sin, h0]

theorem whole_period_cancels_actual_height_and_slope (k : Frequency) (a : PhaseVector)
    (d : Horizontal) :
    wholePatch.mean (height k.wavevector a) = 0 ∧ wholePatch.mean (slope k.wavevector a d) = 0 := by
  rw [mean_height, mean_slope]
  simp [heightFunctional, slopeFunctional, slopeMoment, whole_period_moment_vanishes,
    rotate, PiLp.inner_apply, Fin.sum_univ_two]

private theorem quarter_cosine_x :
    quarterPatch.mean (height unitX.wavevector cosinePhase) = 2 * Real.sqrt 2 / Real.pi := by
  rw [mean_height, heightFunctional, quarter_rectangle_actual_phase_moments.1]
  norm_num [cosinePhase, PiLp.inner_apply, Fin.sum_univ_two]

private theorem quarter_cosine_y :
    quarterPatch.mean (height unitY.wavevector cosinePhase) = 2 * Real.sqrt 2 / Real.pi := by
  rw [mean_height, heightFunctional, quarter_rectangle_actual_phase_moments.2.1]
  norm_num [cosinePhase, PiLp.inner_apply, Fin.sum_univ_two]

theorem reinforcing_scalar_modes_exceed_sum_of_modal_error_squares :
    quarterPatch.mean (bandHeight twoDirectionBand (fun _ => cosinePhase)) = 4 * Real.sqrt 2 / Real.pi ∧
      (∑ i : Fin 2, (quarterPatch.mean (height (twoDirectionBand.frequency i).wavevector cosinePhase)) ^ 2) <
        quarterPatch.mean (bandHeight twoDirectionBand (fun _ => cosinePhase)) ^ 2 := by
  have combined : quarterPatch.mean (bandHeight twoDirectionBand (fun _ => cosinePhase)) =
      2 * Real.sqrt 2 / Real.pi + 2 * Real.sqrt 2 / Real.pi := by
    have expanded : bandHeight twoDirectionBand (fun _ => cosinePhase) =
        height unitX.wavevector cosinePhase + height unitY.wavevector cosinePhase := by
      funext x
      simp [bandHeight, twoDirectionBand, Fin.sum_univ_two]
    rw [expanded,
      Rectangle.mean_add quarterPatch (height_continuous _ _) (height_continuous _ _),
      quarter_cosine_x, quarter_cosine_y]
  constructor
  · rw [combined]
    ring
  · rw [combined]
    simp only [Fin.sum_univ_two, twoDirectionBand, Matrix.cons_val_zero, Matrix.cons_val_one,
      quarter_cosine_x, quarter_cosine_y]
    have positive : 0 < 2 * Real.sqrt (2 : ℝ) / Real.pi := by positivity
    nlinarith [sq_pos_of_pos positive]

theorem concrete_row_radius_is_sharp :
    rowRadius twoDirectionBand nominalPoint (fun _ => cosinePhase) = 1 ∧
      rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => (1 / 2 : ℝ) • cosinePhase) = 1 ∧
      surfaceEnergy twoDirectionBand nominalPoint (fun _ => (1 / 2 : ℝ) • cosinePhase) = 1 := by
  norm_num [rowRadius, rowValue, surfaceEnergy, twoDirectionBand, nominalPoint,
    cosinePhase, restoringWeight, waveNumber_sq, waveSquare, unitX, unitY,
    PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, norm_smul, mul_pow]

theorem retained_mode_has_nonzero_omitted_error_and_correct_radius :
    rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => cosinePhase) -
      rowValue (fun _ : Fin 2 => cosinePhase) (retain {0} (fun _ => cosinePhase)) = 1 ∧
      rowRadius twoDirectionBand nominalPoint (fun i => if i ∈ ({0} : Finset (Fin 2)) then 0 else cosinePhase) ^ 2 = 1 / 2 ∧
      |rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => cosinePhase) -
        rowValue (fun _ : Fin 2 => cosinePhase) (retain {0} (fun _ => cosinePhase))| ≤
        rowRadius twoDirectionBand nominalPoint (fun i => if i ∈ ({0} : Finset (Fin 2)) then 0 else cosinePhase) *
          Real.sqrt (surfaceEnergy twoDirectionBand nominalPoint (fun _ => cosinePhase)) := by
  refine ⟨?_, ?_, omitted_observation_bound twoDirectionBand nominalPoint {0} _ _⟩
  · norm_num [rowValue, retain, cosinePhase, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two]
  · rw [rowRadius_sq]
    norm_num [twoDirectionBand, nominalPoint, cosinePhase, restoringWeight, waveNumber_sq,
      waveSquare, unitX, unitY, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem retaining_every_mode_has_zero_error (a : Fin 2 → PhaseVector) :
    rowValue (fun _ : Fin 2 => cosinePhase) a -
      rowValue (fun _ : Fin 2 => cosinePhase) (retain Finset.univ a) = 0 := by
  have full : retain Finset.univ a = a := by
    funext i
    simp [retain]
  rw [full, sub_self]

-- PublicBoundaryGuards

universe u v

section PublicStatementGuards

example : Type :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle

example : ∀ (_ : Rectangle) (_ : Horizontal → ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean

example : ∀ (r : Rectangle) (c : ℝ),
    r.mean (fun _ => c) = c :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_const

example : ∀ (r : Rectangle) {f g : Horizontal → ℝ}
    (_ : Continuous f) (_ : Continuous g),
    r.mean (f + g) = r.mean f + r.mean g :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_add

example : ∀ (r : Rectangle) (c : ℝ) (f : Horizontal → ℝ),
    r.mean (c • f) = c * r.mean f :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_smul

example : ∀ {ι : Type*} (r : Rectangle) (s : Finset ι)
    (f : ι → Horizontal → ℝ) (_ : ∀ i ∈ s, Continuous (f i)),
    r.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, r.mean (f i) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_sum

example : ∀ (_ : ℤ) (_ _ : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow

example : ∀ (_ : ℤ) (_ _ : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow

example : ∀ {a b : ℝ} (_ : a < b),
    cosWindow 0 a b = 1 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_zero

example : ∀ (a b : ℝ),
    sinWindow 0 a b = 0 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_zero

example : ∀ (n : ℤ) (_ : n ≠ 0) (a b : ℝ),
    cosWindow n a b = (Real.sin ((n : ℝ) * b) - Real.sin ((n : ℝ) * a)) /
      ((b - a) * (n : ℝ)) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_nonzero

example : ∀ (n : ℤ) (_ : n ≠ 0) (a b : ℝ),
    sinWindow n a b = (Real.cos ((n : ℝ) * a) - Real.cos ((n : ℝ) * b)) /
      ((b - a) * (n : ℝ)) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_nonzero

example : ∀ (_ : Rectangle) (_ : Wavevector),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.moment

example : ∀ (r : Rectangle) (k : Wavevector),
    r.mean (fun x => Real.cos (angle k x)) =
      cosWindow (k 0) (r.lower 0) (r.upper 0) * cosWindow (k 1) (r.lower 1) (r.upper 1) -
      sinWindow (k 0) (r.lower 0) (r.upper 0) * sinWindow (k 1) (r.lower 1) (r.upper 1) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.mean_cos

example : ∀ (r : Rectangle) (k : Wavevector),
    r.mean (fun x => Real.sin (angle k x)) =
      sinWindow (k 0) (r.lower 0) (r.upper 0) * cosWindow (k 1) (r.lower 1) (r.upper 1) +
      cosWindow (k 0) (r.lower 0) (r.upper 0) * sinWindow (k 1) (r.lower 1) (r.upper 1) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.mean_sin

example : ∀ (_ : Rectangle) (_ : Wavevector),
    PhaseVector →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional

example : ∀ (_ : Rectangle) (_ : Wavevector) (_ : Horizontal),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment

example : ∀ (_ : Rectangle) (_ : Wavevector) (_ : Horizontal),
    PhaseVector →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional

example : ∀ (r : Rectangle) (k : Wavevector) (a : PhaseVector),
    r.mean (height k a) = heightFunctional r k a :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.mean_height

example : ∀ (r : Rectangle) (k : Wavevector) (d : Horizontal) (a : PhaseVector),
    slopeFunctional r k d a = directionFactor k d * heightFunctional r k (rotate a) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_apply

example : ∀ (r : Rectangle) (k : Wavevector) (a : PhaseVector) (d : Horizontal),
    r.mean (slope k a d) = slopeFunctional r k d a :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.mean_slope

example : ∀ (r : Rectangle) (k : Wavevector) (a : PhaseVector),
    |heightFunctional r k a| ≤ ‖moment r k‖ * ‖a‖ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional_bound

example : ∀ (r : Rectangle) (k : Wavevector) (d : Horizontal),
    ‖slopeMoment r k d‖ = |directionFactor k d| * ‖moment r k‖ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment_norm

example : ∀ (r : Rectangle) (k : Wavevector) (d : Horizontal) (a : PhaseVector),
    |slopeFunctional r k d a| ≤ |directionFactor k d| * ‖moment r k‖ * ‖a‖ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_bound

example : ∀ {ι : Type*} [Fintype ι] (_ _ : ι → PhaseVector),
    ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue

example : ∀ {ι : Type*} [Fintype ι] (_ : Band ι) (_ : Point) (_ : ι → PhaseVector),
    ℝ :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (rows : ι → PhaseVector),
    0 ≤ rowRadius band p rows :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_nonneg

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (rows : ι → PhaseVector),
    rowRadius band p rows ^ 2 = ∑ i, ‖rows i‖ ^ 2 / restoringWeight p (band.frequency i) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_sq

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (rows a : ι → PhaseVector),
    |rowValue rows a| ≤ rowRadius band p rows * Real.sqrt (surfaceEnergy band p a) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_bound

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (rows : ι → PhaseVector),
    ∃ a : ι → PhaseVector, rowValue rows a = rowRadius band p rows ^ 2 ∧
      surfaceEnergy band p a = rowRadius band p rows ^ 2 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_attained

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (r : Rectangle) (a : ι → PhaseVector),
    r.mean (bandHeight band a) = rowValue (fun i => moment r (band.frequency i).wavevector) a :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_height

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (r : Rectangle) (a : ι → PhaseVector) (d : Horizontal),
    r.mean (bandSlope band a d) =
      rowValue (fun i => slopeMoment r (band.frequency i).wavevector d) a :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_slope

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (r : Rectangle) (a : ι → PhaseVector),
    |r.mean (bandHeight band a)| ≤
      rowRadius band p (fun i => moment r (band.frequency i).wavevector) *
        Real.sqrt (surfaceEnergy band p a) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.band_height_observation_bound

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (r : Rectangle) (a : ι → PhaseVector) (d : Horizontal),
    |r.mean (bandSlope band a d)| ≤
      rowRadius band p (fun i => slopeMoment r (band.frequency i).wavevector d) *
        Real.sqrt (surfaceEnergy band p a) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.band_slope_observation_bound

example : ∀ {ι : Type*} [DecidableEq ι] (_ : Finset ι) (_ : ι → PhaseVector) (_ : ι),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.retain

example : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (rows a : ι → PhaseVector),
    rowValue rows a - rowValue rows (retain s a) =
      rowValue (fun i => if i ∈ s then 0 else rows i) a :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_retained_difference

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) [DecidableEq ι] (p : Point) (s : Finset ι)
    (rows a : ι → PhaseVector),
    |rowValue rows a - rowValue rows (retain s a)| ≤
      rowRadius band p (fun i => if i ∈ s then 0 else rows i) * Real.sqrt (surfaceEnergy band p a) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.omitted_observation_bound

example : Rectangle :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarterPatch

example : Rectangle :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.wholePatch

example : moment quarterPatch unitX.wavevector = WithLp.toLp 2 ![2 * Real.sqrt 2 / Real.pi, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch unitY.wavevector = WithLp.toLp 2 ![2 * Real.sqrt 2 / Real.pi, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch doubleX.wavevector = WithLp.toLp 2 ![0, 2 * Real.sqrt 2 / Real.pi] ∧
      moment quarterPatch diagonal.wavevector = WithLp.toLp 2 ![0, 8 * Real.sqrt 2 / Real.pi ^ 2] :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarter_rectangle_actual_phase_moments

example : quarterPatch.mean (height unitX.wavevector signedPhases) = 0 ∧
      quarterPatch.mean (height doubleX.wavevector signedPhases) = -(2 * Real.sqrt 2 / Real.pi) ∧
      quarterPatch.mean (height diagonal.wavevector signedPhases) = -(8 * Real.sqrt 2 / Real.pi ^ 2) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.rectangle_attenuation_uses_both_signed_phases

example : ∀ (k : Frequency),
    moment wholePatch k.wavevector = 0 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_moment_vanishes

example : ∀ (k : Frequency) (a : PhaseVector)
    (d : Horizontal),
    wholePatch.mean (height k.wavevector a) = 0 ∧ wholePatch.mean (slope k.wavevector a d) = 0 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_cancels_actual_height_and_slope

example : quarterPatch.mean (bandHeight twoDirectionBand (fun _ => cosinePhase)) = 4 * Real.sqrt 2 / Real.pi ∧
      (∑ i : Fin 2, (quarterPatch.mean (height (twoDirectionBand.frequency i).wavevector cosinePhase)) ^ 2) <
        quarterPatch.mean (bandHeight twoDirectionBand (fun _ => cosinePhase)) ^ 2 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.reinforcing_scalar_modes_exceed_sum_of_modal_error_squares

example : rowRadius twoDirectionBand nominalPoint (fun _ => cosinePhase) = 1 ∧
      rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => (1 / 2 : ℝ) • cosinePhase) = 1 ∧
      surfaceEnergy twoDirectionBand nominalPoint (fun _ => (1 / 2 : ℝ) • cosinePhase) = 1 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.concrete_row_radius_is_sharp

example : rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => cosinePhase) -
      rowValue (fun _ : Fin 2 => cosinePhase) (retain {0} (fun _ => cosinePhase)) = 1 ∧
      rowRadius twoDirectionBand nominalPoint (fun i => if i ∈ ({0} : Finset (Fin 2)) then 0 else cosinePhase) ^ 2 = 1 / 2 ∧
      |rowValue (fun _ : Fin 2 => cosinePhase) (fun _ => cosinePhase) -
        rowValue (fun _ : Fin 2 => cosinePhase) (retain {0} (fun _ => cosinePhase))| ≤
        rowRadius twoDirectionBand nominalPoint (fun i => if i ∈ ({0} : Finset (Fin 2)) then 0 else cosinePhase) *
          Real.sqrt (surfaceEnergy twoDirectionBand nominalPoint (fun _ => cosinePhase)) :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retained_mode_has_nonzero_omitted_error_and_correct_radius

example : ∀ (a : Fin 2 → PhaseVector),
    rowValue (fun _ : Fin 2 => cosinePhase) a -
      rowValue (fun _ : Fin 2 => cosinePhase) (retain Finset.univ a) = 0 :=
  @Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retaining_every_mode_has_zero_error

example : Rectangle → Horizontal :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.lower

example : Rectangle → Horizontal :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.upper

example : ∀ r : Rectangle, ∀ i, r.lower i < r.upper i :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.positive

example : (lower upper : Horizontal) → (∀ i, lower i < upper i) → Rectangle :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mk

example : {motive : Rectangle → Sort u} →
    ((lower upper : Horizontal) → (positive : ∀ i, lower i < upper i) →
      motive ⟨lower, upper, positive⟩) → (t : Rectangle) → motive t :=
  @Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.rec

end PublicStatementGuards

section PublicValueGuards

example (r : Rectangle) (f : Horizontal → ℝ) :
    Rectangle.mean r f =
      ((r.upper 0 - r.lower 0)⁻¹ * ∫ u in r.lower 0..r.upper 0,
        (r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, f ![u, v]) := rfl

example (n : ℤ) (a b : ℝ) :
    cosWindow n a b =
      ((b - a)⁻¹ * ∫ x in a..b, Real.cos ((n : ℝ) * x)) := rfl

example (n : ℤ) (a b : ℝ) :
    sinWindow n a b =
      ((b - a)⁻¹ * ∫ x in a..b, Real.sin ((n : ℝ) * x)) := rfl

example (r : Rectangle) (k : Wavevector) :
    moment r k =
      (let c0 := cosWindow (k 0) (r.lower 0) (r.upper 0)
      let s0 := sinWindow (k 0) (r.lower 0) (r.upper 0)
      let c1 := cosWindow (k 1) (r.lower 1) (r.upper 1)
      let s1 := sinWindow (k 1) (r.lower 1) (r.upper 1)
      WithLp.toLp 2 ![Real.sqrt 2 * (c0 * c1 - s0 * s1), Real.sqrt 2 * (s0 * c1 + c0 * s1)]) := rfl

example (r : Rectangle) (k : Wavevector) :
    heightFunctional r k =
      (innerSL ℝ (moment r k)) := rfl

example (r : Rectangle) (k : Wavevector) (d : Horizontal) :
    slopeMoment r k d =
      (directionFactor k d • (-rotate (moment r k))) := rfl

example (r : Rectangle) (k : Wavevector) (d : Horizontal) :
    slopeFunctional r k d =
      (innerSL ℝ (slopeMoment r k d)) := rfl

example {ι : Type*} [Fintype ι] (rows a : ι → PhaseVector) :
    rowValue rows a =
      (∑ i, inner ℝ (rows i) (a i)) := rfl

example {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (rows : ι → PhaseVector) :
    rowRadius band p rows =
      (Real.sqrt (∑ i, ‖rows i‖ ^ 2 / restoringWeight p (band.frequency i))) := rfl

example {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → PhaseVector) (i : ι) :
    retain s a i =
      (if i ∈ s then a i else 0) := rfl

example (lower upper : Horizontal) (positive : ∀ i, lower i < upper i) :
    (Rectangle.mk lower upper positive).lower = lower ∧
      (Rectangle.mk lower upper positive).upper = upper := ⟨rfl, rfl⟩

example : quarterPatch.lower = 0 ∧ quarterPatch.upper = ![Real.pi / 2, Real.pi / 2] := ⟨rfl, rfl⟩

example : wholePatch.lower = 0 ∧ wholePatch.upper = ![period, period] := ⟨rfl, rfl⟩

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceFiniteFootprintRegressions

-- ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_const

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_add

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_smul

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mean_sum

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_zero

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_zero

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.cosWindow_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.sinWindow_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.moment

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.mean_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.mean_cos

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.mean_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.mean_sin

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.mean_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.mean_height

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_apply

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.mean_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.mean_slope

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.heightFunctional_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.slopeMoment_norm

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.slopeFunctional_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_sq

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowRadius_attained

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_height

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.band_mean_slope

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.band_height_observation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.band_height_observation_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.band_slope_observation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.band_slope_observation_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.retain

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_retained_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.rowValue_retained_difference

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.omitted_observation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.omitted_observation_bound

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarterPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarterPatch

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.wholePatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.wholePatch

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarter_rectangle_actual_phase_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.quarter_rectangle_actual_phase_moments

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.rectangle_attenuation_uses_both_signed_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.rectangle_attenuation_uses_both_signed_phases

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_moment_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_moment_vanishes

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_cancels_actual_height_and_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.whole_period_cancels_actual_height_and_slope

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.reinforcing_scalar_modes_exceed_sum_of_modal_error_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.reinforcing_scalar_modes_exceed_sum_of_modal_error_squares

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.concrete_row_radius_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.concrete_row_radius_is_sharp

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retained_mode_has_nonzero_omitted_error_and_correct_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retained_mode_has_nonzero_omitted_error_and_correct_radius

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retaining_every_mode_has_zero_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprintRegressions.retaining_every_mode_has_zero_error

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.lower

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.upper

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.positive

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mk

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.rec
