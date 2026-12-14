import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWakeCell

/-! The exact scalar unit-height solve at a nonzero Fourier wave. Both phases
use the same residual, and the transverse block has zero initial data. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal

open Continuation
open GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource Capture
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev ScalarState := Fin 17 → ℚ

/-- The scalar solve includes poloidal velocity and height. Its extension to
the full Galerkin chart fills the transverse velocity block with zero. -/
def state (u : Fin 8 → ℚ) (h : ℚ) : ScalarState := fun row =>
  match rowKind row with
  | .poloidal i => u i
  | .transverse _ => 0
  | .height => h

@[simp] theorem state_poloidal (u : Fin 8 → ℚ) (h : ℚ) (i : Fin 8) :
    state u h (poloidalRow i) = u i := by simp [state]

@[simp] theorem state_transverse (u : Fin 8 → ℚ) (h : ℚ) (i : Fin 8) :
    state u h (transverseRow i) = 0 := by simp [state]

@[simp] theorem state_height (u : Fin 8 → ℚ) (h : ℚ) :
    state u h heightRow = h := rfl

def unitInitial : ScalarState := state 0 1

/-- Undivided stage residual in the native rational poloidal solve. -/
def residual (c : WindCell) (k : Frequency) (old : ScalarState) (stages : Fin 2 → ScalarState)
    (j : Fin 2) (r : Fin 17) : ℚ :=
  ∑ i : Fin 17, activeQ c.order i *
    (massQ c.parameters k i r * stageRateQ c.method c.duration
      (old i) (stages 0 i) (stages 1 i) j + spatialQ c.parameters k i r * stages j i)

structure UnitStep (c : WindCell) (k : Frequency) where
  poloidal : Fin 2 → Fin 8 → ℚ
  height : Fin 2 → ℚ
  poloidalRows : ∀ (j : Fin 2) (i : Fin 8), j.val < stageCount c.method →
    c.ActiveRow (poloidalRow i) →
      residual c k unitInitial (fun a => state (poloidal a) (height a)) j (poloidalRow i) = 0
  heightRows : ∀ j : Fin 2, j.val < stageCount c.method →
    residual c k unitInitial (fun a => state (poloidal a) (height a)) j heightRow = 0

def UnitStep.stage {c : WindCell} {k : Frequency} (step : UnitStep c k) (j : Fin 2) :
    ScalarState := state (step.poloidal j) (step.height j)

def UnitStep.endpoint {c : WindCell} {k : Frequency} (step : UnitStep c k) : ScalarState :=
  step.stage (lastStage c.method)

@[simp] theorem UnitStep.stage_transverse {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (j : Fin 2) (i : Fin 8) : step.stage j (transverseRow i) = 0 := by simp [UnitStep.stage]

private theorem residual_transverse (c : WindCell) (k : Frequency) (u : Fin 2 → Fin 8 → ℚ)
    (h : Fin 2 → ℚ) (j : Fin 2) (i : Fin 8) :
    residual c k unitInitial (fun a => state (u a) (h a)) j (transverseRow i) = 0 := by
  unfold residual
  apply Finset.sum_eq_zero
  intro r _
  rcases row_cases r with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · simp [massQ, spatialQ]
  · cases c.method <;> simp [massQ, spatialQ, unitInitial, stageRateQ]
  · simp [massQ, spatialQ]

theorem UnitStep.rows {c : WindCell} {k : Frequency} (step : UnitStep c k) (j : Fin 2) (r : Fin 17)
    (time : j.val < stageCount c.method) (active : c.ActiveRow r) :
    residual c k unitInitial step.stage j r = 0 := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · exact step.poloidalRows j i time active
  · exact residual_transverse c k step.poloidal step.height j i
  · exact step.heightRows j time

def integerSquare (k : Frequency) : ℤ := k.wavevector 0 ^ 2 + k.wavevector 1 ^ 2

theorem lambda_same_square (p : RationalParameters) {k l : Frequency}
    (same : integerSquare k = integerSquare l) : p.lambda k = p.lambda l := by
  have sameQ : (k.wavevector 0 : ℚ)^2 + (k.wavevector 1 : ℚ)^2 =
      (l.wavevector 0 : ℚ)^2 + (l.wavevector 1 : ℚ)^2 := by
    exact_mod_cast same
  unfold RationalParameters.lambda
  rw [sameQ]

theorem massQ_same_square (p : RationalParameters) {k l : Frequency}
    (same : integerSquare k = integerSquare l) (trial test : Fin 17) :
    massQ p k trial test = massQ p l trial test := by
  unfold massQ
  split <;> simp [poloidalMassQ, transverseMassQ, lambda_same_square p same]

theorem spatialQ_same_square (p : RationalParameters) {k l : Frequency}
    (same : integerSquare k = integerSquare l) (trial test : Fin 17) :
    spatialQ p k trial test = spatialQ p l trial test := by
  unfold spatialQ
  split <;> simp [poloidalStrainQ, transverseStrainQ, RationalParameters.restoring, lambda_same_square p same]

theorem residual_same_square (c : WindCell) {k l : Frequency} (same : integerSquare k = integerSquare l)
    (old : ScalarState) (stages : Fin 2 → ScalarState) (j : Fin 2) (r : Fin 17) :
    residual c k old stages j r = residual c l old stages j r := by
  simp only [residual, massQ_same_square c.parameters same, spatialQ_same_square c.parameters same]

/-- A cached unit solve is reusable across directions with the same squared frequency. -/
def UnitStep.reuse {c : WindCell} {k l : Frequency} (step : UnitStep c k)
    (same : integerSquare k = integerSquare l) : UnitStep c l :=
  ⟨step.poloidal, step.height,
    fun j i time active =>
      (residual_same_square c same _ _ _ _).symm.trans (step.poloidalRows j i time active),
    fun j time => (residual_same_square c same _ _ _ _).symm.trans (step.heightRows j time)⟩

private theorem rate_mul (c : WindCell) (a x y z : ℚ) (j : Fin 2) :
    stageRateQ c.method c.duration (a * x) (a * y) (a * z) j =
      a * stageRateQ c.method c.duration x y z j := by
  cases c.method <;> fin_cases j <;> simp [stageRateQ, div_eq_mul_inv] <;> ring

abbrev PhaseLimbs := Fin 3 → Fin 2 → ℚ

/-- Insert each real orthonormal cosine and sine phase into one exact limb. -/
def bandLimb (states : Fin 3 → ScalarState) (a : PhaseLimbs) : StageState where
  velocity := fun s m ph i => match s with
    | .poloidal => a m ph * states m (poloidalRow i)
    | .transverse => a m ph * states m (transverseRow i)
  height := fun m ph => a m ph * states m heightRow

@[simp] theorem bandLimb_coordinate (states : Fin 3 → ScalarState) (a : PhaseLimbs)
    (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
    (bandLimb states a).coordinate m r ph = a m ph * states m r := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp [bandLimb]

def bandInitial (a b : PhaseLimbs) : Wake.SplitState :=
  ⟨bandLimb (fun _ => unitInitial) a, bandLimb (fun _ => unitInitial) b⟩

def bandStages (c : WindCell) (steps : ∀ m : Fin 3, UnitStep c (c.frequency m))
    (a b : PhaseLimbs) : Wake.SplitStages :=
  fun j => ⟨bandLimb (fun m => (steps m).stage j) a, bandLimb (fun m => (steps m).stage j) b⟩

private theorem forceQ_zero_load (c : WindCell) (k : Frequency) (r : Fin 17) (ph : Fin 2) :
    forceQ c.parameters k TractionQ.zero r ph = 0 := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    simp [forceQ, poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ, TractionQ.zero]

theorem bandLimb_fits (c : WindCell) (steps : ∀ m : Fin 3, UnitStep c (c.frequency m))
    (a : PhaseLimbs) :
    c.zeroLoad.Fits (bandLimb (fun _ => unitInitial) a)
      (fun j => bandLimb (fun m => (steps m).stage j) a) := by
  intro m j r ph time active
  simp only [WindCell.rowResidual, WindCell.zeroLoad_load, forceQ_zero_load, sub_zero,
    stageRate_coordinate, bandLimb_coordinate]
  dsimp only [WindCell.zeroLoad]
  simp only [rate_mul]
  have scaled :
      (∑ i : Fin 17, activeQ c.order i *
        (massQ c.parameters (c.frequency m) i r *
            (a m ph * stageRateQ c.method c.duration (unitInitial i)
              ((steps m).stage 0 i) ((steps m).stage 1 i) j) +
          spatialQ c.parameters (c.frequency m) i r * (a m ph * (steps m).stage j i))) =
        a m ph * residual c (c.frequency m) unitInitial (steps m).stage j r := by
    unfold residual
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [scaled, (steps m).rows j r time active, mul_zero]

theorem band_fits (c : WindCell) (steps : ∀ m : Fin 3, UnitStep c (c.frequency m))
    (a b : PhaseLimbs) :
    Wake.Homogeneous c (bandInitial a b) (bandStages c steps a b) :=
  ⟨bandLimb_fits c steps a, bandLimb_fits c steps b⟩

def phaseValue (a b : ℚ) : ℝ := (a : ℝ) + (Real.sqrt 2)⁻¹ * (b : ℝ)

def scalePhases (s : ScalarState) (a b : Fin 2 → ℚ) : Coefficients :=
  fun r ph => phaseValue (a ph) (b ph) * (s r : ℝ)

theorem bandInitial_coefficients (a b : PhaseLimbs) (m : Fin 3) :
    (bandInitial a b).coefficients m = scalePhases unitInitial (a m) (b m) := by
  funext r ph
  simp [bandInitial, Wake.SplitState.coefficients, carryCoefficients, StageState.coefficients, scalePhases,
    phaseValue]
  ring

theorem bandStages_coefficients (c : WindCell) (steps : ∀ m : Fin 3, UnitStep c (c.frequency m))
    (a b : PhaseLimbs) (j : Fin 2) (m : Fin 3) :
    (bandStages c steps a b j).coefficients m = scalePhases ((steps m).stage j) (a m) (b m) := by
  funext r ph
  simp [bandStages, Wake.SplitState.coefficients, carryCoefficients, StageState.coefficients, scalePhases,
    phaseValue]
  ring

/-- Package one modal row in the existing physical row evaluator. This
keeps the source parameters, vertical order and time discretization. -/
def unforcedMode (c : WindCell) (k : Frequency) : WindCell :=
  { c.zeroLoad with frequency := fun _ => k }

def UnitStep.atMode {c : WindCell} {k : Frequency} (step : UnitStep c k) :
    UnitStep (unforcedMode c k) k :=
  ⟨step.poloidal, step.height, step.poloidalRows, step.heightRows⟩

@[simp] theorem UnitStep.atMode_stage {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (j : Fin 2) : step.atMode.stage j = step.stage j := rfl

def form (c : WindCell) (k : Frequency) (x : Coefficients) :
    W c.parameters.parameters.semanticPoint k :=
  value c.parameters.parameters k (c.order .poloidal) (c.order .transverse) x

def physicalState (c : WindCell) (k : Frequency) (x : Coefficients) :
    X c.parameters.parameters.semanticPoint k :=
  stateInclusion c.parameters.parameters.semanticPoint k (form c k x)

/-- The zero-load weak residual against an original Galerkin basis test at
this wave, with the rate of the original BE or Radau interpolant. -/
def physicalStageRow (c : WindCell) (k : Frequency) (old : Coefficients)
    (stages : Fin 2 → Coefficients) (j : Fin 2) (r : Fin 17) (ph : Fin 2) : ℝ :=
  let p := c.parameters.parameters
  fullResidual p.semanticPoint k
    (physicalState c k (Temporal.rate c.method (c.duration : ℝ) old stages j))
    (form c k (stages j)) 0 (basisForm p k r ph)

theorem UnitStep.physical_rows {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (a b : Fin 2 → ℚ) (j : Fin 2) (r : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount c.method) (active : c.ActiveRow r) :
    physicalStageRow c k (scalePhases unitInitial a b) (fun n => scalePhases (step.stage n) a b)
      j r ph = 0 := by
  let mode := unforcedMode c k
  let steps : ∀ m : Fin 3, UnitStep mode (mode.frequency m) := fun _ => step.atMode
  have rows := (band_fits mode steps (fun _ => a) (fun _ => b)).physical_rows 0 j r ph time active
  have initial := bandInitial_coefficients (fun _ => a) (fun _ => b) 0
  have stages (n : Fin 2) :
      (bandStages mode steps (fun _ => a) (fun _ => b) n).coefficients 0 = scalePhases (step.stage n) a b :=
    bandStages_coefficients mode steps (fun _ => a) (fun _ => b) n 0
  unfold WindCell.physicalStageRow at rows
  rw [initial, WindCell.zeroLoad_load] at rows
  simp_rw [stages] at rows
  unfold WindCell.physicalRow at rows
  dsimp only [mode, unforcedMode, WindCell.zeroLoad] at rows
  rw [physical_zero_load] at rows
  exact rows

/-- The certified stages satisfy the weak equation against every test in
the original-order Galerkin space at this wave. -/
theorem UnitStep.physical_test {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (a b : Fin 2 → ℚ) (j : Fin 2) (time : j.val < stageCount c.method) (test : Coefficients) :
    let p := c.parameters.parameters
    let rate := Temporal.rate c.method (c.duration : ℝ) (scalePhases unitInitial a b)
      (fun n => scalePhases (step.stage n) a b) j
    fullResidual p.semanticPoint k (physicalState c k rate)
      (form c k (scalePhases (step.stage j) a b)) 0 (form c k test) = 0 := by
  dsimp only
  unfold form
  rw [residual_work, rowWork]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ph _ => ?_
  change active (c.order .poloidal) (c.order .transverse) r * test r ph *
    physicalStageRow c k (scalePhases unitInitial a b) (fun n => scalePhases (step.stage n) a b) j r ph = 0
  by_cases activeRow : c.ActiveRow r
  · rw [step.physical_rows a b j r ph time activeRow, mul_zero]
  · have inactive : active (c.order .poloidal) (c.order .transverse) r = 0 := by
      unfold WindCell.ActiveRow active at *
      split_ifs at * <;> simp_all
    rw [inactive, zero_mul, zero_mul]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal
