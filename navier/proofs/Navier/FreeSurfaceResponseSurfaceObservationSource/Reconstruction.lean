import Navier.FreeSurfaceResponseSurfaceObservationSource.Admission
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeChart
import Navier.FreeSurfaceResponseSurfaceObservationSource.Weights
import Navier.FreeSurfaceResponseSurfaceObservationSource.HeightArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.ReconstructionCalls
import Navier.FreeSurfaceResponse.CatalogueObservation.Temporal

/-! Exact original-word heights from the actual emitted complete reconstruction.
The common coefficient scale cancels only after signed temporal combination.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Reconstruction

open Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open SharedArithmetic
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩

private theorem entry_zero {T : Type} (values : Array T 3#usize) :
    entry values 0 = entry values ⟨(0 : Fin 3).val,(0 : Fin 3).isLt⟩ := by
  rfl

private theorem entry_one {T : Type} (values : Array T 3#usize) :
    entry values 1 = entry values ⟨(1 : Fin 3).val,(1 : Fin 3).isLt⟩ := by
  apply congrArg (entry values)
  apply Fin.ext
  change 1 % (3#usize).val = 1
  exact Nat.mod_eq_of_lt (by decide)

private theorem entry_two {T : Type} (values : Array T 3#usize) :
    entry values 2 = entry values ⟨(2 : Fin 3).val,(2 : Fin 3).isLt⟩ := by
  apply congrArg (entry values)
  apply Fin.ext
  change 2 % (3#usize).val = 2
  exact Nat.mod_eq_of_lt (by decide)

private theorem euler_algebra (scale u t a b c : ℝ) (scaleNonzero : scale ≠ 0) (uNonzero : u ≠ 0) :
    scale * ((2*(u^2-t*u))*a + (2*t*u)*b + 0*c) / (2*scale*u^2) =
      (1-t/u)*a + (t/u)*b := by
  field_simp [scaleNonzero,uNonzero]
  ring

private theorem radau_algebra (scale u t a b c : ℝ) (scaleNonzero : scale ≠ 0) (uNonzero : u ≠ 0) :
    scale * ((2*(u^2-4*t*u+3*t^2))*a + (9*(t*u-t^2))*b + (3*t^2-t*u)*c) / (2*scale*u^2) =
      (1-4*(t/u)+3*(t/u)^2)*a + (9/2)*(t/u)*(1-t/u)*b + (1/2)*(t/u)*(3*(t/u)-1)*c := by
  field_simp [scaleNonzero,uNonzero]

private theorem cast_euler (u t : ℕ) (w0 w1 w2 : ℤ)
    (first : w0 = 2*((u : ℤ)^2-(t : ℤ)*u)) (middle : w1 = 2*(t : ℤ)*u) (last : w2 = 0) :
    (w0 : ℝ) = 2*((u : ℝ)^2-(t : ℝ)*u) ∧ (w1 : ℝ) = 2*(t : ℝ)*u ∧ (w2 : ℝ) = 0 := by
  exact ⟨by exact_mod_cast first,by exact_mod_cast middle,by exact_mod_cast last⟩

private theorem cast_radau (u t : ℕ) (w0 w1 w2 : ℤ)
    (first : w0 = 2*((u : ℤ)^2-4*(t : ℤ)*u+3*(t : ℤ)^2))
    (middle : w1 = 9*((t : ℤ)*u-(t : ℤ)^2)) (last : w2 = 3*(t : ℤ)^2-(t : ℤ)*u) :
    (w0 : ℝ) = 2*((u : ℝ)^2-4*(t : ℝ)*u+3*(t : ℝ)^2) ∧
      (w1 : ℝ) = 9*((t : ℝ)*u-(t : ℝ)^2) ∧ (w2 : ℝ) = 3*(t : ℝ)^2-(t : ℝ)*u := by
  exact ⟨by exact_mod_cast first,by exact_mod_cast middle,by exact_mod_cast last⟩

private def weightsAt (u t stages : ℕ) (index : Fin 3) : ℤ :=
  let u : ℤ := u
  let t : ℤ := t
  if stages = 1 then
    match index.val with | 0 => 2*(u^2-t*u) | 1 => 2*t*u | _ => 0
  else match index.val with
    | 0 => 2*(u^2-4*t*u+3*t^2) | 1 => 9*(t*u-t^2) | _ => 3*t^2-t*u

private theorem interpolation_values (u t stages : ℕ) (weights : Fin 3 → ℤ)
    (weightsExact : ∀ index, weights index = weightsAt u t stages index)
    (scale theta a b c : ℝ) (scalePositive : 0 < scale) (timePositive : 0 < (u : ℝ))
    (thetaExact : theta = (t : ℝ) / (u : ℝ)) :
    scale * ((weights 0 : ℝ)*a + (weights 1 : ℝ)*b + (weights 2 : ℝ)*c) /
      (2*scale*(u : ℝ)^2) =
      if stages = 1 then CatalogueObservation.Temporal.eulerHeight a b theta
      else CatalogueObservation.Temporal.radauHeight a b c theta := by
  have w0 := weightsExact 0
  have w1 := weightsExact 1
  have w2 := weightsExact 2
  by_cases euler : stages = 1
  · simp only [weightsAt,if_pos euler] at w0 w1 w2
    obtain ⟨first,middle,last⟩ := cast_euler u t _ _ _ w0 w1 w2
    rw [first,middle,last,if_pos euler,thetaExact]
    exact euler_algebra scale (u : ℝ) (t : ℝ) a b c scalePositive.ne' timePositive.ne'
  · simp only [weightsAt,if_neg euler] at w0 w1 w2
    obtain ⟨first,middle,last⟩ := cast_radau u t _ _ _ w0 w1 w2
    rw [first,middle,last,if_neg euler,thetaExact]
    exact radau_algebra scale (u : ℝ) (t : ℝ) a b c scalePositive.ne' timePositive.ne'

private theorem interpolation (row : RowWords) (stages : Usize) (time : kernel.TimeChart)
    (weights : Weights.Values) (weightsExact : Weights.Meaning time stages weights)
    (sameStages : row.temporal.stages = stages) (scale theta : ℝ)
    (scalePositive : 0 < scale) (timePositive : 0 < (natDenote time.denominator : ℝ))
    (thetaExact : theta = (natDenote time.numerator : ℝ) / (natDenote time.denominator : ℝ)) :
    scale * ((intDenote (entry weights ⟨(0 : Fin 3).val,(0 : Fin 3).isLt⟩) : ℝ) * wordValue row.source_height.val +
      (intDenote (entry weights ⟨(1 : Fin 3).val,(1 : Fin 3).isLt⟩) : ℝ) * wordValue (entry row.stage_height 0).val +
      (intDenote (entry weights ⟨(2 : Fin 3).val,(2 : Fin 3).isLt⟩) : ℝ) * wordValue (entry row.stage_height 1).val) /
        (2 * scale * (natDenote time.denominator : ℝ)^2) = heightValue row theta := by
  have arithmetic := interpolation_values (natDenote time.denominator) (natDenote time.numerator)
    stages.val (fun index : Fin 3 => intDenote (entry weights ⟨index.val,index.isLt⟩))
    weightsExact scale theta (wordValue row.source_height.val) (wordValue (entry row.stage_height 0).val)
    (wordValue (entry row.stage_height 1).val) scalePositive timePositive thetaExact
  have stageValue := congrArg UScalar.val sameStages
  have height := CatalogueObservation.Temporal.height_formula row theta
  have sameHeight : heightValue row theta =
      if stages.val = 1 then
        CatalogueObservation.Temporal.eulerHeight (wordValue row.source_height.val)
          (wordValue (entry row.stage_height 0).val) theta
      else CatalogueObservation.Temporal.radauHeight (wordValue row.source_height.val)
        (wordValue (entry row.stage_height 0).val) (wordValue (entry row.stage_height 1).val) theta :=
    height.trans (congrArg (fun count : ℕ => if count = 1 then
      CatalogueObservation.Temporal.eulerHeight (wordValue row.source_height.val)
        (wordValue (entry row.stage_height 0).val) theta
      else CatalogueObservation.Temporal.radauHeight (wordValue row.source_height.val)
        (wordValue (entry row.stage_height 0).val) (wordValue (entry row.stage_height 1).val) theta) stageValue)
  exact arithmetic.trans sameHeight.symm

structure Meaning (words : CatalogueObservationWords) (values : EnergyValues.Heights)
    (denominator : reference.NonZeroRegister 96#usize) : Prop where
  positive : 0 < natDenote denominator
  heights : ∀ mode phase,
    EnergyValues.numerator values mode phase / (natDenote denominator : ℝ) =
      heightValue (CapturedWords.rows words mode phase) (wordValue words.time.bits.val)
  normalized : ∀ mode phase, WordAdmission.Normalized (entry values (EnergyValues.slot mode phase))

theorem successful (words : CatalogueObservationWords) (inputs : kernel.Inputs) (time : kernel.TimeChart)
    (admitted : Admission.Meaning words inputs) (timed : TimeChart.Meaning words.time time)
    (weights : Weights.Values)
    (sameStages : ∀ mode phase, (CapturedWords.rows words mode phase).temporal.stages =
      (CapturedWords.rows words 0 0).temporal.stages)
    (weightsCall : kernel.temporal_weights time (CapturedWords.rows words 0 0).temporal.stages = ok (.Ok weights))
    (denominator : reference.NonZeroRegister 96#usize)
    (denominatorCall : kernel.height_denominator inputs time = ok (.Ok denominator))
    (heights : EnergyValues.Heights) (actual : kernel.reconstruct words inputs weights = ok (.Ok heights)) :
    Meaning words heights denominator := by
  have weightMeaning := (Weights.successful _ _ _ weightsCall).2
  obtain ⟨positive,denominatorEq⟩ := HeightArithmetic.denominator_successful inputs time denominator denominatorCall
  have calls := ReconstructionCalls.successful words inputs weights heights actual
  have denominatorReal : (natDenote denominator : ℝ) =
      2 * WordMeaning.scale inputs.fractional_bits * (natDenote time.denominator : ℝ)^2 := by
    rw [denominatorEq,admitted.scale_exact]
    push_cast
    rfl
  have timePositive : 0 < (natDenote time.denominator : ℝ) := by exact_mod_cast timed.positive
  have source (mode : Fin 3) (phase : Fin 2) :
      (intDenote (entry heights (EnergyValues.slot mode phase)) : ℝ) =
        WordMeaning.scale inputs.fractional_bits *
          ((intDenote (entry weights ⟨(0 : Fin 3).val,(0 : Fin 3).isLt⟩) : ℝ) * wordValue (CapturedWords.rows words mode phase).source_height.val +
            (intDenote (entry weights ⟨(1 : Fin 3).val,(1 : Fin 3).isLt⟩) : ℝ) * wordValue (entry (CapturedWords.rows words mode phase).stage_height 0).val +
            (intDenote (entry weights ⟨(2 : Fin 3).val,(2 : Fin 3).isLt⟩) : ℝ) * wordValue (entry (CapturedWords.rows words mode phase).stage_height 1).val) ∧
        WordAdmission.Normalized (entry heights (EnergyValues.slot mode phase)) := by
    obtain ⟨computed,called,retained⟩ := calls
      ⟨(EnergyValues.slot mode phase).val,(EnergyValues.slot mode phase).isLt⟩
      (EnergyValues.slot mode phase).isLt
    rw [ReconstructionCalls.flat_slot] at called
    have exact := HeightArithmetic.numerator_successful _ _ admitted.bound weights computed called
    simpa only [retained,entry_zero weights,entry_one weights,entry_two weights] using exact
  refine ⟨positive,?_,fun mode phase => (source mode phase).2⟩
  intro mode phase
  unfold EnergyValues.numerator
  rewrite [(source mode phase).1,denominatorReal]
  exact interpolation _ _ time weights weightMeaning (sameStages mode phase) _ _
    (WordMeaning.scale_positive _) timePositive timed.exact.symm

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.Reconstruction
