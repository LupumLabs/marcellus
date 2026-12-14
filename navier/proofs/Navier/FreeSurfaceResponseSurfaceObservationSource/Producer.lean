import Navier.FreeSurfaceResponseSurfaceObservationSource.Returned
import Navier.FreeSurfaceResponseSurfaceObservationSource.Roots

/-! Complete successful original-word evaluation and its outward full-torus
observation consumer. Native authentication/borrowing/budget and any continuum
or optical model remain separate boundaries. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Producer

open Navier.FreeSurfaceResponse CatalogueObservation
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open SharedArithmetic
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure Meaning (words : CatalogueObservationWords) (output : Components) : Prop where
  time_admitted : TimeWord.Admitted words.time.bits.val
  reconstruction : Reconstruction.Meaning words output.heights output.height_denominator
  energies : Returned.EnergyMeaning words output
  full_root : output.full_nz.lower_q64.val ≤ 2^64 ∧
    output.full_nz.lower_q64.val^2 * (natDenote output.energy_denominator + natDenote output.full) ≤
      2^128 * natDenote output.energy_denominator
  retained_root : output.retained_nz.lower_q64.val ≤ 2^64 ∧
    output.retained_nz.lower_q64.val^2 * (natDenote output.energy_denominator + natDenote output.retained) ≤
      2^128 * natDenote output.energy_denominator
  difference_root : output.difference_q64.val ≤ 2^64 ∧
    min (natDenote output.omitted) (natDenote output.energy_denominator) * 2^128 ≤
      output.difference_q64.val^2 * natDenote output.energy_denominator

/-- The actual complete source call identifies all six signed original-word
coefficients, all three exact energies, their partition and all rounded bounds.
No caller-supplied coefficient/energy certificate or fit premise is used. -/
theorem original_words_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output)) :
    Meaning (CapturedWords.packet receipt time mask) output := by
  obtain ⟨inputs,chart,weights,calls⟩ := Evaluation.successful _ output actual
  have admitted := Admission.successful _ inputs calls.admission
  have timed := TimeChart.successful _ chart calls.time_chart
  have reconstructed := Reconstruction.successful _ inputs chart admitted timed weights
    (CapturedWords.same_stages receipt time mask) calls.temporal _ calls.height_denominator _ calls.reconstruct
  have generated := Returned.energies_successful _ inputs admitted output reconstructed calls.energies
  exact ⟨timed.admitted,reconstructed,generated,
    Roots.inverse_root_successful _ _ generated.positive _ calls.full_root,
    Roots.inverse_root_successful _ _ generated.positive _ calls.retained_root,
    Roots.difference_root_successful _ _ generated.positive _ calls.difference_root⟩

/-- Successful evaluation and the existing actual receipt capture ancestry
refer to literally the same six original rows. -/
theorem captured_words_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output)) :
    Meaning (CapturedWords.packet receipt time mask) output ∧
      ∀ mode phase, NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
          ok (some (CapturedWords.rows (CapturedWords.packet receipt time mask) mode phase)) :=
  ⟨original_words_successful receipt time mask output actual,CapturedWords.original_capture receipt time mask⟩

private theorem lower_real (q denominator numerator : ℕ)
    (comparison : q^2 * (denominator+numerator) ≤ 2^128 * denominator) :
    (q : ℝ)^2 * ((denominator : ℝ)+(numerator : ℝ)) ≤ q64Unit^2 * (denominator : ℝ) := by
  have casted : (q : ℝ)^2 * ((denominator : ℝ)+(numerator : ℝ)) ≤ (2 : ℝ)^128 * (denominator : ℝ) := by
    exact_mod_cast comparison
  simpa only [q64Unit,← pow_mul,show 64*2=128 from rfl] using casted

private theorem radius_real (q denominator numerator : ℕ)
    (comparison : min numerator denominator * 2^128 ≤ q^2 * denominator) :
    min (numerator : ℝ) (denominator : ℝ) * q64Unit^2 ≤ (q : ℝ)^2 * (denominator : ℝ) := by
  have casted : min (numerator : ℝ) (denominator : ℝ) * (2 : ℝ)^128 ≤ (q : ℝ)^2 * (denominator : ℝ) := by
    exact_mod_cast comparison
  simpa only [q64Unit,← pow_mul,show 64*2=128 from rfl] using casted

/-- The actual Q64 outputs enclose the same full normalized-torus acquisition
of the original temporal height family; the mask retains both real phases. -/
theorem catalogue_bounds_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output)) :
    let words := CapturedWords.packet receipt time mask
    let k0 := Returned.fundamental words
    let a := Returned.coefficients words
    let selected := CapturedWords.selected mask
    (output.full_nz.lower_q64.val : ℝ)/q64Unit ≤ meanNz k0 a ∧ meanNz k0 a ≤ 1 ∧
      (output.retained_nz.lower_q64.val : ℝ)/q64Unit ≤ meanNz k0 (retain selected a) ∧
      meanNz k0 (retain selected a) ≤ 1 ∧
      |meanNz k0 a - meanNz k0 (retain selected a)| ≤ (output.difference_q64.val : ℝ)/q64Unit := by
  dsimp only
  have generated := (captured_words_successful receipt time mask output actual).1
  have positive : 0 < (natDenote output.energy_denominator : ℝ) := by exact_mod_cast generated.energies.positive
  exact outward_bounds _ _ _ (natDenote output.full) (natDenote output.retained)
    (natDenote output.omitted) (natDenote output.energy_denominator)
    output.full_nz.lower_q64.val output.retained_nz.lower_q64.val output.difference_q64.val
    positive (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    generated.energies.full generated.energies.retained generated.energies.omitted
    (lower_real _ _ _ generated.full_root.2) (lower_real _ _ _ generated.retained_root.2)
    (radius_real _ _ _ generated.difference_root.2)

/-- The named output family is the current physical readout in metre
coordinates. Original positive parameter admission remains an explicit physical
adapter premise; the finite producer supplies no continuum validity bridge. -/
theorem physical_catalogue_bounds_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix receipt.operator.«parameters».bits 6)
    (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output)) :
    let p := (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters
    let a := OriginalWords.receiptCoefficients receipt (wordValue time.bits.val)
    let physicalMean := normalizedMean p (fun x => normalZ (physicalSlope p (phases a) ![1,0] x)
      (physicalSlope p (phases a) ![0,1] x))
    (output.full_nz.lower_q64.val : ℝ)/q64Unit ≤ physicalMean ∧ physicalMean ≤ 1 := by
  have bounds := catalogue_bounds_successful receipt time mask output actual
  have contact := OriginalWords.physical_readout_contact receipt (wordValue time.bits.val) admitted
  have sameCoefficients : Returned.coefficients (CapturedWords.packet receipt time mask) =
      OriginalWords.receiptCoefficients receipt (wordValue time.bits.val) :=
    congrArg (fun rows => OriginalWords.coefficients rows (wordValue time.bits.val))
      (CapturedWords.rows_captured receipt time mask)
  have sameFundamental : Returned.fundamental (CapturedWords.packet receipt time mask) =
      OriginalWords.fundamental (OriginalWords.receiptRows receipt) :=
    congrArg OriginalWords.fundamental (CapturedWords.rows_captured receipt time mask)
  have sameMean := congrArg₂ meanNz sameFundamental sameCoefficients
  have physicalEqual := contact.trans sameMean.symm
  exact ⟨bounds.1.trans physicalEqual.ge,physicalEqual.le.trans bounds.2.1⟩

private theorem natural_quotient_zero (numerator denominator : ℕ) (positive : 0 < denominator)
    (zero : (numerator : ℝ)/(denominator : ℝ) = 0) : numerator = 0 := by
  have nonzero : (denominator : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  have realZero := (div_eq_zero_iff.mp zero).resolve_right nonzero
  exact_mod_cast realZero

private theorem zero_catalogue_energies (k0 : ℝ) (mask : Mask) (a : Coefficients)
    (flat : a = fun _ _ => 0) :
    energy k0 a = 0 ∧ energy k0 (retain mask a) = 0 ∧
      energy k0 (CatalogueObservation.omitted mask a) = 0 := by
  have retainedZero : retain mask (fun _ _ => 0) = fun _ _ => 0 := by
    funext mode phase
    simp only [retain,ite_self]
  have omittedZero : CatalogueObservation.omitted mask (fun _ _ => 0) = fun _ _ => 0 := by
    funext mode phase
    simp only [CatalogueObservation.omitted,ite_self]
  exact ⟨(congrArg (energy k0) flat).trans (zero_energy k0),
    (congrArg (fun values => energy k0 (retain mask values)) flat).trans
      ((congrArg (energy k0) retainedZero).trans (zero_energy k0)),
    (congrArg (fun values => energy k0 (CatalogueObservation.omitted mask values)) flat).trans
      ((congrArg (energy k0) omittedZero).trans (zero_energy k0))⟩

/-- A flat original temporal catalogue returns the exact Q64 endpoint one and
zero difference radius for every mask. The premise concerns the same six
original height polynomials, rather than a supplied runtime energy certificate. -/
theorem flat_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output))
    (flat : ∀ mode phase, heightValue (receiptPacket receipt mode phase) (wordValue time.bits.val) = 0) :
    output.full_nz.lower_q64 = RootArithmetic.unit ∧
      output.retained_nz.lower_q64 = RootArithmetic.unit ∧ output.difference_q64 = 0#u128 := by
  have generated := original_words_successful receipt time mask output actual
  have coefficientsZero : Returned.coefficients (CapturedWords.packet receipt time mask) = fun _ _ => 0 := by
    funext mode phase
    change heightValue (CapturedWords.rows (CapturedWords.packet receipt time mask) mode phase)
      (wordValue time.bits.val) = 0
    rw [CapturedWords.row_captured]
    exact flat mode phase
  have energyZero := zero_catalogue_energies
    (Returned.fundamental (CapturedWords.packet receipt time mask))
    (CapturedWords.selected mask) (Returned.coefficients (CapturedWords.packet receipt time mask)) coefficientsZero
  have fullZero : natDenote output.full = 0 := natural_quotient_zero _ _ generated.energies.positive
    (generated.energies.full.trans energyZero.1)
  have retainedZero : natDenote output.retained = 0 := natural_quotient_zero _ _ generated.energies.positive
    (generated.energies.retained.trans energyZero.2.1)
  have omittedZero : natDenote output.omitted = 0 := natural_quotient_zero _ _ generated.energies.positive
    (generated.energies.omitted.trans energyZero.2.2)
  obtain ⟨inputs,chart,weights,calls⟩ := Evaluation.successful _ output actual
  have fullCall := Roots.inverse_root_zero output.full output.energy_denominator fullZero
  have retainedCall := Roots.inverse_root_zero output.retained output.energy_denominator retainedZero
  have differenceCall := Roots.difference_root_zero output.omitted output.energy_denominator omittedZero
  rw [calls.full_root] at fullCall
  rw [calls.retained_root] at retainedCall
  rw [calls.difference_root] at differenceCall
  exact ⟨core.result.Result.Ok.inj (Result.ok.inj fullCall),
    core.result.Result.Ok.inj (Result.ok.inj retainedCall),core.result.Result.Ok.inj (Result.ok.inj differenceCall)⟩

/-- Retaining every mode gives the exact zero native radius for all admitted
coefficient families, with equality of the two acquisition means. -/
theorem all_retained_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (all : ∀ mode, CapturedWords.selected mask mode = true)
    (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output)) :
    output.difference_q64 = 0#u128 ∧ natDenote output.omitted = 0 ∧
      natDenote output.full = natDenote output.retained ∧
      |meanNz (Returned.fundamental (CapturedWords.packet receipt time mask))
          (Returned.coefficients (CapturedWords.packet receipt time mask)) -
        meanNz (Returned.fundamental (CapturedWords.packet receipt time mask))
          (retain (CapturedWords.selected mask) (Returned.coefficients (CapturedWords.packet receipt time mask)))| = 0 := by
  have generated := original_words_successful receipt time mask output actual
  have retained := all_retained (Returned.fundamental (CapturedWords.packet receipt time mask))
    (CapturedWords.selected mask) (Returned.coefficients (CapturedWords.packet receipt time mask)) all
  have empty : natDenote output.omitted = 0 := natural_quotient_zero _ _ generated.energies.positive
    (generated.energies.omitted.trans retained.2.1)
  obtain ⟨inputs,chart,weights,calls⟩ := Evaluation.successful _ output actual
  have zeroCall := Roots.difference_root_zero output.omitted output.energy_denominator empty
  have radiusZero : output.difference_q64 = 0#u128 := by
    rw [calls.difference_root] at zeroCall
    exact core.result.Result.Ok.inj (Result.ok.inj zeroCall)
  refine ⟨radiusZero,empty,?_,retained.2.2⟩
  exact generated.energies.partition.trans ((congrArg (fun value => natDenote output.retained+value) empty).trans (Nat.add_zero _))

private theorem scalar_magnitude_zero (integer : ℤ) (magnitude : ℕ)
    (meaning : |(integer : ℝ)| = (magnitude : ℝ)) (zero : (integer : ℝ) = 0) : magnitude = 0 := by
  have realZero := meaning.symm.trans ((congrArg abs zero).trans abs_zero)
  exact_mod_cast realZero

/-- Every exactly zero returned signed height is canonical, including
cancellation of original signed inputs and either stored sign of zero. -/
theorem canonical_zero_successful (receipt : Receipt) (time : CellLocalTime)
    (mask : HorizontalObservationMask) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt time mask) = ok (.Ok output))
    (mode : Fin 3) (phase : Fin 2)
    (zero : heightValue (receiptPacket receipt mode phase) (wordValue time.bits.val) = 0) :
    natDenote (entry output.heights (EnergyValues.slot mode phase)).magnitude = 0 ∧
      (entry output.heights (EnergyValues.slot mode phase)).negative = false := by
  have generated := original_words_successful receipt time mask output actual
  have capturedZero := (congrArg (fun row => heightValue row (wordValue time.bits.val))
    (CapturedWords.row_captured receipt time mask mode phase)).trans zero
  have height := (generated.reconstruction.heights mode phase).trans capturedZero
  have nonzero : (natDenote output.height_denominator : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr generated.reconstruction.positive).ne'
  have signedZero : (intDenote (entry output.heights (EnergyValues.slot mode phase)) : ℝ) = 0 :=
    (div_eq_zero_iff.mp height).resolve_right nonzero
  have magnitude := Navier.FreeSurfaceResponseSurfaceNormalSource.Quotients.magnitude
    (entry output.heights (EnergyValues.slot mode phase))
  have naturalZero : natDenote (entry output.heights (EnergyValues.slot mode phase)).magnitude = 0 := by
    exact scalar_magnitude_zero _ _ magnitude signedZero
  exact ⟨naturalZero,generated.reconstruction.normalized mode phase naturalZero⟩

/-- Exact elapsed time is the original duration times the exact admitted local
word. This contact performs no subtraction of rounded absolute clocks. -/
theorem original_elapsed_time (receipt : Receipt) (time : CellLocalTime)
    (mode : Fin 3) (phase : Fin 2) :
    CatalogueObservation.Temporal.elapsed (receiptPacket receipt mode phase) (wordValue time.bits.val) =
      wordValue (receiptPacket receipt mode phase).duration.val * wordValue time.bits.val :=
  CatalogueObservation.Temporal.elapsed_original _ _

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.Producer
