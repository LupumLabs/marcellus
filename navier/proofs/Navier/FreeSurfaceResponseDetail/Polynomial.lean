import Navier.FreeSurfaceResponseDetailSource.Capture
import Navier.FreeSurfaceResponseDetailSource.MaskComposition
import Navier.FreeSurfaceResponseSource.Data
import Navier.FreeSurfaceResponse.ResidualMoments
import Navier.FreeSurfaceResponse.IntegratedLegendre

/-! Physical polynomials selected by the actual detail capture.

The original cell supplies every vertex and its original duration. Masks change
its representation, not its method, clock or historical equation. No rounded
native rate array is interpreted here.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetail

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource
open ArrayFacts
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

abbrev Transfer := free_surface.response.detail.DetailTransfer
abbrev TransferWords := free_surface.response.detail.DetailTransferWords
abbrev RowWords := free_surface.response.words.RowWords
abbrev Receipt := free_surface.response.Receipt

inductive Sector where
  | poloidal
  | transverse
  deriving DecidableEq

def Sector.index : Sector → Fin 2 | .poloidal => 0 | .transverse => 1

def sectorSource (row : RowWords) : Sector → WordPartition.Words
  | .poloidal => row.source_poloidal
  | .transverse => row.source_transverse

def sectorStage (row : RowWords) (stage : Fin 2) : Sector → WordPartition.Words
  | .poloidal => entry row.stage_poloidal stage
  | .transverse => entry row.stage_transverse stage

def sectorRetained (packet : TransferWords) : Sector → WordPartition.Words
  | .poloidal => packet.retained_poloidal
  | .transverse => packet.retained_transverse

def sectorDiscarded (packet : TransferWords) : Sector → WordPartition.Words
  | .poloidal => packet.discarded_poloidal
  | .transverse => packet.discarded_transverse

def decoded (words : WordPartition.Words) (i : Fin 8) : ℝ :=
  wordValue (entry words i).val

@[simp] theorem wordValue_zero : wordValue 0 = 0 := by
  have decoded_zero : Navier.Semantics.BinaryEncoding.decode .binary64 0 = some 0 := rfl
  simp [wordValue, decoded_zero]

theorem decoded_retained (source : WordPartition.Words) (old target : Usize) (i : Fin 8) :
    decoded (WordPartition.retained source old target) i =
      if i.val < old.val ∧ i.val < target.val then decoded source i else 0 := by
  simp only [decoded, WordPartition.retained_entry]
  split_ifs <;> simp [wordValue_zero]

theorem decoded_discarded (source : WordPartition.Words) (old target : Usize) (i : Fin 8) :
    decoded (WordPartition.discarded source old target) i =
      if target.val ≤ i.val ∧ i.val < old.val then decoded source i else 0 := by
  simp only [decoded, WordPartition.discarded_entry]
  split_ifs <;> simp [wordValue_zero]

theorem decoded_retained_chain (source : WordPartition.Words) (old surviving sourceCount target : Usize)
    (i : Fin 8) :
    decoded (WordPartition.retained (WordPartition.retained source old surviving) sourceCount target) i =
      if (i.val < old.val ∧ i.val < surviving.val ∧ i.val < sourceCount.val) ∧ i.val < target.val
      then decoded source i else 0 := by
  simp only [decoded_retained, ← ite_and, and_assoc, and_comm]

theorem decoded_discarded_chain (source : WordPartition.Words) (old surviving sourceCount target : Usize)
    (i : Fin 8) :
    decoded (WordPartition.discarded (WordPartition.retained source old surviving) sourceCount target) i =
      if (i.val < old.val ∧ i.val < surviving.val ∧ i.val < sourceCount.val) ∧ target.val ≤ i.val
      then decoded source i else 0 := by
  simp only [decoded_discarded, decoded_retained, ← ite_and, and_assoc, and_comm]

def temporalCoefficients (row : RowWords) (old first last : ℝ) : Fin 3 → ℝ :=
  if row.temporal.stages.val = 1 then ResidualMoments.eulerCoefficients old first
  else ResidualMoments.radauCoefficients old first last

def sectorCoefficients (row : RowWords) (sector : Sector) (i : Fin 8) : Fin 3 → ℝ :=
  temporalCoefficients row (decoded (sectorSource row sector) i)
    (decoded (sectorStage row 0 sector) i) (decoded (sectorStage row 1 sector) i)

def heightCoefficients (row : RowWords) : Fin 3 → ℝ :=
  temporalCoefficients row (wordValue row.source_height.val)
    (wordValue (entry row.stage_height 0).val) (wordValue (entry row.stage_height 1).val)

def duration (row : RowWords) : ℝ := wordValue row.duration.val

def cellValue (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℝ) : ℝ :=
  ResidualMoments.path (sectorCoefficients row sector i) theta

def cellRate (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℝ) : ℝ :=
  ResidualMoments.path (ResidualMoments.rateCoefficients (duration row)
    (sectorCoefficients row sector i)) theta

def heightValue (row : RowWords) (theta : ℝ) : ℝ :=
  ResidualMoments.path (heightCoefficients row) theta

def heightRate (row : RowWords) (theta : ℝ) : ℝ :=
  ResidualMoments.path (ResidualMoments.rateCoefficients (duration row)
    (heightCoefficients row)) theta

def current (packet : TransferWords) (sector : Sector) (i : Fin 8) : Prop :=
  i.val < (entry packet.previous.order sector.index).val ∧
    i.val < (entry packet.source_surviving sector.index).val ∧
    i.val < (entry packet.source_order sector.index).val

def kept (packet : TransferWords) (sector : Sector) (i : Fin 8) : Prop :=
  current packet sector i ∧ i.val < (entry packet.target_order sector.index).val

def lost (packet : TransferWords) (sector : Sector) (i : Fin 8) : Prop :=
  current packet sector i ∧ (entry packet.target_order sector.index).val ≤ i.val

instance (packet : TransferWords) (sector : Sector) (i : Fin 8) : Decidable (current packet sector i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (packet : TransferWords) (sector : Sector) (i : Fin 8) : Decidable (kept packet sector i) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (packet : TransferWords) (sector : Sector) (i : Fin 8) : Decidable (lost packet sector i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def mask (selected : Fin 8 → Prop) [DecidablePred selected] (values : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => if selected i then values i else 0

theorem mask_partition (packet : TransferWords) (sector : Sector) (values : Fin 8 → ℝ) :
    mask (current packet sector) values =
      mask (kept packet sector) values + mask (lost packet sector) values := by
  funext i
  simp only [mask, Pi.add_apply, kept, lost]
  by_cases source : current packet sector i
  · by_cases target : i.val < (entry packet.target_order sector.index).val
    · simp [source, target, Nat.not_le_of_gt target]
    · simp [source, target, Nat.le_of_not_gt target]
  · simp [source]

def endpointWords (row : RowWords) (sector : Sector) : WordPartition.Words :=
  sectorStage row (if row.temporal.stages.val = 1 then 0 else 1) sector

theorem cell_endpoint (row : RowWords) (sector : Sector) (i : Fin 8) :
    cellValue row sector i 1 = decoded (endpointWords row sector) i := by
  by_cases method : row.temporal.stages.val = 1
  all_goals simp [cellValue, sectorCoefficients, temporalCoefficients, endpointWords, method,
    ResidualMoments.path, ResidualMoments.eulerCoefficients, ResidualMoments.radauCoefficients,
    Fin.sum_univ_three]
  all_goals ring

theorem height_endpoint (row : RowWords) :
    heightValue row 1 = wordValue
      (entry row.stage_height (if row.temporal.stages.val = 1 then 0 else 1)).val := by
  by_cases method : row.temporal.stages.val = 1
  all_goals simp [heightValue, heightCoefficients, temporalCoefficients, method,
    ResidualMoments.path, ResidualMoments.eulerCoefficients, ResidualMoments.radauCoefficients,
    Fin.sum_univ_three]
  all_goals ring

theorem captured_endpoint_words (transfer : Transfer) (mode : Fin 3) (phase : Fin 2)
    (sector : Sector) :
    endpointWords (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase).previous sector =
      FreeSurfaceResponseSource.Capture.phaseBits
        (match sector with
        | .poloidal => (FreeSurfaceResponseDetailSource.Capture.endpointMode transfer mode).poloidal
        | .transverse => (FreeSurfaceResponseDetailSource.Capture.endpointMode transfer mode).transverse) phase := by
  cases method : transfer.previous.method <;> cases sector
  all_goals simp only [endpointWords, sectorStage, Capture.packet, Capture.endpointMode,
    Capture.Original.captured, Capture.Original.descriptor, method,
    FreeSurfaceResponseDetailSource.Commit.endpoint, FreeSurfaceResponseDetailSource.Commit.endpointIndex]
  all_goals rfl

theorem captured_retained (transfer : Transfer) (mode : Fin 3) (phase : Fin 2)
    (sector : Sector) (i : Fin 8) :
    decoded (sectorRetained (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector) i =
      mask (kept (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector)
        (fun j => cellValue (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase).previous sector j 1) i := by
  simp_rw [cell_endpoint]
  unfold mask
  rw [captured_endpoint_words]
  cases sector <;> exact decoded_retained_chain _ _ _ _ _ i

theorem captured_discarded (transfer : Transfer) (mode : Fin 3) (phase : Fin 2)
    (sector : Sector) (i : Fin 8) :
    decoded (sectorDiscarded (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector) i =
      mask (lost (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector)
        (fun j => cellValue (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase).previous sector j 1) i := by
  simp_rw [cell_endpoint]
  unfold mask
  rw [captured_endpoint_words]
  cases sector <;> exact decoded_discarded_chain _ _ _ _ _ i

def shape (sector : Sector) (i : Fin 8) : _root_.Polynomial ℝ :=
  match sector with
  | .poloidal => realPolynomial (poloidal i).polynomial
  | .transverse =>
      (realPolynomial (transversePotential i).polynomial).derivative

def spatial (sector : Sector) (values : Fin 8 → ℝ) : _root_.Polynomial ℝ :=
  ∑ i, values i • shape sector i

theorem spatial_add (sector : Sector) (a b : Fin 8 → ℝ) :
    spatial sector (a + b) = spatial sector a + spatial sector b := by
  simp [spatial, add_smul, Finset.sum_add_distrib]

theorem spatial_partition (packet : TransferWords) (sector : Sector) (values : Fin 8 → ℝ) :
    spatial sector (mask (current packet sector) values) =
      spatial sector (mask (kept packet sector) values) + spatial sector (mask (lost packet sector) values) := by
  rw [mask_partition, spatial_add]

theorem spatial_derivative_partition (packet : TransferWords) (sector : Sector) (values : Fin 8 → ℝ) :
    (spatial sector (mask (current packet sector) values)).derivative =
      (spatial sector (mask (kept packet sector) values)).derivative +
        (spatial sector (mask (lost packet sector) values)).derivative := by
  rw [spatial_partition, _root_.Polynomial.derivative_add]

def polynomialRate (dt : ℝ) (c : Fin 3 → _root_.Polynomial ℝ) : Fin 3 → _root_.Polynomial ℝ :=
  ![dt⁻¹ • c 1, (2 / dt) • c 2, 0]

theorem spatial_rate_commutes (sector : Sector) (dt : ℝ) (c : Fin 3 → Fin 8 → ℝ) (power : Fin 3) :
    spatial sector (fun i => ResidualMoments.rateCoefficients dt (fun j => c j i) power) =
      polynomialRate dt (fun j => spatial sector (c j)) power := by
  fin_cases power <;>
    simp [spatial, ResidualMoments.rateCoefficients, polynomialRate, Finset.smul_sum, smul_smul]

theorem derivative_rate_commutes (dt : ℝ) (c : Fin 3 → _root_.Polynomial ℝ) (power : Fin 3) :
    (polynomialRate dt c power).derivative = polynomialRate dt (fun j => (c j).derivative) power := by
  fin_cases power <;> simp [polynomialRate]

theorem mask_rate_commutes (selected : Fin 8 → Prop) [DecidablePred selected]
    (dt : ℝ) (c : Fin 3 → Fin 8 → ℝ) (power : Fin 3) :
    mask selected (fun i => ResidualMoments.rateCoefficients dt (fun j => c j i) power) =
      fun i => ResidualMoments.rateCoefficients dt (fun j => mask selected (c j) i) power := by
  funext i
  by_cases chosen : selected i <;> fin_cases power <;>
    simp [mask, chosen, ResidualMoments.rateCoefficients]

theorem cell_physical_derivative (row : RowWords) (sector : Sector) (i : Fin 8)
    (nonzero : duration row ≠ 0) (time : ℝ) :
    HasDerivAt (fun t => cellValue row sector i (t / duration row))
      (cellRate row sector i (time / duration row)) time := by
  have derivative := ResidualMoments.path_derivative (duration row) nonzero
    (sectorCoefficients row sector i) (time / duration row)
  have chart := (hasDerivAt_id time).div_const (duration row)
  simpa only [cellValue, cellRate, Function.comp_def, id_eq, one_div,
    smul_smul, inv_mul_cancel₀ nonzero, one_smul] using derivative.scomp time chart

theorem masked_physical_derivative (packet : TransferWords) (sector : Sector)
    (selected : Fin 8 → Prop) [DecidablePred selected] (i : Fin 8)
    (nonzero : duration packet.previous ≠ 0) (time : ℝ) :
    HasDerivAt (fun t => mask selected (fun j => cellValue packet.previous sector j
        (t / duration packet.previous)) i)
      (mask selected (fun j => cellRate packet.previous sector j
        (time / duration packet.previous)) i) time := by
  by_cases chosen : selected i
  · simpa only [mask, if_pos chosen] using
      cell_physical_derivative packet.previous sector i nonzero time
  · simpa only [mask, if_neg chosen] using hasDerivAt_const time (0 : ℝ)

theorem original_duration (transfer : Transfer) (mode : Fin 3) (phase : Fin 2) :
    duration (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase).previous =
      wordValue transfer.previous.duration.bits.val := rfl

theorem actual_capture_endpoint (transfer : Transfer) (mode : Fin 3) (phase : Fin 2)
    (counts : FreeSurfaceResponseDetailSource.Capture.admitted transfer) :
    free_surface.response.detail.DetailTransfer.capture transfer
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) =
      ok (some (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase)) ∧
    ∀ sector i, decoded
      (sectorRetained (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector) i =
      mask (kept (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase) sector)
        (fun j => cellValue (FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase).previous sector j 1) i :=
  ⟨FreeSurfaceResponseDetailSource.Capture.capture_call transfer mode phase counts,
    captured_retained transfer mode phase⟩

end
end Navier.FreeSurfaceResponseDetail
