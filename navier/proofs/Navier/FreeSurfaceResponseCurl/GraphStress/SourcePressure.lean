import Navier.FreeSurfaceResponseCurl.GraphStress.Pressure
import Navier.FreeSurfaceResponseCurl.GraphFlux.Source
import Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation

/-! The pressure input is the left derivative of the receipt's stored BE or
Radau polynomial, in seconds measured from the start of that receipt. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseResidualSource.TraversalContext (SetupContext)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open StoredPressureObservation (count shapeIndex)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- Old, first and last in this formula are the original owner words.
Backward Euler uses the first candidate and ignores the unused second slot. -/
def endLeftAmplitude (receipt : Receipt) (m : Fin 3) (ph : Fin 2) (i : Fin 8) : ℚ :=
  let word := PhysicalCoefficients.wordQ receipt m ph 0 i
  Continuation.stageRateQ receipt.method (PhysicalInputs.durationQ receipt)
    (word 0) (word 1) (word 2) (Navier.FreeSurfaceResponseDetailSource.Commit.endpointIndex receipt.method)

def sourcePoloidalRate (receipt : Receipt) : Projection.RatModes :=
  Projection.activeProfile (Continuation.receiptOrder receipt) (fun _ => endLeftAmplitude receipt) .poloidal

private theorem sampleRate_at_end {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) (i : Fin (count receipt)) :
    StoredPressureObservation.sampleRate context m ph 1 (Sum.inl i) =
      (endLeftAmplitude receipt m ph (shapeIndex context i) : ℝ) := by
  change ResidualMoments.path (ResidualMoments.rateCoefficients
    (StoredPressureObservation.duration receipt)
    (fun j => StoredPressureObservation.coefficients context m ph j (.inl i))) 1 = _
  cases method : receipt.method with
  | BackwardEuler =>
    simp_rw [StoredPressureObservation.euler_coefficients context m ph method]
    simp [ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.eulerCoefficients,
      Fin.sum_univ_three, StoredPressureObservation.vertex, StoredPressureObservation.duration,
      endLeftAmplitude, Continuation.stageRateQ, method, div_eq_inv_mul]
  | RadauIIA =>
    simp_rw [StoredPressureObservation.radau_coefficients context m ph method]
    norm_num [ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.radauCoefficients,
      Fin.sum_univ_three, StoredPressureObservation.vertex, StoredPressureObservation.duration,
      endLeftAmplitude, Continuation.stageRateQ, Navier.FreeSurfaceResponseDetailSource.Commit.endpointIndex,
      method, div_eq_inv_mul, Matrix.cons_val_two]
    ring

private theorem vertex_at_end {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) (i : Fin (count receipt)) :
    StoredPressureObservation.sample context m ph 1 (Sum.inl i) =
      ((Continuation.sourceBase receipt).velocity .poloidal m ph (shapeIndex context i) : ℝ) := by
  cases method : receipt.method with
  | BackwardEuler =>
    rw [(StoredPressureObservation.euler_endpoints context m ph method).2]
    simp only [StoredPressureObservation.vertex, Sum.elim_inl, PhysicalCoefficients.wordQ,
      ReconstructionAssembly.originalWord, ReconstructionSelections.coefficientWord,
      ReconstructionSelections.candidate, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte,
      Continuation.sourceBase, Continuation.wordState, Navier.FreeSurfaceResponseDetailSource.Commit.endpoint,
      Navier.FreeSurfaceResponseDetailSource.Commit.endpointIndex, method]
    rfl
  | RadauIIA =>
    rw [(StoredPressureObservation.radau_nodes context m ph method).2.2]
    simp only [StoredPressureObservation.vertex, Sum.elim_inl, PhysicalCoefficients.wordQ,
      ReconstructionAssembly.originalWord, ReconstructionSelections.coefficientWord,
      ReconstructionSelections.candidate, Fin.isValue, Fin.val_two, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte,
      Continuation.sourceBase, Continuation.wordState, Navier.FreeSurfaceResponseDetailSource.Commit.endpoint,
      Navier.FreeSurfaceResponseDetailSource.Commit.endpointIndex, method]
    rfl

private theorem active_polynomial {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) (rate : Projection.Rate)
    (a : Fin (count receipt) → ℝ)
    (active : ∀ i, a i = (rate .poloidal m ph (shapeIndex context i) : ℝ)) :
    Projection.realProfiles (Projection.activeProfile (Continuation.receiptOrder receipt) rate .poloidal) m ph =
      FiniteObservation.polynomial a := by
  rw [Projection.realProfiles_activeProfile, Projection.realActiveProfile, FiniteObservation.polynomial]
  simp only [← smul_eq_C_mul]
  let term := fun i : Fin 8 => (rate .poloidal m ph i : ℝ) • FreeSurfaceResponseDetail.shape .poloidal i
  change (∑ i : Fin 8, (if i.val < count receipt then (rate .poloidal m ph i : ℝ) else 0) •
    FreeSurfaceResponseDetail.shape .poloidal i) = _
  have hx : (∑ i : Fin 8, (if i.val < count receipt then
      (rate .poloidal m ph i : ℝ) else 0) • FreeSurfaceResponseDetail.shape .poloidal i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < count receipt), term i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < count receipt <;> simp [hi, term]
  rw [hx]
  symm
  apply Finset.sum_bij (fun i _ => shapeIndex context i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i _ j _ same
    exact Fin.ext (congrArg (fun index : Fin 8 => index.val) same)
  · intro j hj
    refine ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro i _
    rw [StoredPressureObservation.basis_contact context, active]
    rfl

theorem end_left_poloidal_polynomial {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) :
    Projection.realProfiles (sourcePoloidalRate receipt) m ph =
      FiniteObservation.polynomial (StoredPressureObservation.sampleRate context m ph 1 ∘ Sum.inl) :=
  active_polynomial context m ph _ _ (sampleRate_at_end context m ph)

theorem endpoint_poloidal_polynomial {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) :
    Projection.realProfiles (GraphFlux.sourceOperands receipt).poloidal m ph =
      FiniteObservation.polynomial (StoredPressureObservation.sample context m ph 1 ∘ Sum.inl) :=
  active_polynomial context m ph _ _ (vertex_at_end context m ph)

private theorem phaseJet_eval {w : Projection.RatModes} (r : ℝ) (m : Fin 3) (ph : Fin 2)
    (n : ℕ) : phaseJet w r m n ph =
      (Polynomial.derivative^[n] (Projection.realProfiles w m ph)).eval r := by
  change Projection.evalQ r (Polynomial.derivative^[n] (w m ph)) = _
  rw [← Projection.evaluateDepth_realProfiles (fun m ph => Polynomial.derivative^[n] (w m ph)) r m ph]
  simp [evaluateDepth, Projection.realProfiles, Polynomial.iterate_derivative_map]

/-- At any fixed real chart depth, the slope rate uses the physical local time
derivative on the original interval ending at the receipt's duration. -/
theorem source_slope_end_left_derivative {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (m : Fin 3) (ph : Fin 2) (r : ℝ) :
    let dt := wordValue receipt.duration.bits.val
    HasDerivWithinAt
      (fun time => FiniteObservation.slopeRow (count receipt) r
        (StoredPressureObservation.physicalPath context m ph time))
      (Projection.evalQ r ((sourcePoloidalRate receipt) m ph).derivative)
      (Set.Icc 0 dt) dt := by
  dsimp only
  rw [← StoredPressureObservation.duration_original receipt]
  have hd := StoredPressureObservation.physical_derivative context m ph
    (StoredPressureObservation.duration receipt)
  rw [div_self (StoredPressureObservation.duration_positive context).ne'] at hd
  have coordinate := hasDerivAt_pi.mp hd
  refine HasDerivAt.hasDerivWithinAt ?_
  have rateEq : Projection.evalQ r ((sourcePoloidalRate receipt) m ph).derivative =
      FiniteObservation.slopeRow (count receipt) r (StoredPressureObservation.sampleRate context m ph 1) := by
    change phaseJet (sourcePoloidalRate receipt) r m 1 ph = _
    rw [phaseJet_eval, FiniteObservation.slopeRow_eq, end_left_poloidal_polynomial context]
    rfl
  rw [rateEq]
  change HasDerivAt (fun time => ∑ i, FiniteObservation.slopeCoefficients (count receipt) r i *
      StoredPressureObservation.physicalPath context m ph time i)
    (∑ i, FiniteObservation.slopeCoefficients (count receipt) r i *
      StoredPressureObservation.sampleRate context m ph 1 i) (StoredPressureObservation.duration receipt)
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (coordinate i).const_mul (FiniteObservation.slopeCoefficients (count receipt) r i))

/-- On the reference slab the continued polynomial agrees with the existing
stored-pressure observation, including the actual stored rate. -/
theorem source_phasePressure_eq_stored {receipt : Receipt} {inputs : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (admitted : AdmittedParameters receipt)
    (m : Fin 3) (r : ℝ) (inside : r ∈ Set.Icc (0 : ℝ) 1) :
    phasePressure (originalParameters receipt admitted) (GraphFlux.sourceOperands receipt).poloidal
      (sourcePoloidalRate receipt) r m =
      StoredPressureObservation.storedPressure context m ⟨1, r, ⟨zero_le_one, le_rfl⟩, inside⟩ := by
  let point : StoredPressureObservation.Point := ⟨1, r, ⟨zero_le_one, le_rfl⟩, inside⟩
  have stateJet (n : ℕ) : phaseJet (GraphFlux.sourceOperands receipt).poloidal r m n =
      WithLp.toLp 2 (fun ph => StoredPressureObservation.sourceJet receipt m ph point n) := by
    apply PiLp.ext
    intro ph
    rw [phaseJet_eval, endpoint_poloidal_polynomial context]
    exact (StoredPressureObservation.source_jet_contact context m ph point n).symm
  have rateJet : phaseJet (sourcePoloidalRate receipt) r m 1 =
      WithLp.toLp 2 (fun ph => StoredPressureObservation.sourceRateJet receipt m ph point 1) := by
    apply PiLp.ext
    intro ph
    rw [phaseJet_eval, end_left_poloidal_polynomial context]
    exact (StoredPressureObservation.source_rate_jet_contact context m ph point 1).symm
  rw [phasePressure, stateJet, stateJet, rateJet, StoredPressureObservation.storedPressure]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphStress
