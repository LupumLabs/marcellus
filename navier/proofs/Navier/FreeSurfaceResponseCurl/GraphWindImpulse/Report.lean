import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.ReportDynamics
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Enclosure

/-! Signed Q96 words for the wind work and the finite reference-slab step
computed from the original linear wind commit. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.FreeSurfaceResponse (PositiveWord)
open Projection
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (SignedWords)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def nativeLedger {c : Trajectory} (native : NativeSamples c) (a b : Rate) : WorkLedger Radical :=
  workCenters c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order
    c.powerCoefficient native.graphMoments native.lidMoments (sourceEndpointRate c) a b

def NativeSamples.words {c : Trajectory} (native : NativeSamples c) (a b : Rate) :
    WorkLedger SignedWords :=
  (nativeLedger native a b).words (windError c)

/-- Work on the original trajectory uses the true area. The finite velocity
step is the exact cubic-area impulse on the original reference slab. -/
def physicalLedger (c : Trajectory) (a b : Rate) : WorkLedger ℝ where
  graphWindWork := trueWindWork c
  lidWindWork := lidWindWork c
  geometryWork := trueWindWork c - lidWindWork c
  impulseEndpointWork := impulseAction c.order (sourceImpulse c)
    (realRate (rationalRate (sourceEndpointRate c)))
  impulseSelfEnergy := impulseAction c.order (sourceImpulse c) (realRate (toRadicalRate a b)) / 2
  kineticEnergyChange := slabKineticEnergy c.parameters (sourceSplitVelocity c a b) -
    slabKineticEnergy c.parameters (c.velocity 1)

theorem NativeSamples.action_denotes {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) (v : RadicalRate) :
    realRadical (radicalAction c.order (impulseDifference native.graphMoments native.lidMoments) v) =
      impulseAction c.order (sourceImpulse c) (realRate v) := by
  rw [realRadical_action]
  unfold impulseAction
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases active : c.active k
  · exact congrArg (basisWeight c.order (realRate v) k * ·) (native.impulse_denotes checked k active)
  · rcases k with ⟨s, m, ph, i⟩
    simp only [Trajectory.active] at active
    simp [basisWeight, active]

theorem NativeSamples.kineticEnergyChange_denotes {c : Trajectory} (native : NativeSamples c) (a b : Rate) :
    realRadical (nativeLedger native a b).kineticEnergyChange =
      (physicalLedger c a b).kineticEnergyChange := by
  simp only [nativeLedger, workCenters, map_sub, physicalLedger]
  rw [nativeReferenceKinetic_denotes c.parameters _ _ _ rfl rfl rfl,
    nativeReferenceKinetic_denotes c.parameters _ _ _ rfl rfl rfl,
    toRadicalRate_zero, realRate_rationalRate, c.velocity_endpoint,
    sourceSplitVelocity, sourceSplitEndpoint, activeVelocity_maskRate]
  rfl

theorem NativeSamples.selfEnergy_denotes {c : Trajectory} (native : NativeSamples c) (a b : Rate)
    (checked : native.Matches) :
    realRadical (nativeLedger native a b).impulseSelfEnergy =
      (physicalLedger c a b).impulseSelfEnergy := by
  have self := native.action_denotes checked (toRadicalRate a b)
  simp only [physicalLedger, nativeLedger, workCenters, map_mul, AlgHom.commutes, self]
  change ((1 / 2 : ℚ) : ℝ) * _ = _ / 2
  push_cast
  ring

/-- The six report intervals follow from coefficient matching at the input
rows and the Taylor bound on the original whole-cell power. -/
theorem successful_source_q96_enclosures {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) :
    (native.words a b).Encloses (physicalLedger c a b) := by
  have graph := native.graphWork_denotes checked
  have lid := native.lidWork_denotes checked
  have endpoint := native.action_denotes checked (rationalRate (sourceEndpointRate c))
  have error := windWork_error c
  apply WorkLedger.words_encloses
  · simpa only [physicalLedger, nativeLedger, workCenters, graph] using error
  · exact lid
  · simp only [physicalLedger, nativeLedger, workCenters, map_sub, graph, lid]
    rw [show trueWindWork c - lidWindWork c - (proxyWindWork c - lidWindWork c) =
      trueWindWork c - proxyWindWork c by ring]
    exact error
  · exact endpoint
  · exact native.selfEnergy_denotes a b checked
  · exact native.kineticEnergyChange_denotes a b

theorem successful_source_self_energy_nonneg {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b) :
    0 ≤ (physicalLedger c a b).impulseSelfEnergy :=
  impulse_self_energy_nonneg c.parameters _ _ _ rfl rfl rfl c.order _ _ (solved.fitsImpulse checked)

theorem successful_source_self_energy_pos {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (nonzero : ∃ k, c.active k ∧ sourceImpulse c k ≠ 0) :
    0 < (physicalLedger c a b).impulseSelfEnergy :=
  impulse_self_energy_pos c.parameters _ _ _ rfl rfl rfl c.order _ _ (solved.fitsImpulse checked) nonzero

/-- The two exact equalities checked by the executable follow from the
matched impulse and the two mass residuals. -/
theorem successful_source_native_kinetic_checks {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b) :
    let values := nativeLedger native a b
    values.impulseSelfEnergy =
        nativeReferenceKinetic c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order a b ∧
      values.kineticEnergyChange = values.impulseEndpointWork + values.impulseSelfEnergy := by
  constructor
  · apply GraphFlux.ExactSpectrum.realRadical_injective
    rw [native.selfEnergy_denotes a b checked, nativeReferenceKinetic_denotes c.parameters _ _ _ rfl rfl rfl]
    symm
    exact congrArg (· / 2) (weak_impulse c.parameters _ _ _ rfl rfl rfl c.order _ _
      (solved.fitsImpulse checked) (realRate (toRadicalRate a b)))
  · apply GraphFlux.ExactSpectrum.realRadical_injective
    rw [native.kineticEnergyChange_denotes a b, map_add, native.selfEnergy_denotes a b checked]
    have endpoint := native.action_denotes checked (rationalRate (sourceEndpointRate c))
    change (physicalLedger c a b).kineticEnergyChange =
      (realRadical (radicalAction c.order (impulseDifference native.graphMoments native.lidMoments)
        (rationalRate (sourceEndpointRate c)))) + (physicalLedger c a b).impulseSelfEnergy
    rw [endpoint]
    exact successful_source_finite_kinetic_change native a b checked solved

/-- The report uses the velocity, height words and clock of the committed
linear endpoint. Both rational mass residuals certify the continuation
velocity and the kinetic identity. No report words are supplied as premises. -/
theorem successful_commit_q96_enclosures (prepared : Prepared)
    (below : prepared.state.steps.val < U64.max) (admitted : AdmittedParameters prepared.receipt)
    (durationPositive : PositiveWord prepared.receipt.duration.bits.val)
    (native : NativeSamples ⟨prepared.receipt, admitted, durationPositive⟩)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b) :
    let c : Trajectory := ⟨prepared.receipt, admitted, durationPositive⟩
    let committed := Commit.committed prepared below
    let endpoint := sourceSplitEndpoint c a b
    let ledger := physicalLedger c a b
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
      Continuation.sourceBase c.receipt = Continuation.wordState committed.state.values ∧
      (∀ m ph, endpoint.heightWords m ph = (entry (entry committed.state.values m).height ph).bits) ∧
      endpoint.timeWord = committed.state.time.bits ∧
      sourceSplitHeight c a b = c.graph 1 ∧
      sourceSplitVelocity c a b =
        c.velocity 1 + activeVelocity c.parameters c.order (realRate (toRadicalRate a b)) ∧
      (∀ s m ph i, c.order s ≤ i.val → endpoint.velocity s m ph i = 0) ∧
      (∀ k, c.active k →
        massPair c.parameters (indexedBasis c.parameters k) (sourceSplitVelocity c a b) -
          massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) = sourceImpulse c k) ∧
      0 ≤ ledger.impulseSelfEnergy ∧
      ledger.kineticEnergyChange = ledger.impulseEndpointWork + ledger.impulseSelfEnergy ∧
      (native.words a b).Encloses ledger := by
  let c : Trajectory := ⟨prepared.receipt, admitted, durationPositive⟩
  obtain ⟨call, original, time⟩ := Continuation.sourceBase_of_commit prepared below
  have installed := Commit.installed_endpoint_history prepared below
  have height (m : Fin 3) (ph : Fin 2) :
      (sourceSplitEndpoint c a b).heightWords m ph =
        (entry (entry (Commit.committed prepared below).state.values m).height ph).bits := by
    rw [installed.1]
    rfl
  exact ⟨call, original, height, time, sourceSplitHeight_eq c a b, sourceSplitVelocity_eq c a b,
    sourceSplitEndpoint_inactive c a b, successful_source_weak_endpoint_jump native a b checked solved,
    successful_source_self_energy_nonneg native a b checked solved,
    successful_source_finite_kinetic_change native a b checked solved,
    successful_source_q96_enclosures native a b checked⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
