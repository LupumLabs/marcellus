import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Joined
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Report
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Impulse

/-! A cubic kick alters the velocity at a single instant. The second kick
retains both exact height limbs of the carried endpoint and the receipt time. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation Projection Wake
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open Navier.FreeSurfaceResponseDetailSource
open Navier.Semantics FreeSurfaceHorizontalRealization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure Kick where
  rational : Rate
  inverseRootTwo : Rate

def Kick.state (kick : Kick) : SplitState := seed kick.rational kick.inverseRootTwo

def Kick.rate (kick : Kick) : RealRate := physicalRate kick.state

def Kick.sub (a b : Kick) : Kick :=
  ⟨a.rational - b.rational, a.inverseRootTwo - b.inverseRootTwo⟩

@[simp] theorem Kick.state_sub (a b : Kick) : (a.sub b).state = a.state.sub b.state := by
  simp only [Kick.state, Kick.sub, seed, SplitState.sub, subState, sub_self]

theorem physicalRate_add (a b : SplitState) :
    physicalRate (a.add b) = physicalRate a + physicalRate b := by
  have add : (a.add b).coefficients = a.coefficients + b.coefficients :=
    funext (SplitState.coefficients_add a b)
  rw [← coefficientRate_split, add, TrueArea.coefficientRate_add,
    coefficientRate_split, coefficientRate_split]

@[simp] theorem Kick.rate_sub (a b : Kick) : (a.sub b).rate = a.rate - b.rate := by
  have sub : (a.state.sub b.state).coefficients = a.state.coefficients - b.state.coefficients :=
    funext (SplitState.coefficients_sub a.state b.state)
  rw [Kick.rate, Kick.state_sub, ← coefficientRate_split, sub,
    TrueArea.coefficientRate_sub, coefficientRate_split, coefficientRate_split]
  rfl

theorem Kick.zero_elevation (a : Kick) (m : Fin 3) (ph : Fin 2) :
    a.state.coefficients m heightRow ph = 0 :=
  seed_elevation_zero a.rational a.inverseRootTwo m ph

theorem Kick.zero_surface (a : Kick) (p : Parameters) (x : Horizontal) : surface p a.state x = 0 := by
  simp [surface, physicalHeight, bandHeight, height_apply, a.zero_elevation]

/-- These exact coefficients represent the endpoint of the comparison
experiment. Its clock is the original committed endpoint time word. -/
structure ImpulseEndpoint where
  state : SplitState
  timeWord : U64

def ImpulseEndpoint.install (endPoint : ImpulseEndpoint) (kick : Kick) : ImpulseEndpoint :=
  ⟨endPoint.state.add kick.state, endPoint.timeWord⟩

def ImpulseEndpoint.velocity (endPoint : ImpulseEndpoint) (p : Parameters) (order : Order) :
    Transport.SlabVelocity :=
  activeVelocity p order (physicalRate endPoint.state)

def JoinedCell.beforeSecond {first : Receipt} {next : Trajectory} {a b : Rate}
    (joined : JoinedCell first next a b) : ImpulseEndpoint :=
  ⟨joined.carried.endpoint, (Commit.endpointTime next.receipt).bits⟩

@[simp] theorem ImpulseEndpoint.install_time (endPoint : ImpulseEndpoint) (kick : Kick) :
    (endPoint.install kick).timeWord = endPoint.timeWord := rfl

@[simp] theorem ImpulseEndpoint.install_height (endPoint : ImpulseEndpoint) (kick : Kick) :
    (endPoint.install kick).state.rational.height = endPoint.state.rational.height ∧
      (endPoint.install kick).state.inverseRootTwo.height = endPoint.state.inverseRootTwo.height := by
  simp [ImpulseEndpoint.install, SplitState.add, addState, Kick.state, seed]

theorem ImpulseEndpoint.install_surface (endPoint : ImpulseEndpoint) (kick : Kick)
    (p : Parameters) (x : Horizontal) :
    surface p (endPoint.install kick).state x = surface p endPoint.state x := by
  rw [ImpulseEndpoint.install, surface_add, kick.zero_surface, add_zero]

theorem ImpulseEndpoint.install_difference (endPoint : ImpulseEndpoint) (feedback reference : Kick) :
    (endPoint.install feedback).state.coefficients - (endPoint.install reference).state.coefficients =
      (feedback.sub reference).state.coefficients := by
  rw [Kick.state_sub]
  funext m r ph
  simp only [ImpulseEndpoint.install, SplitState.coefficients_add, SplitState.coefficients_sub,
    Pi.add_apply, Pi.sub_apply]
  ring

theorem ImpulseEndpoint.install_rate_difference (endPoint : ImpulseEndpoint) (feedback reference : Kick) :
    physicalRate (endPoint.install feedback).state - physicalRate (endPoint.install reference).state =
      (feedback.sub reference).rate := by
  rw [← coefficientRate_split (endPoint.install feedback).state,
    ← coefficientRate_split (endPoint.install reference).state, ← TrueArea.coefficientRate_sub,
    endPoint.install_difference, coefficientRate_split]
  rfl

def Kick.velocityReport (kick : Kick) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    SignedWords × Ordering :=
  let value := toRadicalRate kick.rational kick.inverseRootTwo s m ph i
  ⟨signedWords value, radicalSign value⟩

theorem ImpulseEndpoint.velocityReport_correct (endPoint : ImpulseEndpoint) (feedback reference : Kick)
    (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    let report := (feedback.sub reference).velocityReport s m ph i
    let difference := physicalRate (endPoint.install feedback).state s m ph i -
      physicalRate (endPoint.install reference).state s m ph i
    report.1.Encloses difference ∧ report.2 = compare difference 0 := by
  have same := congrArg (fun (rate : RealRate) => rate s m ph i)
    (endPoint.install_rate_difference feedback reference)
  change physicalRate (endPoint.install feedback).state s m ph i -
    physicalRate (endPoint.install reference).state s m ph i =
    realRadical (toRadicalRate (feedback.sub reference).rational
      (feedback.sub reference).inverseRootTwo s m ph i) at same
  dsimp only [Kick.velocityReport]
  rw [same]
  exact ⟨signedWords_encloses _, radicalSign_denotes _⟩

theorem ImpulseEndpoint.install_weak_jump (endPoint : ImpulseEndpoint) (kick : Kick)
    (p : RationalParameters) (order : Order) (load : BasisIndex → ℝ)
    (fits : FitsImpulse p.density p.depth p.fundamental order load kick.rate)
    (k : BasisIndex) (active : activeIndex order k) :
    massPair p.parameters (indexedBasis p.parameters k) ((endPoint.install kick).velocity p.parameters order) -
      massPair p.parameters (indexedBasis p.parameters k) (endPoint.velocity p.parameters order) = load k := by
  unfold ImpulseEndpoint.velocity ImpulseEndpoint.install
  dsimp only
  rw [physicalRate_add]
  exact weak_basis_endpoint_jump p.parameters _ _ _ rfl rfl rfl order load _ _ fits k active

theorem Kick.energy_eq (kick : Kick) (p : RationalParameters) (order : Order) (load : BasisIndex → ℝ)
    (fits : FitsImpulse p.density p.depth p.fundamental order load kick.rate) :
    (responseSlab p order).energy kick.state = impulseAction order load kick.rate / 2 := by
  have potential : Wake.surfaceEnergy p.parameters kick.state = 0 := by
    simp [Wake.surfaceEnergy, kick.zero_elevation]
  rw [energy_physical, potential, add_zero, slabKineticEnergy]
  exact congrArg (· / 2) (weak_impulse p.parameters _ _ _ rfl rfl rfl order load kick.rate fits kick.rate)

theorem Kick.source_report (kick : Kick) (p : RationalParameters) (order : Order) :
    (Wake.endpointReport p order kick.state).originWords = ⟨0, 0⟩ ∧
      (Wake.endpointReport p order kick.state).originSign = .eq := by
  have zero : nativeOrigin kick.state = 0 := by
    simp [nativeOrigin, Kick.state, seed]
    rfl
  rw [Wake.endpointReport, zero]
  exact ⟨rfl, by simp [radicalSign_denotes]⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
