import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeKinetic
import Navier.FreeSurfaceResponseCurl.GraphMechanical.NativeWords

/-! Exact ledger contractions and directed signed words. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Projection
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure WorkLedger (α : Type) where
  graphWindWork : α
  lidWindWork : α
  geometryWork : α
  impulseEndpointWork : α
  impulseSelfEnergy : α
  kineticEnergyChange : α

structure WorkLedger.Encloses (words : WorkLedger SignedWords) (field : WorkLedger ℝ) : Prop where
  graphWindWork : words.graphWindWork.Encloses field.graphWindWork
  lidWindWork : words.lidWindWork.Encloses field.lidWindWork
  geometryWork : words.geometryWork.Encloses field.geometryWork
  impulseEndpointWork : words.impulseEndpointWork.Encloses field.impulseEndpointWork
  impulseSelfEnergy : words.impulseSelfEnergy.Encloses field.impulseSelfEnergy
  kineticEnergyChange : words.kineticEnergyChange.Encloses field.kineticEnergyChange

/-- These are moments computed from the trace products before the work
contractions. Index zero is the impulse and higher moments weight the stored
trajectory powers. -/
abbrev MomentBank := BasisIndex → Fin 3 → Radical

def impulseDifference (graph lid : MomentBank) (k : BasisIndex) : Radical :=
  graph k 0 - lid k 0

def workContraction (power : BasisIndex → Fin 3 → ℚ) (moments : MomentBank) : Radical :=
  ∑ k, ∑ j, algebraMap ℚ Radical (power k j) * moments k j

theorem realRadical_workContraction (power : BasisIndex → Fin 3 → ℚ) (moments : MomentBank) :
    realRadical (workContraction power moments) =
      ∑ k, ∑ j, (power k j : ℝ) * realRadical (moments k j) := by
  simp only [workContraction, map_sum, map_mul, AlgHom.commutes]
  rfl

def workCenters (ρ h k₀ : ℚ) (order : Order) (power : BasisIndex → Fin 3 → ℚ)
    (graph lid : MomentBank) (endpoint a b : Rate) : WorkLedger Radical :=
  let graphWork := workContraction power graph
  let lidWork := workContraction power lid
  let J := impulseDifference graph lid
  { graphWindWork := graphWork
    lidWindWork := lidWork
    geometryWork := graphWork - lidWork
    impulseEndpointWork := radicalAction order J (rationalRate endpoint)
    impulseSelfEnergy := algebraMap ℚ Radical (1 / 2) * radicalAction order J (toRadicalRate a b)
    kineticEnergyChange := nativeReferenceKinetic ρ h k₀ order (endpoint + a) b -
      nativeReferenceKinetic ρ h k₀ order endpoint 0 }

/-- The true graph area changes the graph and graph-minus-lid work intervals.
The velocity correction and its finite change refer to the polynomial load. -/
def WorkLedger.words (centers : WorkLedger Radical) (radius : ℚ) : WorkLedger SignedWords :=
  { graphWindWork := GraphMechanical.shiftedWords centers.graphWindWork (-radius, radius)
    lidWindWork := signedWords centers.lidWindWork
    geometryWork := GraphMechanical.shiftedWords centers.geometryWork (-radius, radius)
    impulseEndpointWork := signedWords centers.impulseEndpointWork
    impulseSelfEnergy := signedWords centers.impulseSelfEnergy
    kineticEnergyChange := signedWords centers.kineticEnergyChange }

theorem shiftedWords_symmetric_encloses (center : Radical) (radius : ℚ) (truth : ℝ)
    (error : |truth - realRadical center| ≤ (radius : ℝ)) :
    (GraphMechanical.shiftedWords center (-radius, radius)).Encloses truth := by
  apply GraphMechanical.shiftedWords_encloses
  rw [abs_le] at error
  change realRadical center + ((-radius : ℚ) : ℝ) ≤ truth ∧
    truth ≤ realRadical center + (radius : ℝ)
  rw [Rat.cast_neg]
  exact ⟨by linarith [error.1], by linarith [error.2]⟩

theorem WorkLedger.words_encloses (centers : WorkLedger Radical) (radius : ℚ) (field : WorkLedger ℝ)
    (graph : |field.graphWindWork - realRadical centers.graphWindWork| ≤ (radius : ℝ))
    (lid : realRadical centers.lidWindWork = field.lidWindWork)
    (geometry : |field.geometryWork - realRadical centers.geometryWork| ≤ (radius : ℝ))
    (endpoint : realRadical centers.impulseEndpointWork = field.impulseEndpointWork)
    (self : realRadical centers.impulseSelfEnergy = field.impulseSelfEnergy)
    (change : realRadical centers.kineticEnergyChange = field.kineticEnergyChange) :
    (centers.words radius).Encloses field where
  graphWindWork := shiftedWords_symmetric_encloses _ _ _ graph
  lidWindWork := lid ▸ signedWords_encloses _
  geometryWork := shiftedWords_symmetric_encloses _ _ _ geometry
  impulseEndpointWork := endpoint ▸ signedWords_encloses _
  impulseSelfEnergy := self ▸ signedWords_encloses _
  kineticEnergyChange := change ▸ signedWords_encloses _

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
