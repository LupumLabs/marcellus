import Navier.FreeSurfaceResponseCurl.GraphKinetic.SourceRates
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Geometry

/-! A committed cell's stored polynomial, indexed by its original duration. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Projection (BasisIndex)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure Trajectory where
  receipt : Receipt
  admitted : AdmittedParameters receipt
  durationPositive : PositiveWord receipt.duration.bits.val

namespace Trajectory

def duration (c : Trajectory) : ℚ := PhysicalInputs.durationQ c.receipt

theorem duration_word (c : Trajectory) :
    (c.duration : ℝ) = wordValue c.receipt.duration.bits.val :=
  PhysicalInputs.duration_cast c.receipt

theorem duration_pos (c : Trajectory) : 0 < (c.duration : ℝ) := by
  rw [c.duration_word]
  exact wordValue_positive _ c.durationPositive

def parametersQ (c : Trajectory) : ResidualPolynomial.RationalParameters :=
  (Continuation.sourceWindCell c.receipt c.admitted).parameters

def parameters (c : Trajectory) : Parameters := c.parametersQ.parameters

theorem parameters_original (c : Trajectory) :
    c.parameters = Navier.FreeSurfaceResponseVerticalEnstrophy.originalParameters c.receipt c.admitted :=
  Continuation.sourceWindCell_parameters c.receipt c.admitted

def order (c : Trajectory) : Projection.Order := Continuation.receiptOrder c.receipt

def active (c : Trajectory) (k : BasisIndex) : Prop :=
  k.2.2.2.val < c.order (Projection.basisSector k.1)

instance (c : Trajectory) (k : BasisIndex) : Decidable (c.active k) :=
  inferInstanceAs (Decidable (_ < _))

def temporalDegree (c : Trajectory) : ℕ :=
  match c.receipt.method with
  | .BackwardEuler => 1
  | .RadauIIA => 2

def depthDegree (c : Trajectory) : ℕ := max (c.order .poloidal + 1) (c.order .transverse)

def component (s : Sector) : Fin 3 := if s = .poloidal then 0 else 1

def velocityCoefficient (c : Trajectory) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8)
    (j : Fin 3) : ℚ := PhysicalCoefficients.amplitude c.receipt m ph (component s) i j

def powerCoefficient (c : Trajectory) (k : BasisIndex) (j : Fin 3) : ℚ :=
  if c.active k then c.velocityCoefficient (Projection.basisSector k.1) k.2.1 k.2.2.1 k.2.2.2 j else 0

def heightCoefficient (c : Trajectory) (m : Fin 3) (ph : Fin 2) (j : Fin 3) : ℚ :=
  PhysicalCoefficients.amplitude c.receipt m ph 2 0 j

def startLoad (c : Trajectory) (m : Fin 3) : Continuation.TractionQ :=
  Continuation.sourceTraction (entry c.receipt.start_load m)

def endLoad (c : Trajectory) (m : Fin 3) : Continuation.TractionQ :=
  Continuation.sourceTraction (entry c.receipt.end_load m)

def cartesianPhase (τ : Continuation.TractionQ) (a : Fin 3) (ph : Fin 2) : ℚ :=
  Fin.lastCases τ.normal τ.shear a ph

def loadCoefficient (c : Trajectory) (m a : Fin 3) (ph : Fin 2) (j : Fin 2) : ℚ :=
  if j = 0 then cartesianPhase (c.startLoad m) a ph
  else cartesianPhase (c.endLoad m) a ph - cartesianPhase (c.startLoad m) a ph

theorem time_coefficient_zero (c : Trajectory) (m : Fin 3) (ph : Fin 2) (b : Fin 3)
    (i : Fin 8) (j : Fin 3) (outside : c.temporalDegree < j.val) :
    PhysicalCoefficients.amplitude c.receipt m ph b i j = 0 := by
  cases h : c.receipt.method
  · have last : j = 2 := by
      apply Fin.ext
      change _ = 2
      have hh : 1 < j.val := by simpa [temporalDegree, h] using outside
      omega
    subst j
    rw [PhysicalCoefficients.euler_amplitude _ _ _ _ _ _ h]
    rfl
  · have hh : 2 < j.val := by simpa [temporalDegree, h] using outside
    omega

theorem powerCoefficient_zero (c : Trajectory) (k : BasisIndex) (j : Fin 3)
    (outside : c.temporalDegree < j.val) : c.powerCoefficient k j = 0 := by
  simp only [powerCoefficient, velocityCoefficient, c.time_coefficient_zero _ _ _ _ _ outside, ite_self]

theorem heightCoefficient_zero (c : Trajectory) (m : Fin 3) (ph : Fin 2) (j : Fin 3)
    (outside : c.temporalDegree < j.val) : c.heightCoefficient m ph j = 0 :=
  c.time_coefficient_zero m ph 2 0 j outside

def powerValue (θ : ℝ) {n : ℕ} (a : Fin n → ℚ) : ℝ :=
  ∑ j, (a j : ℝ) * θ ^ j.val

def velocity (c : Trajectory) (θ : ℝ) : Transport.SlabVelocity :=
  Projection.activeVelocity c.parameters c.order
    (fun s m ph i => powerValue θ (c.velocityCoefficient s m ph i))

def graph (c : Trajectory) (θ : ℝ) : Horizontal → ℝ :=
  physicalHeight c.parameters (fun m => WithLp.toLp 2 (fun ph => powerValue θ (c.heightCoefficient m ph)))

def applied (c : Trajectory) (θ : ℝ) (x : Horizontal) (a : Fin 3) : ℝ :=
  physicalHeight c.parameters (fun m => WithLp.toLp 2 (fun ph => powerValue θ (c.loadCoefficient m a ph))) x

theorem powerValue_eq_path (θ : ℝ) (a : Fin 3 → ℚ) :
    powerValue θ a = ResidualMoments.path (fun j => (a j : ℝ)) θ := by
  unfold powerValue ResidualMoments.path
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem velocity_stored (c : Trajectory) (t : ℝ) :
    c.velocity (t / c.duration) = GraphKinetic.storedVelocity c.receipt c.admitted t := by
  unfold velocity GraphKinetic.storedVelocity
  have hp : c.parameters = (GraphKinetic.sourceOperands c.receipt c.admitted).p := rfl
  rw [hp]
  congr 1
  funext s m ph i
  simp only [powerValue_eq_path, GraphKinetic.storedAmplitude, GraphKinetic.duration,
    velocityCoefficient]
  cases s <;> rfl

theorem graph_stored (c : Trajectory) (t : ℝ) :
    c.graph (t / c.duration) = GraphKinetic.storedGraph c.receipt c.admitted t := by
  unfold graph GraphKinetic.storedGraph
  have hp : c.parameters = (GraphKinetic.sourceOperands c.receipt c.admitted).p := rfl
  rw [hp]
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  change powerValue (t / c.duration) (c.heightCoefficient m ph) =
    GraphKinetic.storedAmplitude c.receipt m ph 2 0 t
  rw [powerValue_eq_path]
  rfl

theorem velocity_endpoint (c : Trajectory) : c.velocity 1 =
    Projection.activeVelocity c.parameters c.order
      (fun s m ph i => ((Continuation.sourceBase c.receipt).velocity s m ph i : ℝ)) := by
  have v := c.velocity_stored (c.duration : ℝ)
  rw [div_self c.duration_pos.ne'] at v
  change c.velocity 1 = GraphKinetic.storedVelocity c.receipt c.admitted (GraphKinetic.duration c.receipt) at v
  rw [GraphKinetic.storedVelocity_end _ _ c.duration_pos.ne'] at v
  rw [v, Projection.activeVelocity_rational]
  rfl

theorem velocity_sum (c : Trajectory) (θ z : ℝ) (x : Horizontal) (a : Fin 3) :
    c.velocity θ z x a =
      ∑ k : BasisIndex, (powerValue θ (c.powerCoefficient k)) * Projection.indexedBasis c.parameters k z x a := by
  rw [velocity, Projection.activeVelocity_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rcases k with ⟨s, m, ph, i⟩
  by_cases h : (i : ℕ) < c.order (Projection.basisSector s)
  · simp [Projection.basisWeight, powerCoefficient, active, powerValue, h]
  · simp [Projection.basisWeight, powerCoefficient, active, powerValue, h]

theorem applied_affine (c : Trajectory) (θ : ℝ) (x : Horizontal) (a : Fin 3) :
    c.applied θ x a = (1 - θ) * c.applied 0 x a + θ * c.applied 1 x a := by
  simp only [applied, physicalHeight, bandHeight, height_apply, powerValue,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, mul_zero, add_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Trajectory

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
