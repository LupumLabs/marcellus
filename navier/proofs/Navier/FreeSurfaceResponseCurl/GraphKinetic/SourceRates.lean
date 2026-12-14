import Navier.FreeSurfaceResponseCurl.GraphKinetic.Operands
import Navier.FreeSurfaceResponseCurl.Projection.WeakBasis

/-! The original BE/Radau polynomial and its end-left physical-time rate.
All three original modal coefficient arrays are read from the same receipt. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def duration (receipt : Receipt) : ℝ := PhysicalInputs.durationQ receipt

theorem duration_original (receipt : Receipt) :
    duration receipt = wordValue receipt.duration.bits.val :=
  PhysicalInputs.duration_cast receipt

/-- Physical-time endpoint derivative of one original source coefficient. -/
def endRate (receipt : Receipt) (m : Fin 3) (ph : Fin 2) (component : Fin 3) (i : Fin 8) : ℚ :=
  let a := PhysicalCoefficients.wordQ receipt m ph component i
  Continuation.stageRateQ receipt.method (PhysicalInputs.durationQ receipt) (a 0) (a 1) (a 2)
    (Commit.endpointIndex receipt.method)

private def component (s : Sector) : Fin 3 :=
  match s with
  | .poloidal => 0
  | .transverse => 1

def velocityEndRate (receipt : Receipt) : Projection.Rate :=
  fun s m ph i => endRate receipt m ph (component s) i

def sourceOperands (receipt : Receipt) (admitted : AdmittedParameters receipt) : Operands :=
  ⟨GraphStress.sourceOperands receipt admitted,
    fun m ph => endRate receipt m ph 2 0,
    Projection.activeProfile (Continuation.receiptOrder receipt) (velocityEndRate receipt) .transverse⟩

theorem source_poloidal_rate (receipt : Receipt) :
    Projection.activeProfile (Continuation.receiptOrder receipt) (velocityEndRate receipt) .poloidal =
      GraphStress.sourcePoloidalRate receipt := rfl

/-- Coefficients of the original normalized-time polynomial, evaluated in
seconds elapsed since the start of the receipt. -/
def storedAmplitude (receipt : Receipt) (m : Fin 3) (ph : Fin 2) (c : Fin 3) (i : Fin 8)
    (t : ℝ) : ℝ :=
  ResidualMoments.path
    (fun power => (PhysicalCoefficients.amplitude receipt m ph c i power : ℝ)) (t / duration receipt)

private theorem storedAmplitude_smooth (receipt : Receipt) (m : Fin 3) (ph : Fin 2)
    (c : Fin 3) (i : Fin 8) : ContDiff ℝ ∞ (storedAmplitude receipt m ph c i) := by
  unfold storedAmplitude ResidualMoments.path
  simp only [smul_eq_mul]
  fun_prop

private theorem endpointWord_velocity (receipt : Receipt) (s : Sector) (m : Fin 3) (ph : Fin 2)
    (i : Fin 8) :
    PhysicalCoefficients.wordQ receipt m ph (component s) i
      (Fin.succ (Commit.endpointIndex receipt.method)) = (Continuation.sourceBase receipt).velocity s m ph i := by
  cases s <;> cases method : receipt.method <;>
    rw [Continuation.sourceBase, Commit.endpoint, method] <;> rfl

private theorem endpointWord_height (receipt : Receipt) (m : Fin 3) (ph : Fin 2) :
    PhysicalCoefficients.wordQ receipt m ph 2 0
      (Fin.succ (Commit.endpointIndex receipt.method)) = (Continuation.sourceBase receipt).height m ph := by
  cases method : receipt.method <;>
    rw [Continuation.sourceBase, Commit.endpoint, method] <;> rfl

theorem storedAmplitude_end (receipt : Receipt) (m : Fin 3) (ph : Fin 2) (c : Fin 3) (i : Fin 8)
    (nonzero : duration receipt ≠ 0) :
    storedAmplitude receipt m ph c i (duration receipt) =
      (PhysicalCoefficients.wordQ receipt m ph c i (Fin.succ (Commit.endpointIndex receipt.method)) : ℝ) := by
  unfold storedAmplitude
  rw [div_self nonzero]
  cases method : receipt.method with
  | BackwardEuler =>
    simp_rw [PhysicalCoefficients.euler_amplitude receipt m ph c i _ method]
    simp [ResidualMoments.path, ResidualMoments.eulerCoefficients, Fin.sum_univ_three,
      Commit.endpointIndex]
  | RadauIIA =>
    simp_rw [PhysicalCoefficients.radau_amplitude receipt m ph c i _ method]
    norm_num [ResidualMoments.path, ResidualMoments.radauCoefficients, Fin.sum_univ_three,
      Commit.endpointIndex, method, Matrix.cons_val_two]
    ring

theorem storedAmplitude_derivative (receipt : Receipt) (m : Fin 3) (ph : Fin 2)
    (c : Fin 3) (i : Fin 8) (nonzero : duration receipt ≠ 0) :
    HasDerivAt (storedAmplitude receipt m ph c i) (endRate receipt m ph c i : ℝ) (duration receipt) := by
  let a (power : Fin 3) := (PhysicalCoefficients.amplitude receipt m ph c i power : ℝ)
  have rate : ResidualMoments.path (ResidualMoments.rateCoefficients (duration receipt) a) 1 =
      (endRate receipt m ph c i : ℝ) := by
    dsimp only [a]
    have hd : ((PhysicalInputs.durationQ receipt : ℚ) : ℝ) = duration receipt := rfl
    cases method : receipt.method with
    | BackwardEuler =>
      simp_rw [PhysicalCoefficients.euler_amplitude receipt m ph c i _ method]
      simp [ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.eulerCoefficients,
        Fin.sum_univ_three, endRate, Continuation.stageRateQ, method, hd, div_eq_inv_mul]
    | RadauIIA =>
      simp_rw [PhysicalCoefficients.radau_amplitude receipt m ph c i _ method]
      norm_num [ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.radauCoefficients,
        Fin.sum_univ_three, endRate, Continuation.stageRateQ, Commit.endpointIndex,
        method, hd, div_eq_inv_mul, Matrix.cons_val_two]
      ring
  have h := PhysicalRates.physical_path_derivative (duration receipt) nonzero a (duration receipt)
  rw [div_self nonzero, rate] at h
  exact h

def storedVelocity (receipt : Receipt) (admitted : AdmittedParameters receipt) (t : ℝ) :
    Transport.SlabVelocity :=
  Projection.activeVelocity (sourceOperands receipt admitted).p (Continuation.receiptOrder receipt)
    (fun s m ph i => storedAmplitude receipt m ph (component s) i t)

def storedGraph (receipt : Receipt) (admitted : AdmittedParameters receipt) (t : ℝ) :
    Horizontal → ℝ :=
  physicalHeight (sourceOperands receipt admitted).p
    (fun m => WithLp.toLp 2 (fun ph => storedAmplitude receipt m ph 2 0 t))

theorem storedVelocity_end (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (nonzero : duration receipt ≠ 0) :
    storedVelocity receipt admitted (duration receipt) = (sourceOperands receipt admitted).velocity := by
  unfold storedVelocity
  simp_rw [storedAmplitude_end receipt _ _ _ _ nonzero, endpointWord_velocity]
  rw [Projection.activeVelocity_rational]
  rfl

theorem storedGraph_end (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (nonzero : duration receipt ≠ 0) :
    storedGraph receipt admitted (duration receipt) = (sourceOperands receipt admitted).graph := by
  unfold storedGraph
  simp_rw [storedAmplitude_end receipt _ _ _ _ nonzero, endpointWord_height]
  rfl

private theorem graphRate_eq_height (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).graphRate =
      physicalHeight (sourceOperands receipt admitted).p
        (fun m => WithLp.toLp 2 (fun ph => (endRate receipt m ph 2 0 : ℝ))) := rfl

private theorem velocityRate_eq_active (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).velocityRate =
      Projection.activeVelocity (sourceOperands receipt admitted).p (Continuation.receiptOrder receipt)
        (fun s m ph i => (velocityEndRate receipt s m ph i : ℝ)) := by
  rw [Projection.activeVelocity_rational, source_poloidal_rate]
  rfl

theorem storedVelocity_derivative (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (nonzero : duration receipt ≠ 0) (z : ℝ) (x : Horizontal) (j : Fin 3) :
    HasDerivAt (fun t => storedVelocity receipt admitted t z x j)
      ((sourceOperands receipt admitted).velocityRate z x j) (duration receipt) := by
  unfold storedVelocity
  rw [velocityRate_eq_active]
  simp_rw [Projection.activeVelocity_eq_sum]
  apply HasDerivAt.fun_sum
  intro k _
  rcases k with ⟨s, m, ph, i⟩
  dsimp only [Projection.basisWeight, velocityEndRate]
  split_ifs
  · exact (storedAmplitude_derivative receipt m ph _ i nonzero).mul_const _
  · simpa only [zero_mul] using hasDerivAt_const (duration receipt) (0 : ℝ)

theorem storedVelocity_smooth (receipt : Receipt) (admitted : AdmittedParameters receipt) (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : ℝ × Transport.SlabPoint =>
      Transport.packed (fun z x => storedVelocity receipt admitted q.1 z x i) q.2) := by
  unfold storedVelocity Transport.packed
  simp_rw [Projection.activeVelocity_eq_sum]
  apply ContDiff.sum
  intro k _
  have h := (Projection.indexedBasis_smooth (sourceOperands receipt admitted).p k i).comp
    (contDiff_snd (n := ∞) : ContDiff ℝ ∞ (fun q : ℝ × Transport.SlabPoint => q.2))
  rcases k with ⟨s, m, ph, index⟩
  dsimp only [Projection.basisWeight]
  split_ifs
  · exact ((storedAmplitude_smooth receipt m ph _ index).comp contDiff_fst).mul h
  · exact contDiff_const.mul h

theorem storedGraph_derivative (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (nonzero : duration receipt ≠ 0) (x : Horizontal) :
    HasDerivAt (fun t => storedGraph receipt admitted t x)
      ((sourceOperands receipt admitted).graphRate x) (duration receipt) := by
  rw [graphRate_eq_height]
  simp only [storedGraph, physicalHeight, bandHeight, height_apply]
  apply HasDerivAt.fun_sum
  intro m _
  exact (((storedAmplitude_derivative receipt m 0 2 0 nonzero).mul_const _).add
    ((storedAmplitude_derivative receipt m 1 2 0 nonzero).mul_const _)).const_mul _

theorem storedGraph_smooth (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    ContDiff ℝ ∞ (fun q : ℝ × Horizontal => storedGraph receipt admitted q.1 q.2) := by
  simp only [storedGraph, physicalHeight, bandHeight, height_apply]
  apply ContDiff.sum
  intro m _
  have angleSmooth : ContDiff ℝ ∞ (fun q : ℝ × Horizontal =>
      angle (responseBand.frequency m).wavevector ((sourceOperands receipt admitted).p.fundamental • q.2)) := by
    simp only [angle, Pi.smul_apply, smul_eq_mul]
    fun_prop
  exact contDiff_const.mul (((storedAmplitude_smooth receipt m 0 2 0).comp contDiff_fst).mul
    angleSmooth.cos |>.add (((storedAmplitude_smooth receipt m 1 2 0).comp contDiff_fst).mul angleSmooth.sin))

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
