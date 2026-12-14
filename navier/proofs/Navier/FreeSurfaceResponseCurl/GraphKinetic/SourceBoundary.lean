import Navier.FreeSurfaceResponseCurl.GraphKinetic.SourceRates
import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumFields

/-! Boundary and regularity facts from the active stored shapes.
The bed contact uses all three velocity components. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open scoped ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem sourceOperands_parameters (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).p = originalParameters receipt admitted :=
  GraphStress.sourceOperands_parameters receipt admitted

theorem sourceOperands_of_commit (prepared : Prepared) (below : prepared.state.steps.val < U64.max)
    (admitted : AdmittedParameters prepared.receipt) :
    Prepared.commit prepared = Result.ok
      (prepared.receipt, Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below) ∧
    (sourceOperands prepared.receipt admitted).stress.volume =
      GraphFlux.operandsFromState prepared.receipt (Continuation.wordState
        (Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below).state.values) :=
  GraphStress.sourceOperands_of_commit prepared below admitted

private theorem active_bed (order : Projection.Order) (a : Projection.Rate) (m : Fin 3)
    (ph : Fin 2) :
    ((Projection.realProfiles (Projection.activeProfile order a .poloidal)) m ph).eval 0 = 0 ∧
    ((Projection.realProfiles (Projection.activeProfile order a .poloidal)) m ph).derivative.eval 0 = 0 ∧
    ((Projection.realProfiles (Projection.activeProfile order a .transverse)) m ph).eval 0 = 0 := by
  have w (i : Fin 8) : (FreeSurfaceResponseDetail.shape .poloidal i).eval 0 = 0 :=
    (poloidal i).profile.bottom_value
  have wz (i : Fin 8) : (FreeSurfaceResponseDetail.shape .poloidal i).derivative.eval 0 = 0 :=
    (poloidal i).profile.bottom_slope
  have b (i : Fin 8) : (FreeSurfaceResponseDetail.shape .transverse i).eval 0 = 0 :=
    (transversePotential i).profile.bottom_slope
  simp only [Projection.realProfiles_activeProfile, Projection.realActiveProfile,
    Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, w, wz, b, mul_zero, Finset.sum_const_zero, and_self]

theorem sourceOperands_noSlip (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (x : Horizontal) (i : Fin 3) :
    let o := sourceOperands receipt admitted
    o.velocity (-o.p.physical.1.depth) x i = 0 := by
  dsimp only
  let o := sourceOperands receipt admitted
  let w := Projection.realProfiles o.stress.poloidal
  let b := Projection.realProfiles o.stress.transverse
  have chart : depthCoordinate o.p (-o.p.physical.1.depth) = 0 := by simp [depthCoordinate]
  have bed (m : Fin 3) (ph : Fin 2) :
      (w m ph).eval 0 = 0 ∧ (w m ph).derivative.eval 0 = 0 ∧ (b m ph).eval 0 = 0 :=
    active_bed (Continuation.receiptOrder receipt) (Continuation.sourceBase receipt).velocity m ph
  have w₀ (m : Fin 3) : evaluateDepth w m 0 = 0 := by
    apply PiLp.ext
    intro ph
    exact (bed m ph).1
  have wz₀ (m : Fin 3) : evaluateDepth (differentiateDepth w) m 0 = 0 := by
    apply PiLp.ext
    intro ph
    exact (bed m ph).2.1
  have b₀ (m : Fin 3) : evaluateDepth b m 0 = 0 := by
    apply PiLp.ext
    intro ph
    exact (bed m ph).2.2
  change physicalVelocity o.p w b (-o.p.physical.1.depth) x i = 0
  rw [Transport.physicalVelocity_eq_height, chart]
  have modal (m : Fin 3) :
      Stretching.modalVelocity o.p (responseBand.frequency m)
        (evaluateDepth w m 0) (evaluateDepth (differentiateDepth w) m 0) (evaluateDepth b m 0) i = 0 := by
    rw [w₀, wz₀, b₀]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.lastCases_last
    · simp [Stretching.modalVelocity, horizontalCoefficient]
  simp [modal, physicalHeight, bandHeight, height_apply]

namespace Operands

theorem pressure_smooth (o : Operands) : ContDiff ℝ ∞ (Transport.packed o.pressure) := by
  rw [o.pressure_eq_modeField]
  exact modeField_smooth _ _

theorem pressure_periodic (o : Operands) (z : ℝ) (x : Horizontal) (j : Fin 2) :
    o.pressure z (x + o.p.period • Pi.single j 1) = o.pressure z x := by
  rw [o.pressure_eq_modeField]
  exact modeField_periodic _ _ _ _ _

theorem graphRate_continuous (o : Operands) : Continuous o.graphRate :=
  (GraphFlux.physicalHeight_smooth _ _).continuous

theorem velocityRate_smooth (o : Operands) (i : Fin 3) :
    ContDiff ℝ ∞ (Transport.packed fun z x => o.velocityRate z x i) :=
  Transport.physicalVelocity_smooth _ _ _ _

end Operands
end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
