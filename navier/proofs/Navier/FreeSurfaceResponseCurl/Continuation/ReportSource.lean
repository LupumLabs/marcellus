import Navier.FreeSurfaceResponseCurl.Continuation.Report
import Navier.FreeSurfaceResponseCurl.Continuation.Source

/-! The signed endpoint report on two joined committed wind receipts. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection ResidualWords Transport
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseSource.Capture (stageCount)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Transport.Source (Endpoint endpointVelocity)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private theorem contact_parameters {first next : Receipt} (contact : ReceiptContact first next)
    (firstAdmitted : AdmittedParameters first) (nextAdmitted : AdmittedParameters next) :
    originalParameters first firstAdmitted = originalParameters next nextAdmitted := by
  have words (x y : Array U64 6#usize) (same : x = y)
      (hx : Admission.AdmittedPrefix x 6) (hy : Admission.AdmittedPrefix y 6) :
      Admission.originalWords x hx = Admission.originalWords y hy := by
    subst y
    rfl
  exact congrArg ParameterWords.parameters (words _ _ contact.parameters firstAdmitted nextAdmitted)

private theorem contact_order {first next : Receipt} (endpoint : Endpoint first)
    (contact : ReceiptContact first next) :
    sourceOrder endpoint = receiptOrder next := by
  calc
    _ = receiptOrder first := by
      funext s
      cases s <;> exact sourceOrder_original endpoint _
    _ = _ := contact.order_eq

/-- The first kick starts at the captured endpoint. Its carried velocity and
unchanged height seed the next prescribed cell. The second split and the
reported observables use that next cell's exact active last stage and duration. -/
theorem successful_source_continuation_report {first next : Receipt}
    (endpoint : Endpoint first) (firstAdmitted : AdmittedParameters first)
    (firstPositive : PositiveWord first.duration.bits.val)
    (domain : Meaning.Domain next) (contact : ReceiptContact first next)
    (firstRate : Rate) (firstFit : sourceFits endpoint firstRate) (pair : StagePair)
    (resetFits : (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).Fits (sourceBase first) pair.reset)
    (radicalFits : (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).zeroLoad.Fits
      (sourceRadical endpoint firstRate) pair.radical)
    (g : KickRates)
    (fit :
      let c := sourceWindCell next (Meaning.Domain.parameters (self := next) domain)
      g.Fits c.parameters.depth c.parameters.fundamental c.order
        (pair.reset (lastStage c.method)).velocity (pair.radical (lastStage c.method)).velocity) :
    let c := sourceWindCell next (Meaning.Domain.parameters (self := next) domain)
    let p := c.parameters.parameters
    let a := sourceBase first
    let b := sourceRadical endpoint firstRate
    (Commit.endpointTime first).bits = next.start.bits ∧
    (sourceDuration endpoint : ℝ) = wordValue first.duration.bits.val ∧
    (c.duration : ℝ) = Meaning.duration next ∧
    (∀ test : RealRate,
      kineticPair p (activeVelocity p c.order test) (projectedAcceleration p c.order firstRate) =
        kineticPair p (activeVelocity p c.order test) (convectiveAcceleration (endpointVelocity firstAdmitted))) ∧
    phaseVelocity p c.order a.velocity b.velocity = sourceSplitVelocity endpoint firstAdmitted firstRate ∧
    carriedGraph p a b = resetGraph p a ∧
    (∀ (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2),
      stage.val < stageCount c.method → c.ActiveRow row →
        originalStageRow next domain (Meaning.old next) (fun j => (pair.reset j).coefficients)
          m stage row ph = 0 ∧
        originalStageRow next domain (fun mode => Meaning.old next mode + inverseRootTwo • b.coefficients mode)
          (fun j => carryCoefficients (pair.reset j) (pair.radical j)) m stage row ph = 0) ∧
    (pair.endpointReport c.method c.parameters.depth c.parameters.fundamental c.order c.duration g).Correct
      p c.order c.duration (pair.reset (lastStage c.method)) (pair.radical (lastStage c.method)) g := by
  dsimp only
  let admitted := Meaning.Domain.parameters (self := next) domain
  let c := sourceWindCell next admitted
  have pEq : c.parameters.parameters = originalParameters first firstAdmitted :=
    (sourceWindCell_parameters next admitted).trans (contact_parameters contact firstAdmitted admitted).symm
  have orderEq : c.order = sourceOrder endpoint := (contact_order endpoint contact).symm
  have duration : (c.duration : ℝ) = Meaning.duration next := rationalWord_cast _
  have weak : ∀ test : RealRate,
      kineticPair c.parameters.parameters (activeVelocity c.parameters.parameters c.order test)
          (projectedAcceleration c.parameters.parameters c.order firstRate) =
        kineticPair c.parameters.parameters (activeVelocity c.parameters.parameters c.order test)
          (convectiveAcceleration (endpointVelocity firstAdmitted)) := by
    rw [pEq, orderEq]
    exact successful_source_projection endpoint firstAdmitted firstPositive firstRate firstFit
  have split : phaseVelocity c.parameters.parameters c.order (sourceBase first).velocity
      (sourceRadical endpoint firstRate).velocity = sourceSplitVelocity endpoint firstAdmitted firstRate := by
    rw [pEq, orderEq, sourceBase_velocity endpoint]
    exact (sourceSplitVelocity_eq_phase endpoint firstAdmitted firstPositive firstRate).symm
  exact ⟨contact.clock, sourceDuration_cast endpoint, duration, weak, split,
    carriedGraph_eq_resetGraph_of_height_zero _ _ _ rfl,
    successful_source_stage_rows endpoint domain contact firstRate pair resetFits radicalFits,
    pair.endpointReport_correct c.method c.parameters.parameters c.parameters.depth c.parameters.fundamental
      rfl rfl c.order c.duration g fit⟩

end
end Navier.FreeSurfaceResponseCurl.Continuation
