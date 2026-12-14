import Navier.Stokes3ViscosityProducerCapture.Narrow
import Navier.Stokes3ViscosityProducerCapture.RationalOperations

/-! The actual successful viscosity helper retains its complete source call chain. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate

namespace Navier.Stokes3ViscosityProducerCapture.ProducerTrace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private def tryBind {A B E : Type} (convert : core.convert.From CertificateRefusal E)
    (input : Result (core.result.Result A E))
    (next : A → Result (core.result.Result B CertificateRefusal)) :
    Result (core.result.Result B CertificateRefusal) := do
  let reply ← input
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue value => next value
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert residual

private theorem try_bind_successful {A B E : Type} (convert : core.convert.From CertificateRefusal E)
    (input : Result (core.result.Result A E))
    (next : A → Result (core.result.Result B CertificateRefusal)) (out : B)
    (called : tryBind convert input next = ok (.Ok out)) :
    ∃ value, input = ok (.Ok value) ∧ next value = ok (.Ok out) := by
  unfold tryBind at called
  obtain ⟨reply, replyCall, continuation⟩ := bind_successful _ _ _ called
  obtain ⟨value, replyOk, continued⟩ := try_successful convert reply next out
    (by cases reply <;>
      simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  exact ⟨value, replyOk ▸ replyCall, continued⟩

private def sourceBody (viscosity : Exact) (period : I64) :
    Result (core.result.Result (Array I64 2#usize) CertificateRefusal) := do
  let nu ← CertificateRational.exact viscosity
  let pInput ← lift (core.convert.num.FromI128I64.from period)
  tryBind (core.convert.FromSame CertificateRefusal) (CertificateRational.new pInput 1#u128) (fun p => do
    let option ← CertificateRational.reciprocal p
    let inverse ← core.option.Option.unwrap_or_else
      observation.row.viscosity_fixed.closure.Insts.CoreOpsFunctionFnOnceTupleCertificateRational option ()
    tryBind (core.convert.FromSame CertificateRefusal) (CertificateRational.new 2#i128 1#u128) (fun two =>
      tryBind CertificateRefusal.Insts.CoreConvertFromCapacity (CertificateRational.multiply inverse two) (fun twoOver => do
        let piLow ← pressure.pinned_pi_lower
        tryBind CertificateRefusal.Insts.CoreConvertFromCapacity (CertificateRational.multiply nu piLow) (fun lowProduct =>
          tryBind CertificateRefusal.Insts.CoreConvertFromCapacity (CertificateRational.multiply lowProduct twoOver) (fun low => do
            let piHigh ← pressure.pinned_pi_upper
            tryBind CertificateRefusal.Insts.CoreConvertFromCapacity (CertificateRational.multiply nu piHigh) (fun highProduct =>
              tryBind CertificateRefusal.Insts.CoreConvertFromCapacity (CertificateRational.multiply highProduct twoOver) (fun high =>
                tryBind (core.convert.FromSame CertificateRefusal) (observation.row.fixed low) (fun lowFixed => do
                  let lowWord ← Array.index_usize lowFixed 0#usize
                  tryBind (core.convert.FromSame CertificateRefusal) (observation.row.fixed high) (fun highFixed => do
                    let highWord ← Array.index_usize highFixed 1#usize
                    observation.row.narrow (Array.make 2#usize [lowWord, highWord]))))))))))

structure Trace (viscosity : Exact) (period : I64) (out : Array I64 2#usize) where
  nu : Rational
  p : Rational
  inverse : Rational
  two : Rational
  twoOver : Rational
  piLow : Rational
  lowProduct : Rational
  low : Rational
  piHigh : Rational
  highProduct : Rational
  high : Rational
  lowFixed : Array I128 2#usize
  highFixed : Array I128 2#usize
  exactCall : CertificateRational.exact viscosity = ok nu
  periodCall : CertificateRational.new (core.convert.num.FromI128I64.from period) 1#u128 = ok (.Ok p)
  reciprocalCall : CertificateRational.reciprocal p = ok (some inverse)
  twoCall : CertificateRational.new 2#i128 1#u128 = ok (.Ok two)
  twoOverCall : CertificateRational.multiply inverse two = ok (.Ok twoOver)
  piLowCall : pressure.pinned_pi_lower = ok piLow
  lowProductCall : CertificateRational.multiply nu piLow = ok (.Ok lowProduct)
  lowCall : CertificateRational.multiply lowProduct twoOver = ok (.Ok low)
  piHighCall : pressure.pinned_pi_upper = ok piHigh
  highProductCall : CertificateRational.multiply nu piHigh = ok (.Ok highProduct)
  highCall : CertificateRational.multiply highProduct twoOver = ok (.Ok high)
  lowFixedCall : observation.row.fixed low = ok (.Ok lowFixed)
  highFixedCall : observation.row.fixed high = ok (.Ok highFixed)
  narrowCall : observation.row.narrow (Array.make 2#usize [lowFixed.val[0]!, highFixed.val[1]!]) = ok (.Ok out)

theorem successful (viscosity : Exact) (period : I64) (out : Array I64 2#usize)
    (called : observation.row.viscosity_fixed viscosity period = ok (.Ok out)) :
    Nonempty (Trace viscosity period out) := by
  have bodyEq : sourceBody viscosity period = observation.row.viscosity_fixed viscosity period := by
    unfold sourceBody observation.row.viscosity_fixed tryBind
    congr! 128 <;> funext <;> split <;> rfl
  rw [← bodyEq] at called
  unfold sourceBody at called
  obtain ⟨nu, exactCall, continuation⟩ := bind_successful _ _ _ called
  simp only [lift, bind_tc_ok] at continuation
  obtain ⟨p, periodCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
  obtain ⟨option, reciprocalCall, continuation⟩ := bind_successful _ _ _ continuation
  cases option with
  | none =>
      simp only [core.option.Option.unwrap_or_else,
        observation.row.viscosity_fixed.closure.Insts.CoreOpsFunctionFnOnceTupleCertificateRational.call_once,
        bind_tc_fail] at continuation
      cases continuation
  | some inverse =>
      simp only [core.option.Option.unwrap_or_else, bind_tc_ok] at continuation
      obtain ⟨two, twoCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨twoOver, twoOverCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨piLow, piLowCall, continuation⟩ := bind_successful _ _ _ continuation
      obtain ⟨lowProduct, lowProductCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨low, lowCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨piHigh, piHighCall, continuation⟩ := bind_successful _ _ _ continuation
      obtain ⟨highProduct, highProductCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨high, highCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      obtain ⟨lowFixed, lowFixedCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      rw [array_two_read lowFixed 0#usize (by decide), bind_tc_ok] at continuation
      obtain ⟨highFixed, highFixedCall, continuation⟩ := try_bind_successful _ _ _ _ continuation
      rw [array_two_read highFixed 1#usize (by decide), bind_tc_ok] at continuation
      exact ⟨⟨nu, p, inverse, two, twoOver, piLow, lowProduct, low, piHigh, highProduct, high,
        lowFixed, highFixed, exactCall, periodCall, reciprocalCall, twoCall, twoOverCall, piLowCall,
        lowProductCall, lowCall, piHighCall, highProductCall, highCall, lowFixedCall, highFixedCall,
        continuation⟩⟩

end Navier.Stokes3ViscosityProducerCapture.ProducerTrace

/-- info: 'Navier.Stokes3ViscosityProducerCapture.ProducerTrace.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.ProducerTrace.successful
