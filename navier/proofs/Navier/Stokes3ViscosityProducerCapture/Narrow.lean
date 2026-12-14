import Navier.Stokes3ViscosityProducerCapture.Fixed

/-! Successful source narrowing preserves both signed endpoints. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

theorem array_two_read {T : Type} [Inhabited T] (input : Array T 2#usize) (i : Usize)
    (inside : i.val < 2) : Array.index_usize input i = ok input.val[i.val]! := by
  have bound : i.val < input.val.length := by rw [input.length_eq]; exact inside
  obtain ⟨out, call, same⟩ := spec_imp_exists (Array.index_usize_spec input i (by simpa using inside))
  simpa only [same, getElem!_pos input.val i.val bound] using call

private theorem signed_option_value (ty : IScalarTy) (number : Int) (out : IScalar ty)
    (called : IScalar.tryMkOpt ty number = some out) : out.val = number := by
  have meaning := IScalar.tryMkOpt_eq ty number
  rw [called] at meaning
  exact meaning.1

theorem narrow_successful (input : Array I128 2#usize) (out : Array I64 2#usize)
    (called : row.narrow input = ok (.Ok out)) :
    out.val[0]!.val = input.val[0]!.val ∧ out.val[1]!.val = input.val[1]!.val := by
  have lowRead := array_two_read input 0#usize (by decide)
  have highRead := array_two_read input 1#usize (by decide)
  unfold row.narrow at called
  simp only [lowRead, highRead, I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from, bind_tc_ok] at called
  cases lowCast : IScalar.tryMkOpt .I64 input.val[(0#usize).val]!.val with
  | none =>
      simp only [lowCast, core.result.Result.map_err,
        row.narrow.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at called
      cases called
  | some low =>
      simp only [lowCast, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at called
      cases highCast : IScalar.tryMkOpt .I64 input.val[(1#usize).val]!.val with
      | none =>
          simp only [highCast,
            row.narrow.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at called
          cases called
      | some high =>
          simp only [highCast, bind_tc_ok] at called
          have same : Array.make 2#usize [low, high] = out := core.result.Result.Ok.inj (Result.ok.inj called)
          rw [← same]
          simp only [Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ]
          exact ⟨signed_option_value _ _ _ lowCast, signed_option_value _ _ _ highCast⟩

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.narrow_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.narrow_successful
