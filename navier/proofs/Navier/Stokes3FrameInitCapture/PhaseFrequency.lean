import Navier.Stokes3FrameInitCapture.Frequency

/-! Successful checked frequency multiplication, with its actual refusal order. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseFrequency

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Frequency (coordinate)

abbrev Modes := Array I32 3#usize
abbrev Frequencies := Array I64 3#usize
abbrev Matrix := Array Frequencies 3#usize

def dot (r : Frequencies) (m : Modes) : Int :=
  (coordinate r 0).val * (coordinate m 0).val +
    (coordinate r 1).val * (coordinate m 1).val +
    (coordinate r 2).val * (coordinate m 2).val

def Product (matrix : Matrix) (m : Modes) (l : Frequencies) : Prop :=
  ∀ i : Fin 3, (coordinate l i).val = dot (coordinate matrix i) m

namespace Internal

theorem index_three {T : Type} (a : Array T 3#usize) (i : Usize) (inside : i.val < 3) :
    Array.index_usize a i = ok (coordinate a ⟨i.val, inside⟩) := by
  have bound : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq]
    exact inside
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i bound)
  rw [called]
  exact congrArg ok value

theorem index_zero {T : Type} (a : Array T 3#usize) :
    Array.index_usize a 0#usize = ok (coordinate a 0) := index_three a _ (by decide)
 theorem index_one {T : Type} (a : Array T 3#usize) :
    Array.index_usize a 1#usize = ok (coordinate a 1) := index_three a _ (by decide)
 theorem index_two {T : Type} (a : Array T 3#usize) :
    Array.index_usize a 2#usize = ok (coordinate a 2) := index_three a _ (by decide)

def step (acc coefficient : I64) (mode : I32) : Option I64 :=
  (I64.checked_mul coefficient (core.convert.num.FromI64I32.from mode)).bind
    (fun product => I64.checked_add acc product)

theorem step_successful (acc coefficient out : I64) (mode : I32)
    (called : step acc coefficient mode = some out) :
    out.val = acc.val + coefficient.val * mode.val := by
  unfold step at called
  cases product : I64.checked_mul coefficient (core.convert.num.FromI64I32.from mode) with
  | none => simp only [product, Option.bind_none] at called; cases called
  | some term =>
    simp only [product, Option.bind_some] at called
    have p := Aeneas.Std.core.num.checked_mul_IScalar_bv_spec coefficient
      (core.convert.num.FromI64I32.from mode)
    change Aeneas.Std.core.num.checked_mul_IScalar _ _ = some term at product
    rw [product] at p
    have a := Aeneas.Std.core.num.checked_add_IScalar_bv_spec acc term
    change Aeneas.Std.core.num.checked_add_IScalar _ _ = some out at called
    rw [called] at a
    simpa only [p.2.2.1, core.convert.num.FromI64I32.from_val_eq] using a.2.2.1

theorem row_equation (r : Frequencies) (m : Modes) :
    row.frame_frequency_row r m = ok (match step 0#i64 (coordinate r 0) (coordinate m 0) with
      | none => .Err cartesian.stokes3.certificate.CertificateRefusal.Capacity
      | some first => match step first (coordinate r 1) (coordinate m 1) with
        | none => .Err cartesian.stokes3.certificate.CertificateRefusal.Capacity
        | some second => match step second (coordinate r 2) (coordinate m 2) with
          | none => .Err cartesian.stokes3.certificate.CertificateRefusal.Capacity
          | some third => .Ok third) := by
  unfold row.frame_frequency_row
  simp only [index_zero, index_one, index_two, bind_tc_ok, lift]
  unfold step
  simp only [core.option.Option.and_then,
    row.frame_frequency_row.closure.Insts.CoreOpsFunctionFnOnceTupleI64OptionI64.call_once,
    row.frame_frequency_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleI64OptionI64.call_once,
    row.frame_frequency_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleI64OptionI64.call_once]
  dsimp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  repeat' first
    | rfl
    | (split <;> simp_all)

end Internal

theorem row_successful (r : Frequencies) (m : Modes) (out : I64)
    (called : row.frame_frequency_row r m = ok (.Ok out)) : out.val = dot r m := by
  rw [Internal.row_equation] at called
  cases firstCall : Internal.step 0#i64 (coordinate r 0) (coordinate m 0) with
  | none => simp only [firstCall] at called; cases called
  | some first =>
    cases secondCall : Internal.step first (coordinate r 1) (coordinate m 1) with
    | none => simp only [firstCall, secondCall] at called; cases called
    | some second =>
      cases thirdCall : Internal.step second (coordinate r 2) (coordinate m 2) with
      | none => simp only [firstCall, secondCall, thirdCall] at called; cases called
      | some third =>
        have same : third = out := by simpa only [firstCall, secondCall, thirdCall, Result.ok.injEq,
          core.result.Result.Ok.injEq] using called
        subst out
        rw [Internal.step_successful _ _ _ _ thirdCall,
          Internal.step_successful _ _ _ _ secondCall,
          Internal.step_successful _ _ _ _ firstCall]
        change (0 : Int) + _ + _ + _ = _
        simp only [zero_add, dot]

theorem successful (matrix : Matrix) (m : Modes) (l : Frequencies)
    (called : row.frame_frequency matrix m = ok (.Ok l)) : Product matrix m l := by
  unfold row.frame_frequency at called
  simp only [Internal.index_zero, Internal.index_one, Internal.index_two,
    bind_tc_ok] at called
  obtain ⟨r0, c0, rest⟩ := Navier.Stokes3ViscosityProducerCapture.bind_successful _ _ _ called
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
    cases rest
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨r1, c1, rest⟩ := Navier.Stokes3ViscosityProducerCapture.bind_successful _ _ _ rest
    cases r1 with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
      cases rest
    | Ok y =>
      simp only [bind_tc_ok] at rest
      obtain ⟨r2, c2, rest⟩ := Navier.Stokes3ViscosityProducerCapture.bind_successful _ _ _ rest
      cases r2 with
      | Err e =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
        cases rest
      | Ok z =>
        have same : Array.make 3#usize [x, y, z] = l := by
          simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            Result.ok.injEq, core.result.Result.Ok.injEq] using rest
        subst l
        intro i
        fin_cases i
        · exact row_successful _ _ _ c0
        · exact row_successful _ _ _ c1
        · exact row_successful _ _ _ c2

end Navier.Stokes3FrameInitCapture.PhaseFrequency

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseFrequency.row_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseFrequency.row_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseFrequency.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseFrequency.successful
