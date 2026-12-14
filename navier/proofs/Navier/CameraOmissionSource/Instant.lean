import Navier.CameraOmissionSource.Funs
import Navier.FreeSurface.CameraAccessors
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues

/-! Exact Q32 time and full coverage from the emitted camera context check. -/

open Aeneas Aeneas.Std Result ControlFlow WP NavierCameraOmissionSource

namespace Navier.CameraOmissionSource.Instant

open Navier.FreeSurface Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseSurfaceObservationSource
open free_surface.response.camera_omission

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem parts_call (word : U64) :
    free_surface.response.residual.parts word =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word := rfl

private theorem scaled_product (duration theta : free_surface.response.residual.Parts)
    (elapsed : U64) (shift : I32) (nonnegative : 0 ≤ shift.val)
    (shiftValue : shift.val = duration.exponent.val + theta.exponent.val + 32)
    (elapsedValue : elapsed.val = duration.mantissa.val * theta.mantissa.val * 2^shift.toNat) :
    (elapsed.val : ℝ) / (2 : ℝ)^32 =
      ((duration.mantissa.val : ℝ) * (2 : ℝ)^duration.exponent.val) *
        ((theta.mantissa.val : ℝ) * (2 : ℝ)^theta.exponent.val) := by
  have power : (2 : ℝ)^shift.toNat =
      (2 : ℝ)^duration.exponent.val * (2 : ℝ)^theta.exponent.val * (2 : ℝ)^32 := by
    have shiftNatural : (shift.toNat : ℤ) = shift.val := Int.toNat_of_nonneg nonnegative
    rw [← zpow_natCast (2 : ℝ) shift.toNat, shiftNatural, shiftValue,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  rw [elapsedValue]
  push_cast
  rw [power]
  field_simp

/-- A returned Q32 word denotes the exact product of the two original words. -/
theorem elapsed_successful (duration_bits theta_bits elapsed : U64)
    (actual : elapsed_q32 duration_bits theta_bits = ok (some elapsed)) :
    (elapsed.val : ℝ) / (2 : ℝ)^32 = wordValue duration_bits.val * wordValue theta_bits.val := by
  obtain ⟨duration, durationCall, _⟩ := spec_imp_exists (WordAdmission.parts_spec duration_bits)
  obtain ⟨theta, thetaCall, _⟩ := spec_imp_exists (WordAdmission.parts_spec theta_bits)
  cases duration with
  | none =>
    simp [elapsed_q32, parts_call, durationCall, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at actual
  | some duration =>
    cases theta with
    | none =>
      simp [elapsed_q32, parts_call, durationCall, thetaCall,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at actual
    | some theta =>
      simp only [elapsed_q32, parts_call, durationCall, thetaCall, bind_tc_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch] at actual
      have durationParts := WordAdmission.parts_successful duration_bits duration durationCall
      have thetaParts := WordAdmission.parts_successful theta_bits theta thetaCall
      have durationReal := TimeValues.real_parts duration_bits duration durationParts
      have thetaReal := TimeValues.real_parts theta_bits theta thetaParts
      by_cases thetaZero : theta.mantissa = 0#u64
      · rw [if_pos thetaZero] at actual
        have elapsedZero := Option.some.inj (Result.ok.inj actual)
        have zeroValue : wordValue theta_bits.val = 0 := by simpa [thetaZero] using thetaReal.symm
        rw [← elapsedZero, zeroValue]
        norm_num
      · rw [if_neg thetaZero] at actual
        have durationSign : ¬duration.negative = true := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg durationSign] at actual
        have thetaSign : ¬theta.negative = true := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg thetaSign] at actual
        have durationNonzero : duration.mantissa ≠ 0#u64 := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg durationNonzero] at actual
        have durationLower := durationParts.lower
        have durationUpper := durationParts.upper
        have thetaLower := thetaParts.lower
        have thetaUpper := thetaParts.upper
        obtain ⟨sum, sumCall, sumValue⟩ := spec_imp_exists (I32.add_spec
          (x := duration.exponent) (y := theta.exponent) (by scalar_tac) (by scalar_tac))
        obtain ⟨shift, shiftCall, shiftValue⟩ := spec_imp_exists (I32.add_spec
          (x := sum) (y := 32#i32) (by scalar_tac) (by scalar_tac))
        simp only [sumCall, shiftCall, bind_tc_ok] at actual
        have notSmall : ¬shift < 0#i32 := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg notSmall] at actual
        have notLarge : ¬shift ≥ 64#i32 := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg notLarge] at actual
        have shiftNonnegative : 0 ≤ shift.val := by scalar_tac
        have shiftUpper : shift.val < 64 := by scalar_tac
        let first := core.convert.num.FromU128U64.from duration.mantissa
        let second := core.convert.num.FromU128U64.from theta.mantissa
        have firstValue : first.val = duration.mantissa.val :=
          core.convert.num.FromU128U64.from_val_eq _
        have secondValue : second.val = theta.mantissa.val :=
          core.convert.num.FromU128U64.from_val_eq _
        have productFit : first.val * second.val < 2^128 := by
          rw [firstValue, secondValue]
          have firstFit : duration.mantissa.val < 2^64 := duration.mantissa.bv.isLt
          have secondFit : theta.mantissa.val < 2^64 := theta.mantissa.bv.isLt
          calc
            _ < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_le firstFit secondFit.le (by decide)
            _ = 2^128 := by decide
        obtain ⟨mantissa, productCall, productValue⟩ := spec_imp_exists
          (U128.mul_spec (x := first) (y := second) (by scalar_tac))
        obtain ⟨cap, capCall, capValue, _⟩ := spec_imp_exists
          (U64.ShiftRight_IScalar_spec core.num.U64.MAX shift shiftNonnegative shiftUpper)
        change core.convert.num.FromU128U64.from duration.mantissa *
          core.convert.num.FromU128U64.from theta.mantissa = ok mantissa at productCall
        simp only [lift, bind_tc_ok, productCall, capCall] at actual
        have accepted : ¬mantissa > core.convert.num.FromU128U64.from cap := by
          intro rejected
          simp [rejected] at actual
        rw [if_neg accepted] at actual
        have noTruncation : mantissa.val * 2^shift.toNat < 2^64 := by
          have capped : mantissa.val ≤ cap.val := by
            have := core.convert.num.FromU128U64.from_val_eq cap
            scalar_tac
          have capExact : cap.val = (2^64 - 1) / 2^shift.toNat := by
            simpa only [Nat.shiftRight_eq_div_pow, show core.num.U64.MAX.val = 2^64 - 1 from rfl]
              using capValue
          rw [capExact] at capped
          have shiftedFit := (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2 : ℕ)) _)).mp capped
          omega
        have mantissaFit : mantissa.val < 2^64 := by
          have scale : 0 < (2 : ℕ)^shift.toNat := pow_pos (by decide : 0 < (2 : ℕ)) _
          apply lt_of_le_of_lt _ noTruncation
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left mantissa.val (Nat.succ_le_of_lt scale)
        let narrowed := UScalar.cast .U64 mantissa
        have narrowValue : narrowed.val = mantissa.val := by
          rw [show narrowed.val = mantissa.val % 2^64 from UScalar.cast_val_eq _ _,
            Nat.mod_eq_of_lt mantissaFit]
        obtain ⟨value, shifted, shiftedValue, _⟩ := spec_imp_exists
          (U64.ShiftLeft_IScalar_spec narrowed shift shiftNonnegative shiftUpper)
        change (UScalar.cast .U64 mantissa) <<< shift = ok value at shifted
        simp only [bind_tc_ok, shifted] at actual
        have output : value = elapsed := Option.some.inj (Result.ok.inj actual)
        have elapsedValue : elapsed.val = duration.mantissa.val * theta.mantissa.val * 2^shift.toNat := by
          have exactValue : value.val = mantissa.val * 2^shift.toNat := by
            simpa only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq, narrowValue,
              Nat.mod_eq_of_lt noTruncation] using shiftedValue
          simpa only [output, productValue, firstValue, secondValue] using exactValue
        have exponent : shift.val = duration.exponent.val + theta.exponent.val + 32 := by
          simpa only [sumValue, show (32#i32 : I32).val = 32 from rfl] using shiftValue
        rw [← durationReal, ← thetaReal]
        simp only [if_neg durationSign, if_neg thetaSign]
        exact scaled_product duration theta elapsed shift shiftNonnegative exponent elapsedValue

private def CheckedTimes (camera : CameraSource.Receipt) (elapsed : U64) (checked : ℕ) : Prop :=
  ∀ index < checked, (camera.branches.val[index]!).original_weight.val ≠ 0 →
    (camera.branches.val[index]!).time_q32.val = elapsed.val

private def LoopMeaning (camera : CameraSource.Receipt) (elapsed : U64)
    (reply : core.result.Result U64 CameraMeanNzOmissionRefusal) : Prop :=
  match reply with
  | .Ok value => value = elapsed ∧ CheckedTimes camera elapsed camera.count.val
  | .Err _ => True

private theorem branch_read (camera : CameraSource.Receipt) (index : Usize)
    (inside : index < camera.count) (arrayInside : index < free_surface.camera.MAX_AFFINE_BRANCHES) :
    free_surface.camera.AdmittedAffineCamera.branch camera index =
      ok (some (camera.branches.val[index.val]!)) := by
  have limit : free_surface.camera.MAX_AFFINE_BRANCHES.val = 16 := by
    norm_num [free_surface.camera.MAX_AFFINE_BRANCHES]
  have valid : index.val < camera.branches.length := by
    have := camera.branches.property
    scalar_tac
  obtain ⟨branch, read, stored⟩ := spec_imp_exists (Array.index_usize_spec camera.branches index valid)
  simp only [free_surface.camera.AdmittedAffineCamera.branch, if_pos inside, if_pos arrayInside,
    read, bind_tc_ok, stored, getElem!_pos camera.branches.val index.val valid]

private theorem instant_loop_spec (camera : CameraSource.Receipt) (elapsed : U64) (index : Usize)
    (prior : CheckedTimes camera elapsed index.val) :
    camera_instant_loop camera elapsed camera.count index
      ⦃ reply => LoopMeaning camera elapsed reply ⦄ := by
  unfold camera_instant_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => camera.count.val - i.val)
    (inv := fun i : Usize => CheckedTimes camera elapsed i.val)
    (post := LoopMeaning camera elapsed)
    (body := camera_instant_loop.body camera elapsed camera.count)
    (x := index)
  · intro i checked
    by_cases inside : i < camera.count
    · by_cases arrayInside : i < free_surface.camera.MAX_AFFINE_BRANCHES
      · let branch := camera.branches.val[i.val]!
        have read : free_surface.camera.AdmittedAffineCamera.branch camera i = ok (some branch) :=
          branch_read camera i inside arrayInside
        obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have advance (tagged : branch.original_weight.val ≠ 0 → branch.time_q32.val = elapsed.val) :
            CheckedTimes camera elapsed next.val ∧
              camera.count.val - next.val < camera.count.val - i.val := by
          refine ⟨?_, by scalar_tac⟩
          intro j before nonzero
          by_cases earlier : j < i.val
          · exact checked j earlier nonzero
          · have current : j = i.val := by scalar_tac
            subst j
            exact tagged nonzero
        simp only [camera_instant_loop.body, if_pos inside, read, bind_tc_ok,
          free_surface.camera.AffineBranch.impl.original_weight]
        by_cases zero : branch.original_weight = 0#u32
        · simpa [zero, increment, spec_ok] using
            advance (fun nonzero => (nonzero (by rw [zero]; rfl)).elim)
        · simp only [bne_iff_ne, if_pos zero,
            free_surface.camera.AffineBranch.impl.time_q32, bind_tc_ok]
          by_cases matched : branch.time_q32 = elapsed
          · simpa [matched, increment, spec_ok] using advance (fun _ => congrArg UScalar.val matched)
          · simp [matched, spec_ok, LoopMeaning]
      · simp [camera_instant_loop.body, inside, free_surface.camera.AdmittedAffineCamera.branch,
          arrayInside, spec_ok, LoopMeaning]
    · simp only [camera_instant_loop.body, if_neg inside, spec_ok, LoopMeaning]
      exact ⟨trivial, fun j before => checked j (by scalar_tac)⟩
  · exact prior

/-- Success checks complete coverage and compares every positive original branch
with the exact committed elapsed Q32 word. -/
theorem camera_instant_successful (camera : CameraSource.Receipt)
    (duration_bits theta_bits elapsed : U64)
    (actual : camera_instant camera duration_bits theta_bits = ok (.Ok elapsed)) :
    camera.omitted_mass.val = 0 ∧
      (elapsed.val : ℝ) / (2 : ℝ)^32 = wordValue duration_bits.val * wordValue theta_bits.val ∧
      ∀ index < camera.count.val, (camera.branches.val[index]!).original_weight.val ≠ 0 →
        (camera.branches.val[index]!).time_q32.val = elapsed.val := by
  simp only [camera_instant, free_surface.camera.AdmittedAffineCamera.impl.omitted_mass,
    bind_tc_ok, bne_iff_ne] at actual
  by_cases covered : camera.omitted_mass = 0#u64
  · rw [if_neg (not_not_intro covered)] at actual
    cases decoded : elapsed_q32 duration_bits theta_bits with
    | fail error => simp [decoded] at actual
    | div => simp [decoded] at actual
    | ok returned =>
      cases returned with
      | none => simp [decoded] at actual
      | some exactTime =>
        simp only [decoded, bind_tc_ok, free_surface.camera.AdmittedAffineCamera.branch_count] at actual
        have prior : CheckedTimes camera exactTime (0#usize : Usize).val := by
          intro j impossible
          change j < 0 at impossible
          omega
        have checked := instant_loop_spec camera exactTime 0#usize prior
        have accepted : elapsed = exactTime ∧ CheckedTimes camera exactTime camera.count.val := by
          simpa only [actual, spec_ok, LoopMeaning] using checked
        exact ⟨by rw [covered]; rfl, accepted.1.symm ▸ elapsed_successful _ _ _ decoded,
          accepted.1.symm ▸ accepted.2⟩
  · simp [covered] at actual

end Navier.CameraOmissionSource.Instant
