import Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic

/-! The emitted power loop multiplies actual fixed registers. Its successful
returns carry the exact natural power; capacity refusal carries no value. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Powers

open Navier.FreeSurfaceResponseResidualSource
open SharedArithmetic
open free_surface.response.surface_normal
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem power_loop_spec (value : reference.Register 4#usize) (count : Usize)
    (initial : reference.Register 160#usize) (start : Usize)
    (_bounded : count.val ≤ 7) (within : start.val ≤ count.val)
    (equation : natDenote initial = natDenote value ^ start.val) :
    kernel.power_loop value count initial start ⦃ returned =>
      RegisterOps.Meaning (fun output => natDenote output = natDenote value ^ count.val) returned ⦄ := by
  unfold kernel.power_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => count.val - index.val)
    (inv := fun (result, index) => index.val ≤ count.val ∧
      natDenote result = natDenote value ^ index.val)
    (post := fun returned => RegisterOps.Meaning
      (fun output => natDenote output = natDenote value ^ count.val) returned)
    (body := fun (result, index) => kernel.power_loop.body value count result index)
    (x := (initial, start))
  · rintro ⟨result, index⟩ ⟨inside, exact_result⟩
    dsimp only
    by_cases active : index.val < count.val
    · have active' : index < count := by scalar_tac
      obtain ⟨returned, called, exact_product⟩ := spec_imp_exists
        (multiply_spec 160#usize result value)
      simp only [kernel.power_loop.body, if_pos active', called, bind_tc_ok]
      cases returned with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          spec_ok, RegisterOps.Meaning]
      | Ok product =>
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val + 1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          advanced, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        change natDenote product = natDenote result * natDenote value at exact_product
        rw [exact_product, exact_result, next_count, pow_succ]
    · have inactive : ¬ index < count := by scalar_tac
      have last : index.val = count.val := by omega
      simp only [kernel.power_loop.body, if_neg inactive, spec_ok, RegisterOps.Meaning]
      simpa only [last] using exact_result
  · exact ⟨within, equation⟩

theorem power_spec (value : reference.Register 4#usize) (count : Usize) :
    kernel.power value count ⦃ returned => RegisterOps.Meaning
      (fun output => natDenote output = natDenote value ^ count.val ∧ count.val ≤ 7) returned ⦄ := by
  unfold kernel.power
  by_cases excessive : count > 7#usize
  · simp only [if_pos excessive, spec_ok, RegisterOps.Meaning]
  · have bounded : count.val ≤ 7 := by scalar_tac
    rw [if_neg excessive]
    obtain ⟨returned, called, exact_one⟩ := spec_imp_exists
      (natural_spec 160#usize 1#u64)
    rw [called, bind_tc_ok]
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        spec_ok, RegisterOps.Meaning]
    | Ok initial =>
      change natDenote initial = (1#u64 : U64).val at exact_one
      obtain ⟨returned, called, exact_power⟩ := spec_imp_exists
        (power_loop_spec value count initial 0#usize bounded (by scalar_tac)
          (by simpa only [show (0#usize : Usize).val = 0 from rfl,
            show (1#u64 : U64).val = 1 from rfl, pow_zero] using exact_one))
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, called, spec_ok]
      cases returned with
      | Err error => trivial
      | Ok output => exact ⟨exact_power, bounded⟩

theorem power_successful (value : reference.Register 4#usize) (count : Usize)
    (output : reference.Register 160#usize)
    (actual : kernel.power value count = ok (.Ok output)) :
    natDenote output = natDenote value ^ count.val ∧ count.val ≤ 7 := by
  have specification := power_spec value count
  simpa only [actual, spec_ok, RegisterOps.Meaning] using specification

end Navier.FreeSurfaceResponseSurfaceNormalSource.Powers
