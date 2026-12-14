import Navier.FreeSurfaceResponseDetailBoundSource.Powers
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Actual monomial register construction at the captured depth chart. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Monomials

open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic
open free_surface.response.observation_bound
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local instance : NeZero (8#usize).val := ⟨by decide⟩

def Outcome {T : Type} (meaning : T → Prop) : core.result.Result T Capacity → Prop
  | .Ok output => meaning output
  | .Err _ => True

def Meaning (inputs : kernel.Inputs) (output : Array (reference.Register 160#usize) 9#usize) : Prop :=
  ∀ p : Fin 9, natDenote (entry output p) =
    natDenote (entry inputs.values 6) ^ p.val * natDenote (entry inputs.values 7) ^ (8 - p.val)

theorem loop_spec (inputs : kernel.Inputs) (values : Array (reference.Register 160#usize) 9#usize)
    (start : Usize) (bounded : start.val ≤ 9)
    (earlier : ∀ p : Fin 9, p.val < start.val → natDenote (entry values p) =
      natDenote (entry inputs.values 6) ^ p.val * natDenote (entry inputs.values 7) ^ (8 - p.val)) :
    kernel.monomials_loop inputs values start ⦃ returned => Outcome (Meaning inputs) returned ⦄ := by
  unfold kernel.monomials_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 9 - index.val)
    (inv := fun (values, index) => index.val ≤ 9 ∧ ∀ p : Fin 9, p.val < index.val →
      natDenote (entry values p) = natDenote (entry inputs.values 6) ^ p.val *
        natDenote (entry inputs.values 7) ^ (8 - p.val))
    (post := fun returned => Outcome (Meaning inputs) returned)
    (body := fun (values,index) => kernel.monomials_loop.body inputs values index)
    (x := (values,start))
  · rintro ⟨values,index⟩ ⟨bounded,earlier⟩
    dsimp only
    by_cases active : index.val < 9
    · have active' : index < 9#usize := by scalar_tac
      obtain ⟨z, z_call, z_value⟩ := spec_imp_exists (Powers.power_spec (entry inputs.values 6) index)
      simp only [kernel.monomials_loop.body, if_pos active']
      erw [entry_call inputs.values 6#usize (by decide), bind_tc_ok, z_call, bind_tc_ok]
      cases z with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          spec_ok, Outcome]
      | Ok z =>
        change natDenote z = natDenote (entry inputs.values 6) ^ index.val ∧ _ at z_value
        obtain ⟨remaining, subtracted, remaining_spec⟩ := spec_imp_exists
          (Usize.sub_spec (x := 8#usize) (y := index) (by scalar_tac))
        have remaining_value : remaining.val = 8 - index.val := by scalar_tac
        obtain ⟨s, s_call, s_value⟩ := spec_imp_exists (Powers.power_spec (entry inputs.values 7) remaining)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        erw [entry_call inputs.values 7#usize (by decide), bind_tc_ok, subtracted, bind_tc_ok, s_call, bind_tc_ok]
        cases s with
        | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            spec_ok, Outcome]
        | Ok s =>
          change natDenote s = natDenote (entry inputs.values 7) ^ remaining.val ∧ _ at s_value
          obtain ⟨product, multiplied, product_value⟩ := spec_imp_exists (multiply_spec 160#usize z s)
          simp only [bind_tc_ok, multiplied]
          cases product with
          | Err error =>
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              spec_ok, Outcome]
          | Ok product =>
            change natDenote product = natDenote z * natDenote s at product_value
            obtain ⟨next, advanced, next_spec⟩ := spec_imp_exists
              (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
            have next_value : next.val = index.val + 1 := by scalar_tac
            simp only [bind_tc_ok]
            erw [update_call values index (by scalar_tac) product, bind_tc_ok, advanced, spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro p inside
            rw [entry_set]
            by_cases same : p.val = index.val
            · rw [if_pos same, product_value, z_value.1, s_value.1, remaining_value, same]
            · rw [if_neg same]
              exact earlier p (by omega)
    · have inactive : ¬ index < 9#usize := by scalar_tac
      have last : index.val = 9 := by omega
      simp only [kernel.monomials_loop.body, if_neg inactive, spec_ok, Outcome]
      intro p
      exact earlier p (by omega)
  · exact ⟨bounded,earlier⟩

theorem spec (inputs : kernel.Inputs) : kernel.monomials inputs ⦃ returned =>
    Outcome (Meaning inputs) returned ⦄ := by
  unfold kernel.monomials
  apply loop_spec inputs _ 0#usize (by scalar_tac)
  intro p impossible
  have : p.val < 0 := impossible
  omega

theorem successful (inputs : kernel.Inputs) (output : Array (reference.Register 160#usize) 9#usize)
    (actual : kernel.monomials inputs = ok (.Ok output)) : Meaning inputs output := by
  have meaning := spec inputs
  simpa only [actual,spec_ok,Outcome] using meaning

end Navier.FreeSurfaceResponseDetailBoundSource.Monomials
