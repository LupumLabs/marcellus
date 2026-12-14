import Navier.PoloidalCompleteWork.ProfileUpdates

/-! Actual ordered tensor-entry coefficient updates, including the viscous
factor before the complete tensor is squared. -/
namespace Navier.PoloidalCompleteWork.PolynomialUpdates
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def coordinate (time depth : Std.Usize) (value : ℝ) : Polynomial :=
  fun t n => if t.val=time.val ∧ n.val=depth.val then value else 0

theorem insert_spec (self : Tensor) (time depth : Std.Usize) (value : Signed)
    (ht : time.val < 3) (hn : depth.val < 7) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.insert self time depth value ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        coordinate time depth (signedValue value:ℝ)) out.1 ⦄ := by
  have tguard : ¬time≥3#usize := by scalar_tac
  have nguard : ¬depth≥7#usize := by scalar_tac
  have readt := Input.array_index self.coefficients time ht
  have readn := Input.array_index (arrayGet self.coefficients ⟨time.val,ht⟩) depth hn
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.insert
  rw [if_neg tguard,if_neg nguard,readt,bind_tc_ok,readn,bind_tc_ok]
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (Kernel.add_spec _ value .Tensor)
  rw [called,bind_tc_ok]
  cases reply with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
  | Ok replacement =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    rw [index_mut self.coefficients time ht,bind_tc_ok]
    change (do
      let updated ← Array.update (arrayGet self.coefficients ⟨time.val,ht⟩) depth replacement
      ok ((.Ok () : core.result.Result Unit Refusal),
        (⟨self.coefficients.set time updated⟩:Tensor))) ⦃ _ ⦄
    rw [update (arrayGet self.coefficients ⟨time.val,ht⟩) depth hn replacement,bind_tc_ok]
    simp only [spec_ok,ReplyMeaning]
    funext t n
    by_cases same_t : t.val=time.val
    · have t_eq : t=(⟨time.val,ht⟩:Fin 3) := Fin.ext same_t
      subst t
      by_cases same_n : n.val=depth.val
      · have n_eq : n=(⟨depth.val,hn⟩:Fin 7) := Fin.ext same_n
        subst n
        simp only [tensorValue,get_set,↓reduceIte,Pi.add_apply,coordinate,and_self]
        have cast := congrArg (fun z : ℤ => (z:ℝ)) meaning.2
        simpa [tensorValue] using cast
      · simp [tensorValue,get_set,coordinate,same_n]
    · simp [tensorValue,get_set,coordinate,same_t]

theorem insert_viscous_spec (self : Tensor) (time depth : Std.Usize) (value : Signed)
    (coefficient : Std.I64) (scales : Scales) (ht : time.val < 3) (hn : depth.val < 7)
    (not_minimum : coefficient≠IScalar.min .I64) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.insert_viscous
      self time depth value coefficient scales ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        coordinate time depth
          ((signedValue value:ℝ)*(coefficient.val:ℝ)*(natValue scales.viscous:ℝ))) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.insert_viscous
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ coefficient not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled hs
  dsimp only
  rw [←bind_assoc_eq]
  refine branch_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Tensor)
    (by intro error; change True; trivial) ?_
  intro viscous hv
  have value_real : (signedValue viscous:ℝ)=
      (signedValue value:ℝ)*(coefficient.val:ℝ)*(natValue scales.viscous:ℝ) := by
    rw [hv.2,hs.2]
    push_cast
    rfl
  apply spec_mono (insert_spec self time depth viscous ht hn)
  intro out meaning
  rcases out with ⟨reply,current⟩
  cases reply with
  | Err error => trivial
  | Ok returned =>
    change tensorValue current=tensorValue self+coordinate time depth (signedValue viscous:ℝ) at meaning
    simpa only [ReplyMeaning,value_real] using meaning

end
end Navier.PoloidalCompleteWork.PolynomialUpdates
