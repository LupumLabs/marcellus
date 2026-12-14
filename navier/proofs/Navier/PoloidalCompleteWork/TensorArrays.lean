import Navier.PoloidalCompleteWork.TensorScalars

/-! Fixed-array updates and the actual zero coefficient tensors. These facts
connect the emitted mutable-array operations to coordinate values. -/
namespace Navier.PoloidalCompleteWork.TensorArrays
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem get_set {α : Type} {n : Std.Usize} (a : Array α n) (index : Std.Usize)
    (replacement : α) (i : Fin n.val) :
    arrayGet (a.set index replacement) i=
      if i.val=index.val then replacement else arrayGet a i := by
  simp [arrayGet,Array.set_val_eq,List.get_eq_getElem,List.getElem_set,eq_comm]

theorem get_repeat {α : Type} (n : Std.Usize) (value : α) (i : Fin n.val) :
    arrayGet (Array.repeat n value) i=value := by
  simp [arrayGet,Array.repeat]

theorem index_mut {α : Type} {n : Std.Usize} (a : Array α n) (index : Std.Usize)
    (inside : index.val < n.val) :
    Array.index_mut_usize a index=ok (arrayGet a ⟨index.val,inside⟩,a.set index) := by
  rw [Array.index_mut_usize,Input.array_index a index inside,bind_tc_ok]

theorem update {α : Type} {n : Std.Usize} (a : Array α n) (index : Std.Usize)
    (inside : index.val < n.val) (replacement : α) :
    Array.update a index replacement=ok (a.set index replacement) := by
  obtain ⟨out,called,same⟩ := spec_imp_exists (Array.update_spec a index replacement (by simpa using inside))
  simpa only [same] using called

theorem signed_zero_value : signedValue free_surface.complete_work.arithmetic.Signed.ZERO=0 := by
  rw [Arithmetic.signed_zero_eq]
  unfold NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.ZERO
  change (natValue (NavierArithmeticSource.reference.Register.ZERO 64#usize):ℤ)=0
  exact congrArg (fun n : ℕ => (n:ℤ)) Navier.FreeSurface.ResidualArithmetic.zero_value

def profilesZero : Profiles :=
  ⟨Array.repeat 3#usize (Array.repeat 3#usize
    (Array.repeat 5#usize free_surface.complete_work.arithmetic.Signed.ZERO))⟩
def tensorZero : Tensor :=
  ⟨Array.repeat 3#usize (Array.repeat 7#usize free_surface.complete_work.arithmetic.Signed.ZERO)⟩

theorem profiles_zero_call :
    free_surface.complete_work.poloidal.tensor.AccelerationProfiles.zero=ok profilesZero := by
  unfold free_surface.complete_work.poloidal.tensor.AccelerationProfiles.zero profilesZero
    free_surface.complete_work.arithmetic.Signed.ZERO reference.Register.ZERO
  rfl
theorem tensor_zero_call :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.zero=ok tensorZero := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.zero tensorZero
    free_surface.complete_work.arithmetic.Signed.ZERO reference.Register.ZERO
  rfl

theorem profiles_zero_value : profilesValue profilesZero=0 := by
  funext c t n
  simp [profilesValue,profileArrayValue,profilesZero,get_repeat,signed_zero_value]
theorem tensor_zero_value : tensorValue tensorZero=0 := by
  funext t n
  simp [tensorValue,tensorZero,get_repeat,signed_zero_value]

/-- General continuation form of the emitted `?`, including mutable returns. -/
theorem branch_spec {α β : Type} (first : Result (core.result.Result α Refusal))
    (next : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Refusal) α → Result β)
    (P : α → Prop) (Q : Post β)
    (first_post : first ⦃ reply => ReplyMeaning P reply ⦄)
    (refuses : ∀ error,next (.Break (.Err error)) ⦃ Q ⦄)
    (continues : ∀ value,P value → next (.Continue value) ⦃ Q ⦄) :
    (do let reply ← first
        let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
        next branch) ⦃ Q ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists first_post
  rw [called,bind_tc_ok]
  cases reply with
  | Ok value =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] using continues value meaning
  | Err error =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] using refuses error

theorem mut_spec {State β : Type} (first : Result ((core.result.Result Unit Refusal)×State))
    (next : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Refusal) Unit →
      State → Result β) (P : State → Prop) (Q : Post β)
    (first_post : first ⦃ out => ReplyMeaning (fun _ => P out.2) out.1 ⦄)
    (refuses : ∀ error state,next (.Break (.Err error)) state ⦃ Q ⦄)
    (continues : ∀ state,P state → next (.Continue ()) state ⦃ Q ⦄) :
    (do let (reply,state) ← first
        let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
        next branch state) ⦃ Q ⦄ := by
  obtain ⟨⟨reply,state⟩,called,meaning⟩ := spec_imp_exists first_post
  rw [called,bind_tc_ok]
  cases reply with
  | Ok value =>
    cases value
    change next (.Continue ()) state ⦃ Q ⦄
    exact continues state meaning
  | Err error =>
    change next (.Break (.Err error)) state ⦃ Q ⦄
    exact refuses error state

end
end Navier.PoloidalCompleteWork.TensorArrays
