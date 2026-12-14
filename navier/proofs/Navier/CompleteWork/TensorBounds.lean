import Navier.CompleteWork.TensorLeaves

/-! Sufficient finite capacity bounds for the exact tensor updates. These
bounds do not alter runtime admission and retain signed additions verbatim. -/
namespace Navier.CompleteWork.TensorBounds

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
noncomputable section

theorem continue_ok (state : free_surface.complete_work.TensorPolynomial)
    (continuation : free_surface.complete_work.TensorPolynomial →
      Result (core.result.Result Unit free_surface.complete_work.Refusal ×
        free_surface.complete_work.TensorPolynomial)) :
    (do
      let (reply,current) ← (ok (core.result.Result.Ok (),state) :
        Result (core.result.Result Unit free_surface.complete_work.Refusal ×
          free_surface.complete_work.TensorPolynomial))
      let control ← core.result.Result.Insts.CoreOpsTry.branch reply
      match control with
      | core.ops.control_flow.ControlFlow.Continue _ => continuation current
      | core.ops.control_flow.ControlFlow.Break residual => do
        let reply ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame free_surface.complete_work.Refusal) residual
        ok (reply,current))=continuation state := by
  rfl

theorem continue_ok_polynomial (state : free_surface.complete_work.TensorPolynomial)
    (continuation : free_surface.complete_work.TensorPolynomial →
      Result (core.result.Result free_surface.complete_work.TensorPolynomial free_surface.complete_work.Refusal)) :
    (do
      let (reply,current) ← (ok (core.result.Result.Ok (),state) :
        Result (core.result.Result Unit free_surface.complete_work.Refusal ×
          free_surface.complete_work.TensorPolynomial))
      let control ← core.result.Result.Insts.CoreOpsTry.branch reply
      match control with
      | core.ops.control_flow.ControlFlow.Continue _ => continuation current
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          free_surface.complete_work.TensorPolynomial
          (core.convert.FromSame free_surface.complete_work.Refusal) residual)=continuation state := by
  rfl

def Bounded (p : FreeSurfaceTriadScaling.Polynomial) (bound : ℕ) : Prop :=
  ∀ time depth,(p time depth).natAbs≤bound

theorem inserted_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (time : Fin 3) (depth : Fin 5) (value : ℤ) (before increment : ℕ)
    (bounded : Bounded p before) (small : value.natAbs ≤ increment) :
    Bounded (TensorLeaves.inserted p time depth value) (before+increment) := by
  intro t d
  by_cases written : t=time ∧ d=depth
  · simp only [TensorLeaves.inserted,if_pos written]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (bounded t d) small)
  · simp only [TensorLeaves.inserted,if_neg written]
    exact le_trans (bounded t d) (Nat.le_add_right _ _)

theorem insert_encoded_of_bound (p : FreeSurfaceTriadScaling.Polynomial)
    (time : Fin 3) (depth : Fin 5) (value : ℤ) (before increment : ℕ)
    (bounded : Bounded p before) (small : value.natAbs ≤ increment)
    (capacity : before+increment<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.TensorPolynomial.insert (MomentLeaves.encodePolynomial p)
      (ModeLeaves.wordOfFin 3#usize time) (ModeLeaves.wordOfFin 5#usize depth)
      (encodeSigned value)=
      ok (.Ok (),MomentLeaves.encodePolynomial (TensorLeaves.inserted p time depth value)) := by
  apply TensorLeaves.insert_encoded
  · exact lt_of_le_of_lt (bounded time depth) (by omega)
  · exact lt_of_le_of_lt small (by omega)
  · exact lt_of_le_of_lt
      (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (bounded time depth) small)) capacity

theorem inserted_other_time (p : FreeSurfaceTriadScaling.Polynomial)
    (time other : Fin 3) (depth : Fin 5) (value : ℤ) (different : other≠time) :
    TensorLeaves.inserted p time depth value other=p other := by
  funext d
  have outside : ¬(other=time ∧ d=depth) := fun same => different same.1
  simp only [TensorLeaves.inserted,if_neg outside]

theorem inserted_other_depth (p : FreeSurfaceTriadScaling.Polynomial)
    (time : Fin 3) (depth other : Fin 5) (value : ℤ) (different : other≠depth) :
    TensorLeaves.inserted p time depth value time other=p time other := by
  simp only [TensorLeaves.inserted,eq_self,true_and,if_neg different]

theorem amplitude_natAbs_le (a : Fin 3 → ℤ) (bound : ℕ)
    (bounded : ∀ i,(a i).natAbs≤bound) (mode : Fin 6) (component : Fin 3) :
    (FreeSurfaceTriadScaling.amplitude a mode component).natAbs≤2*bound := by
  have h0 := bounded 0
  have h1 := bounded 1
  have h2 := bounded 2
  fin_cases mode <;> fin_cases component <;>
    simp [FreeSurfaceTriadScaling.amplitude,Int.natAbs_mul]
  all_goals omega

end
end Navier.CompleteWork.TensorBounds
