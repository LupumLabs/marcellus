import Navier.FreeSurfaceResponseEvolutionSource.Funs
import Navier.FreeSurfaceResponseResidualSource.CancellationTrace
import Navier.FreeSurfaceResponseResidualSource.Readouts

/-! The actual constructor installs the same charge value and exposes only the
allowance returned by its actual arithmetic call. Cancellation and refusal
retain the budget frame inherited from the actual debit/poll operation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseEvolutionSource.Constructor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response
open free_surface.response.residual
open free_surface.response.residual.evolution

abbrev Bound := EvolutionEnergyBound
abbrev Refusal := EvolutionEnergyRefusal
abbrev Returned := core.result.Result Bound Refusal

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β)
    (returned : β) (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

theorem initial_multiplier_call (bound : Bound) :
    EvolutionEnergyBound.initial_squared_multiplier bound = ok 4#u32 := rfl

theorem allowance_readout_call (bound : Bound) :
    EvolutionEnergyBound.residual_allowance bound =
      ok (⟨bound.allowance,bound.denominator⟩ : residual.SquaredRatio) := rfl

theorem charge_readout_call (bound : Bound) :
    EvolutionEnergyBound.impl.charge bound = ok bound.charge := rfl

theorem successful (charge : residual.SquaredResidualCharge) (budget after : Budget) (bound : Bound)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Ok bound,after)) :
    bound.charge = charge ∧
    Budget.charge_core budget EVOLUTION_WORK_BOUND = ok (.Ok (),after) ∧
    allowance charge = ok (.Ok (bound.allowance,bound.denominator)) := by
  unfold evolution.SquaredResidualCharge.evolution_energy_bound at called
  obtain ⟨⟨status,debited⟩,charged,tail⟩ := bind_success _ _ _ called
  cases status with
  | Err failure => cases failure <;> simp at tail
  | Ok token =>
    cases token
    obtain ⟨result,arithmetic,finished⟩ := bind_success (allowance charge) _ _ tail
    cases result with
    | Err failure => simp at finished
    | Ok pair =>
      rcases pair with ⟨numerator,denominator⟩
      cases finished
      exact ⟨rfl,charged,arithmetic⟩

theorem refused (charge : residual.SquaredResidualCharge) (budget after : Budget) (failure : Refusal)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Err failure,after)) :
    (failure = .Budget ∧ Budget.charge_core budget EVOLUTION_WORK_BOUND = ok (.Err .Work,after)) ∨
    (failure = .Cancelled ∧ Budget.charge_core budget EVOLUTION_WORK_BOUND = ok (.Err .Cancelled,after)) ∨
    (failure = .Capacity ∧ Budget.charge_core budget EVOLUTION_WORK_BOUND = ok (.Ok (),after) ∧
      allowance charge = ok (.Err ())) := by
  unfold evolution.SquaredResidualCharge.evolution_energy_bound at called
  obtain ⟨⟨status,debited⟩,charged,tail⟩ := bind_success _ _ _ called
  cases status with
  | Err reason =>
    cases reason with
    | Work => cases tail; exact Or.inl ⟨rfl,charged⟩
    | Cancelled => cases tail; exact Or.inr (Or.inl ⟨rfl,charged⟩)
  | Ok token =>
    cases token
    obtain ⟨result,arithmetic,finished⟩ := bind_success (allowance charge) _ _ tail
    cases result with
    | Ok pair => rcases pair with ⟨_,_⟩; simp at finished
    | Err reason =>
      cases reason
      cases finished
      exact Or.inr (Or.inr ⟨rfl,charged,arithmetic⟩)

theorem returned_charge_call (charge : residual.SquaredResidualCharge) (budget after : Budget)
    (returned : Returned)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (returned,after)) :
    ∃ status, Budget.charge_core budget EVOLUTION_WORK_BOUND = ok (status,after) := by
  unfold evolution.SquaredResidualCharge.evolution_energy_bound at called
  obtain ⟨⟨status,debited⟩,charged,tail⟩ := bind_success _ _ _ called
  cases status with
  | Err failure =>
    cases failure <;> cases tail <;> exact ⟨_,charged⟩
  | Ok token =>
    cases token
    obtain ⟨result,_,finished⟩ := bind_success (allowance charge) _ _ tail
    cases result with
    | Err failure => cases finished; exact ⟨_,charged⟩
    | Ok pair => rcases pair with ⟨_,_⟩; cases finished; exact ⟨_,charged⟩

theorem returned_budget_frame (charge : residual.SquaredResidualCharge) (budget after : Budget)
    (returned : Returned)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (returned,after)) :
    after.cancellation = budget.cancellation ∧ after.remaining.val ≤ budget.remaining.val := by
  obtain ⟨status,charged⟩ := returned_charge_call charge budget after returned called
  obtain ⟨events,trace⟩ := Navier.FreeSurfaceResponseResidualSource.CancellationTrace.charge_trace
    budget EVOLUTION_WORK_BOUND status after charged
  exact Navier.FreeSurfaceResponseResidualSource.CancellationTrace.charge_frame
    budget EVOLUTION_WORK_BOUND events status after trace

end Navier.FreeSurfaceResponseEvolutionSource.Constructor
