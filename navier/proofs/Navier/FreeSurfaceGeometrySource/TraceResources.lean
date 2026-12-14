import Navier.FreeSurfaceGeometrySource.Trace
import Navier.FreeSurfaceGeometrySource.AdvanceAccounting

/-! Resources over traces of actual transition equations and independent Bool
observations. This is a pure transition statement; a native run must separately
realize its observed calls. No immutable-atomic model is asserted. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.TraceResources

open free_surface.geometry Arithmetic SearchMeaning State

theorem continued_before {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state next : search.Search} {meter after : Meter} {observed : Bool}
    (called : search.advance query limits rates state meter observed = ok (.Ok none, next, after)) :
    ¬state.inspected >= limits.nodes := by
  intro exhausted
  simp [search.advance, exhausted, search.unresolved] at called

theorem active_remaining (state : search.Search) (limits : free_surface.geometry.Limits) :
    AdvanceAccounting.active state limits ≤ limits.nodes.val-state.inspected.val := by
  unfold AdvanceAccounting.active
  split <;> scalar_tac

theorem resources {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state finalState : search.Search} {meter finalMeter : Meter} {observations : List Bool} {outcome : Outcome}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (calls : Trace.Calls query limits rates state meter observations outcome finalState finalMeter)
    (invariant : Invariant query state) :
    ∃ spent : Nat, spent ≤ limits.nodes.val-state.inspected.val ∧
      Accounting.Bound meter finalMeter (4*spent) spent (3*spent) (9*spent) ∧
      observations.length ≤ spent+1 := by
  induction calls with
  | published called =>
    have bound := (AdvanceAccounting.bound_and_progress invariant limitsSound called).1
    refine ⟨AdvanceAccounting.active _ limits, active_remaining _ limits, bound, ?_⟩
    simp only [List.length_singleton]
    omega
  | refused called =>
    have bound := (AdvanceAccounting.bound_and_progress invariant limitsSound called).1
    refine ⟨AdvanceAccounting.active _ limits, active_remaining _ limits, bound, ?_⟩
    simp only [List.length_singleton]
    omega
  | @continued state next finalState meter after finalMeter observed observations outcome called tail induction =>
    have nextInvariant := Advance.advance_sound facts invariant limitsSound ratesSound called
    obtain ⟨spent, remaining, tailBound, length⟩ := induction nextInvariant
    have before := continued_before called
    have action := AdvanceAccounting.bound_and_progress invariant limitsSound called
    have progress := action.2 rfl
    have active : AdvanceAccounting.active state limits = 1 := by
      simp only [AdvanceAccounting.active, if_neg before]
    have nodeBound := action.1
    rw [active] at nodeBound
    refine ⟨1+spent, ?_, ?_, ?_⟩
    · scalar_tac
    · have combined := Accounting.transitive nodeBound tailBound
      convert combined using 1 <;> omega
    · simp only [List.length_cons]
      omega

theorem ceilings {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state finalState : search.Search} {meter finalMeter : Meter} {observations : List Bool} {outcome : Outcome}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (calls : Trace.Calls query limits rates state meter observations outcome finalState finalMeter)
    (invariant : Invariant query state) :
    Accounting.Bound meter finalMeter 512 128 384 1152 ∧ observations.length ≤ 129 := by
  obtain ⟨spent, remaining, bound, length⟩ := resources facts limitsSound ratesSound calls invariant
  have nodes := limitsSound.nodes
  have spentBound : spent ≤ 128 := by omega
  exact ⟨Accounting.weaken bound (by omega) spentBound (by omega) (by omega), by omega⟩

#print axioms continued_before
#print axioms resources
#print axioms ceilings

end Navier.FreeSurfaceGeometrySource.TraceResources
