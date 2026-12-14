import Navier.FreeSurfaceGeometrySource.State

/-! Source limits and successful bounded counter increments. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Limits

open free_surface.geometry

structure Sound (limits : free_surface.geometry.Limits) : Prop where
  nodes : limits.nodes.val ≤ 128
  depth : limits.depth.val ≤ 24

theorem nodes_constant : MAX_NODES = 128#u16 := by unfold MAX_NODES; rfl
theorem depth_constant : MAX_DEPTH = 24#u8 := by unfold MAX_DEPTH; rfl

theorem admitted {nodes : U16} {depth : U8} {returned : free_surface.geometry.Limits}
    (called : free_surface.geometry.Limits.new nodes depth = ok (.Ok returned)) : Sound returned := by
  simp only [free_surface.geometry.Limits.new, nodes_constant, depth_constant] at called
  by_cases tooMany : nodes > 128#u16
  · simp [tooMany] at called
  · simp only [if_neg tooMany] at called
    by_cases tooDeep : depth > 24#u8
    · simp [tooDeep] at called
    · simp only [if_neg tooDeep, Result.ok.injEq, core.result.Result.Ok.injEq] at called
      cases called
      constructor <;> scalar_tac

theorem inspected_successor {limits : free_surface.geometry.Limits} {prior returned : U16}
    (limitsSound : Sound limits) (before : prior < limits.nodes)
    (called : (prior+1#u16 : Result U16) = ok returned) :
    returned.val = prior.val+1 ∧ returned.val ≤ 128 := by
  have specification := UScalar.add_equiv prior 1#u16
  rw [called] at specification
  have value : returned.val = prior.val+1 := by simpa using specification.2.1
  have bound := limitsSound.nodes
  constructor
  · exact value
  · scalar_tac

theorem depth_successor {limits : free_surface.geometry.Limits} {prior returned : U8}
    (limitsSound : Sound limits) (before : prior < limits.depth)
    (called : (prior+1#u8 : Result U8) = ok returned) :
    returned.val = prior.val+1 ∧ returned.val ≤ 24 := by
  have specification := UScalar.add_equiv prior 1#u8
  rw [called] at specification
  have value : returned.val = prior.val+1 := by simpa using specification.2.1
  have bound := limitsSound.depth
  constructor
  · exact value
  · scalar_tac

theorem pending_successor {prior returned : Usize} (before : prior.val < 25)
    (called : (prior+1#usize : Result Usize) = ok returned) :
    returned.val = prior.val+1 ∧ returned.val ≤ 25 := by
  have specification := UScalar.add_equiv prior 1#usize
  rw [called] at specification
  have value : returned.val = prior.val+1 := by simpa using specification.2.1
  exact ⟨value, by omega⟩

#print axioms admitted
#print axioms inspected_successor
#print axioms depth_successor
#print axioms pending_successor

end Navier.FreeSurfaceGeometrySource.Limits
