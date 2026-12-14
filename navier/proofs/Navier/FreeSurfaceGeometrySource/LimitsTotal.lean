import Navier.FreeSurfaceGeometrySource.Limits

/-! Both existing public limit constructors return typed values. The default
entry point below is genuinely emitted by this capture, not a hand-written
replacement for its native implementation. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.LimitsTotal

open free_surface.geometry

theorem new_total (nodes : U16) (depth : U8) :
    ∃ returned, free_surface.geometry.Limits.new nodes depth = ok returned := by
  unfold free_surface.geometry.Limits.new
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem default_total : ∃ returned,
    free_surface.geometry.Limits.Insts.CoreDefaultDefault.default = ok returned ∧ Limits.Sound returned := by
  refine ⟨{ nodes := 128#u16, depth := 24#u8 }, ?_, ?_⟩
  · simp only [free_surface.geometry.Limits.Insts.CoreDefaultDefault.default,
      Limits.nodes_constant, Limits.depth_constant]
  · constructor <;> decide

#print axioms new_total
#print axioms default_total

end Navier.FreeSurfaceGeometrySource.LimitsTotal
