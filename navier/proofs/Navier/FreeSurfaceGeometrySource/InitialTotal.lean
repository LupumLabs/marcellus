import Navier.FreeSurfaceGeometrySource.KernelBoxTotal

/-! Every actual initial height-window call returns a typed result. This does
not turn a refused window into a miss: Initial.initial_sound separately
establishes the meaning of successful output using admitted query facts. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.InitialTotal

open free_surface.geometry Arithmetic TotalFlow

theorem minimum_total (first second : I128) :
    ∃ returned, core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second = ok returned := by
  obtain ⟨returned, called, _⟩ := minimum_value first second
  exact ⟨returned, called⟩

theorem initial_total (query : Query) : ∃ returned, search.initial query = ok returned := by
  simp only [search.initial, Arrays.read3_2, fixed.Enclosure.point, bind_tc_ok,
    search.EMPTY, fixed.Enclosure.ZERO, lift]
  repeat' first
  | (with_reducible exact ⟨_, rfl⟩)
  | (with_reducible apply bind_total (IntervalTotal.mul_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.add_total _ _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.neg_total _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.checked_total _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (IntervalTotal.div_positive_total _ _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (minimum_total _ _)
     intro returned)
  | (with_reducible apply bind_total (FixedTotal.maximum_total _ _)
     intro returned)
  | split

#print axioms initial_total

end Navier.FreeSurfaceGeometrySource.InitialTotal
