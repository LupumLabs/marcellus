import Navier.FreeSurfaceGeometrySource.KernelBoxTotal

/-! The actual quality leaf terminates for every represented node and gradient.
Checked failures refuse normally; success authority is separately established
by QualifyLeaf.some_sound and never follows from totality alone. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.QualifyTotal

open free_surface.geometry Arithmetic TotalFlow

theorem qualify_total (query : Query) (current : search.Node) (gradient : Array Interval 2#usize) :
    ∃ returned, search.qualify query current gradient = ok returned := by
  simp only [search.qualify, Arrays.read0, Arrays.read1, Arrays.read3_0,
    Arrays.read3_1, Arrays.read3_2, lift, bind_tc_ok]
  repeat' first
  | (with_reducible exact ⟨_, rfl⟩)
  | (with_reducible apply bind_total (FixedTotal.width_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.checked_total _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.add3_total _ _ _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | (with_reducible apply bind_total (KernelBoxTotal.normals_total _)
     intro result
     cases result <;> simp only [bind_tc_ok])
  | split

#print axioms qualify_total

end Navier.FreeSurfaceGeometrySource.QualifyTotal
