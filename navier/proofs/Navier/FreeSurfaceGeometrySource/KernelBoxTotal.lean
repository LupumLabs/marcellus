import Navier.FreeSurfaceGeometrySource.KernelRateTotal

/-! Typed return of the actual Taylor widening and normal enclosure. These
theorems assert neither an ordered input box nor normal quality; each numerical
acceptance theorem keeps those additional premises visible. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.KernelBoxTotal

open free_surface.geometry Arithmetic TotalFlow

-- This tactic only composes already proved typed-return leaves. Reducible
-- unification prevents trying another leaf by unfolding a numerical body.
macro "geometry_box_leaves" : tactic => `(tactic|
  repeat' first
  | (with_reducible exact ⟨_, rfl⟩)
  | (with_reducible apply bind_total (FixedTotal.checked_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalTotal.mul_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalTotal.magnitude_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok, fixed.Enclosure.point])
  | (with_reducible apply bind_total (IntervalTotal.square_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.ceil_div_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalSimpleTotal.expand_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.add_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.neg_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalTotal.div_positive_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalSimpleTotal.sqrt_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok]))

theorem over_interval_total (point : kernel.Point) (radius : I128) (rates : kernel.Rates) :
    ∃ returned, kernel.over_interval point radius rates = ok returned := by
  simp only [kernel.over_interval, fixed.Enclosure.point, Arrays.read0, Arrays.read1,
    lift, bind_tc_ok]
  geometry_box_leaves

theorem normals_total (gradient : Array Interval 2#usize) :
    ∃ returned, kernel.normals gradient = ok returned := by
  simp only [kernel.normals, fixed.Enclosure.ONE, Products.scale_call, fixed.Enclosure.point,
    Arrays.read0, Arrays.read1, bind_tc_ok]
  geometry_box_leaves

#print axioms over_interval_total
#print axioms normals_total

end Navier.FreeSurfaceGeometrySource.KernelBoxTotal
