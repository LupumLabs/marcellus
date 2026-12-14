-- Selected emitted assembly bodies with named external suppliers.
import Navier.XPatchCallerCapture.Traversal
import Navier.XPatchNormalSampleCapture.Types
import Navier.XPatchReductionSource.Funs
import Navier.Source.PublicFuns
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

namespace NavierXPatchCallerAssemblyCapture

abbrev F64 := NavierSource.F64

abbrev cartesian.grid3.layout.Layout3 := NavierGrid3Source.cartesian.grid3.layout.Layout3

abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3

abbrev cartesian.grid3.Grid3 := NavierRadauEndpointLimitCapture.cartesian.grid3.Grid3

abbrev cartesian.stokes3.StokesFrame3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesFrame3

abbrev cartesian.stokes3.FaceVelocity3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceVelocity3

abbrev cartesian.stokes3.PeriodicStokes3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.PeriodicStokes3

abbrev cartesian.stokes3.Stokes3Budget := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget

abbrev cartesian.stokes3.stress.StaggeredStress3 := NavierXPatchCallerCapture.cartesian.stokes3.stress.StaggeredStress3

abbrev cartesian.stokes3.stress.patch.RationalTurn3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.RationalTurn3

abbrev cartesian.stokes3.stress.patch.TurnSpan3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.TurnSpan3

abbrev cartesian.stokes3.stress.patch.PatchOrientation3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3

abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3

abbrev cartesian.stokes3.stress.patch.arithmetic.Integer := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.arithmetic.Integer

abbrev cartesian.stokes3.stress.patch.weights.PatchWeight3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.weights.PatchWeight3

abbrev cartesian.stokes3.stress.patch.reduction.PreparedPatch := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.reduction.PreparedPatch

abbrev cartesian.stokes3.stress.patch.PatchTraction3Component := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchTraction3Component

abbrev cartesian.stokes3.stress.patch.PatchTraction3Error := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchTraction3Error

abbrev cartesian.stokes3.stress.patch.PatchTraction3Cost := NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.PatchTraction3Cost

abbrev cartesian.stokes3.stress.patch.PatchTraction3 := NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.PatchTraction3

abbrev cartesian.stokes3.Stokes3Error := NavierXPatchCallerCapture.cartesian.stokes3.Stokes3Error

abbrev cartesian.stokes3.stress.Stress3Error := NavierXPatchCallerCapture.cartesian.stokes3.stress.Stress3Error

abbrev core.result.Result.map_err := @NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge

abbrev cartesian.stokes3.stress.StaggeredStress3.impl.frame := NavierXPatchCallerCapture.cartesian.stokes3.stress.StaggeredStress3.impl.frame

abbrev cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error := NavierXPatchCallerCapture.cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error

abbrev cartesian.stokes3.stress.patch.reduction.PreparedPatch.evaluate := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.reduction.PreparedPatch.evaluate

abbrev cartesian.stokes3.stress.patch.prepare_cells := NavierXPatchCallerCapture.cartesian.stokes3.stress.patch.prepare_cells

namespace cartesian.grid3.Axis3
export NavierGrid3Source.cartesian.grid3.Axis3 (X Y Z)
end cartesian.grid3.Axis3

namespace cartesian.stokes3.stress.patch.PatchTraction3Error
export NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.PatchTraction3Error (Allocation Stokes)
end cartesian.stokes3.stress.patch.PatchTraction3Error

/-- The unchanged native accessor takes no cancellation observation. -/
def cartesian.stokes3.Stokes3Budget.remaining (budget : cartesian.stokes3.Stokes3Budget) : Result U64 :=
  ok (NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.remaining budget)

/-- [navier::cartesian::stokes3::stress::patch::weights::WeightWork]
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 78:0-82:1 -/
structure cartesian.stokes3.stress.patch.weights.WeightWork where
  budget : cartesian.stokes3.Stokes3Budget
  modes : Std.U64
  calls : Std.U64

/-- [navier::cartesian::stokes3::stress::patch::PatchTraction3Limits]
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 48:0-54:1
    Visibility: public -/
structure cartesian.stokes3.stress.patch.PatchTraction3Limits where
  workspace_bytes : Std.Usize
  mode_terms : Std.U64
  phase_evaluations : Std.U64

/-- [navier::cartesian::stokes3::stress::patch::allocate::closure]
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 181:17-181:52 -/
@[reducible]
def cartesian.stokes3.stress.patch.allocate.closure (T : Type) := Unit

abbrev WeightWork := cartesian.stokes3.stress.patch.weights.WeightWork
abbrev WeightEffect := Result (core.result.Result cartesian.stokes3.stress.patch.weights.PatchWeight3
  cartesian.stokes3.stress.patch.PatchTraction3Error × WeightWork × (WeightWork → WeightWork))
abbrev PointCall := Usize → Usize → U8 → cartesian.stokes3.stress.patch.RationalTurn3 → WeightWork → WeightEffect
abbrev IntegralCall := Usize → Usize → U8 → cartesian.stokes3.stress.patch.RationalTurn3 → cartesian.stokes3.stress.patch.TurnSpan3 → WeightWork → WeightEffect
abbrev PlanCall := Array Usize 3#usize → Usize → cartesian.stokes3.stress.patch.PeriodicPatch3 →
  cartesian.stokes3.stress.patch.PatchTraction3Limits → Result (core.result.Result (Usize × U64 × U64 × U64) cartesian.stokes3.stress.patch.PatchTraction3Error)

section
variable [NavierSource.ProgramOperations]

abbrev alloc.vec.Vec.try_reserve_exact {T : Type} := NavierSource.alloc.vec.Vec.try_reserve_exact (T := T)

/-- [navier::cartesian::grid3::layout::{navier::cartesian::grid3::layout::Layout3}::shape]:
    Source: 'src/cartesian/grid3/layout.rs', lines 41:4-43:5 -/
def cartesian.grid3.layout.Layout3.impl.shape
  (self : cartesian.grid3.layout.Layout3) :
  Result (Array Std.Usize 3#usize)
  := do
  ok self.shape

/-- [navier::cartesian::grid3::layout::{navier::cartesian::grid3::layout::Layout3}::cells]:
    Source: 'src/cartesian/grid3/layout.rs', lines 45:4-47:5 -/
def cartesian.grid3.layout.Layout3.impl.cells
  (self : cartesian.grid3.layout.Layout3) : Result Std.Usize := do
  ok self.cells

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Axis3}::index]:
    Source: 'src/cartesian/grid3.rs', lines 21:4-27:5
    Visibility: public -/
def cartesian.grid3.Axis3.index
  (self : cartesian.grid3.Axis3) : Result Std.Usize := do
  match self with
  | cartesian.grid3.Axis3.X => ok 0#usize
  | cartesian.grid3.Axis3.Y => ok 1#usize
  | cartesian.grid3.Axis3.Z => ok 2#usize

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::shape]:
    Source: 'src/cartesian/grid3.rs', lines 131:4-133:5
    Visibility: public -/
def cartesian.grid3.Grid3.shape
  (self : cartesian.grid3.Grid3) : Result (Array Std.Usize 3#usize) := do
  cartesian.grid3.layout.Layout3.impl.shape self.layout

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::lengths]:
    Source: 'src/cartesian/grid3.rs', lines 136:4-138:5
    Visibility: public -/
def cartesian.grid3.Grid3.impl.lengths
  (self : cartesian.grid3.Grid3) : Result (Array F64 3#usize) := do
  ok self.lengths

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::cells]:
    Source: 'src/cartesian/grid3.rs', lines 144:4-146:5
    Visibility: public -/
def cartesian.grid3.Grid3.cells
  (self : cartesian.grid3.Grid3) : Result Std.Usize := do
  cartesian.grid3.layout.Layout3.impl.cells self.layout

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::PeriodicPatch3}::tangents]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 94:4-97:5 -/
def cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.tangents
  (self : cartesian.stokes3.stress.patch.PeriodicPatch3) :
  Result (Array Std.Usize 2#usize)
  := do
  let a ← cartesian.grid3.Axis3.index self.axis
  let i ← a + 1#usize
  let i1 ← i % 3#usize
  let i2 ← a + 2#usize
  let i3 ← i2 % 3#usize
  ok (Array.make 2#usize [ i1, i3 ])

/-- [navier::cartesian::stokes3::stress::patch::allocate::{impl core::ops::function::FnOnce<(alloc::collections::TryReserveError,), navier::cartesian::stokes3::stress::patch::PatchTraction3Error> for navier::cartesian::stokes3::stress::patch::allocate::closure<T>}::call_once]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 181:17-181:52 -/
def
  cartesian.stokes3.stress.patch.allocate.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorPatchTraction3Error.call_once
  {T : Type} (c : cartesian.stokes3.stress.patch.allocate.closure T)
  (tupled_args : alloc.collections.TryReserveError) :
  Result cartesian.stokes3.stress.patch.PatchTraction3Error
  := do
  ok cartesian.stokes3.stress.patch.PatchTraction3Error.Allocation

/-- Trait implementation: [navier::cartesian::stokes3::stress::patch::allocate::{impl core::ops::function::FnOnce<(alloc::collections::TryReserveError,), navier::cartesian::stokes3::stress::patch::PatchTraction3Error> for navier::cartesian::stokes3::stress::patch::allocate::closure<T>}]
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 181:17-181:52 -/
@[reducible]
def
  cartesian.stokes3.stress.patch.allocate.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorPatchTraction3Error
  (T : Type) : core.ops.function.FnOnce
  (cartesian.stokes3.stress.patch.allocate.closure T)
  alloc.collections.TryReserveError
  cartesian.stokes3.stress.patch.PatchTraction3Error := {
  call_once :=
    cartesian.stokes3.stress.patch.allocate.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorPatchTraction3Error.call_once
}

/-- [navier::cartesian::stokes3::stress::patch::allocate]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 177:0-183:1 -/
def cartesian.stokes3.stress.patch.allocate
  (T : Type) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec T)
    cartesian.stokes3.stress.patch.PatchTraction3Error)
  := do
  let (r, result) ←
    alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new T) count
  let r1 ←
    core.result.Result.map_err
      (cartesian.stokes3.stress.patch.allocate.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorPatchTraction3Error
      T) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok result)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec T) (core.convert.FromSame
      cartesian.stokes3.stress.patch.PatchTraction3Error) residual

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::StokesFrame3<'a>}::velocity]:
    Source: 'src/cartesian/stokes3.rs', lines 767:4-769:5
    Visibility: public -/
def cartesian.stokes3.StokesFrame3.impl.velocity
  (self : cartesian.stokes3.StokesFrame3) :
  Result cartesian.stokes3.FaceVelocity3
  := do
  ok self.velocity

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::FaceVelocity3<'a>}::operator]:
    Source: 'src/cartesian/stokes3.rs', lines 743:4-745:5
    Visibility: public -/
def cartesian.stokes3.FaceVelocity3.impl.operator
  (self : cartesian.stokes3.FaceVelocity3) :
  Result cartesian.stokes3.PeriodicStokes3
  := do
  ok self.operator

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::PeriodicStokes3}::grid]:
    Source: 'src/cartesian/stokes3.rs', lines 508:4-510:5
    Visibility: public -/
def cartesian.stokes3.PeriodicStokes3.impl.grid
  (self : cartesian.stokes3.PeriodicStokes3) :
  Result cartesian.grid3.Grid3
  := do
  ok self.grid

variable (planCall : PlanCall) (pointCall : PointCall) (integralCall : IntegralCall)
variable (normalCall shearCall : NavierXPatchCallerCapture.StressRead)

/-- [navier::cartesian::stokes3::stress::patch::prepare_weight]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 395:0-417:1 -/
def cartesian.stokes3.stress.patch.prepare_weight
  (count : Std.Usize) (index : Std.Usize) (offset : Std.U8) (normal : Bool)
  (tangent : Std.Usize) (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (work : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result ((core.result.Result
    cartesian.stokes3.stress.patch.weights.PatchWeight3
    cartesian.stokes3.stress.patch.PatchTraction3Error) ×
    cartesian.stokes3.stress.patch.weights.WeightWork ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.stress.patch.weights.WeightWork))
  := do
  let (r, sb) ← cartesian.stokes3.Stokes3Budget.charge work.budget 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if normal
    then
      let (r1, work1, point_back) ←
        pointCall count index offset
          patch.plane { work with budget := sb }
      let back :=
        fun work2 => { work with budget := (point_back work2).budget }
      ok (r1, work1, back)
    else
      let rt ← Array.index_usize patch.starts tangent
      let ts ← Array.index_usize patch.spans tangent
      let (r1, work1, integral_back) ←
        integralCall count index offset rt
          ts { work with budget := sb }
      let back :=
        fun work2 => { work with budget := (integral_back work2).budget }
      ok (r1, work1, back)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.stress.patch.weights.PatchWeight3
        cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error
        residual
    let back := fun work1 => { work with budget := work1.budget }
    ok (r1, { work with budget := sb }, back)

/-- [navier::cartesian::stokes3::stress::patch::prepare_table]: loop body 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 387:4-393:1 -/
@[rust_loop_body]
def cartesian.stokes3.stress.patch.prepare_table_loop.body
  (work : cartesian.stokes3.stress.patch.weights.WeightWork)
  (count : Std.Usize) (normal : Bool) (tangent : Std.Usize)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (iter : core.ops.range.Range Std.Usize)
  (back : cartesian.stokes3.stress.patch.weights.WeightWork →
  cartesian.stokes3.Stokes3Budget)
  (table : alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize))
  (work1 : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.Stokes3Budget) × (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) ×
    cartesian.stokes3.stress.patch.weights.WeightWork) ((core.result.Result
    Unit cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec
    (Array cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) ×
    cartesian.stokes3.stress.patch.weights.WeightWork ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.stress.patch.weights.WeightWork)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok (), table, work1,
      fun work2 =>
        let ⟨ sb, _, _ ⟩ := { work1 with budget := work2.budget }
        let sb1 := back { work1 with budget := sb }
        { work with budget := sb1 }))
  | some index =>
    let (r, work2, prepare_weight_back) ←
      cartesian.stokes3.stress.patch.prepare_weight pointCall integralCall count index 1#u8 normal
        tangent patch work1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, work3, prepare_weight_back1) ←
        cartesian.stokes3.stress.patch.prepare_weight pointCall integralCall count index 2#u8 normal
          tangent patch work2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let table1 ←
          alloc.vec.Vec.push table (Array.make 2#usize [ val, val1 ] : Array
            cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)
        ok (cont (iter1,
          fun ww => back
            {
              work1
                with
                budget :=
                  (prepare_weight_back
                    { work2 with budget := (prepare_weight_back1 ww).budget }).budget
            }, table1, work3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame
            cartesian.stokes3.stress.patch.PatchTraction3Error) residual
        ok (done (r2, table, work3,
          fun work4 =>
            {
              work
                with
                budget :=
                  (back
                    {
                      work1
                        with
                        budget :=
                          (prepare_weight_back
                            {
                              work2
                                with
                                budget :=
                                  (prepare_weight_back1
                                    { work3 with budget := work4.budget }).budget
                            }).budget
                    })
            }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
      ok (done (r1, table, work2,
        fun work3 =>
          {
            work
              with
              budget :=
                (back
                  {
                    work1
                      with
                      budget :=
                        (prepare_weight_back
                          { work2 with budget := work3.budget }).budget
                  })
          }))

/-- [navier::cartesian::stokes3::stress::patch::prepare_table]: loop 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 387:4-393:1 -/
@[rust_loop]
def cartesian.stokes3.stress.patch.prepare_table_loop
  (work : cartesian.stokes3.stress.patch.weights.WeightWork)
  (iter : core.ops.range.Range Std.Usize)
  (back : cartesian.stokes3.stress.patch.weights.WeightWork →
  cartesian.stokes3.Stokes3Budget) (count : Std.Usize) (normal : Bool)
  (tangent : Std.Usize) (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (table : alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize))
  (work1 : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result ((core.result.Result Unit
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) ×
    cartesian.stokes3.stress.patch.weights.WeightWork ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.stress.patch.weights.WeightWork))
  := do
  loop
    (fun (iter1, back1, table1, work2) =>
      cartesian.stokes3.stress.patch.prepare_table_loop.body pointCall integralCall work count normal
      tangent patch iter1 back1 table1 work2)
    (iter, back, table, work1)

/-- [navier::cartesian::stokes3::stress::patch::prepare_table]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 379:0-393:1 -/
@[reducible]
def cartesian.stokes3.stress.patch.prepare_table
  (count : Std.Usize) (normal : Bool) (tangent : Std.Usize)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (table : alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize))
  (work : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result ((core.result.Result Unit
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) ×
    cartesian.stokes3.stress.patch.weights.WeightWork ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.stress.patch.weights.WeightWork))
  := do
  cartesian.stokes3.stress.patch.prepare_table_loop pointCall integralCall work
    { start := 0#usize, «end» := count } (fun ww => let ⟨ sb, _, _ ⟩ := ww
                                                    sb) count normal tangent
    patch table work

/-- [navier::cartesian::stokes3::stress::patch::prepare_tables]: loop body 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 366:4-377:1 -/
@[rust_loop_body]
def cartesian.stokes3.stress.patch.prepare_tables_loop.body
  (shape : Array Std.Usize 3#usize) (normal : Std.Usize)
  (tangents : Array Std.Usize 2#usize)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (iter : core.ops.range.Range Std.Usize)
  (back : cartesian.stokes3.stress.patch.weights.WeightWork →
  cartesian.stokes3.Stokes3Budget)
  (tables : Array (alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize)
  (work : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (cartesian.stokes3.stress.patch.weights.WeightWork →
    cartesian.stokes3.Stokes3Budget) × (Array (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize) ×
    cartesian.stokes3.stress.patch.weights.WeightWork) ((core.result.Result
    (Std.U64 × Std.U64) cartesian.stokes3.stress.patch.PatchTraction3Error) ×
    (Array (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize) ×
    cartesian.stokes3.Stokes3Budget))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok (work.modes, work.calls), tables, back
      work))
  | some axis =>
    let i ← Array.index_usize shape axis
    let i1 ← Array.index_usize tangents 1#usize
    let i2 ← lift (core.convert.num.FromUsizeBool.from (axis = i1))
    let (v, index_mut_back) ← Array.index_mut_usize tables axis
    let (r, v1, work1, prepare_table_back) ←
      cartesian.stokes3.stress.patch.prepare_table pointCall integralCall i (axis = normal) i2 patch v
        work
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a := index_mut_back v1
      ok (cont (iter1,
        fun ww => back { work with budget := (prepare_table_back ww).budget },
        a, work1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U64 × Std.U64) (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
      let tables1 := index_mut_back v1
      ok (done (r1, tables1, back
        { work with budget := (prepare_table_back work1).budget }))

/-- [navier::cartesian::stokes3::stress::patch::prepare_tables]: loop 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 366:4-377:1 -/
@[rust_loop]
def cartesian.stokes3.stress.patch.prepare_tables_loop
  (iter : core.ops.range.Range Std.Usize)
  (back : cartesian.stokes3.stress.patch.weights.WeightWork →
  cartesian.stokes3.Stokes3Budget) (shape : Array Std.Usize 3#usize)
  (normal : Std.Usize) (tangents : Array Std.Usize 2#usize)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (tables : Array (alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize)
  (work : cartesian.stokes3.stress.patch.weights.WeightWork) :
  Result ((core.result.Result (Std.U64 × Std.U64)
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (Array (alloc.vec.Vec
    (Array cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize))
    3#usize) × cartesian.stokes3.Stokes3Budget)
  := do
  loop
    (fun (iter1, back1, tables1, work1) =>
      cartesian.stokes3.stress.patch.prepare_tables_loop.body pointCall integralCall shape normal
      tangents patch iter1 back1 tables1 work1)
    (iter, back, tables, work)

/-- [navier::cartesian::stokes3::stress::patch::prepare_tables]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 353:0-377:1 -/
@[reducible]
def cartesian.stokes3.stress.patch.prepare_tables
  (shape : Array Std.Usize 3#usize) (normal : Std.Usize)
  (tangents : Array Std.Usize 2#usize)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (tables : Array (alloc.vec.Vec (Array
  cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize)
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result (Std.U64 × Std.U64)
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (Array (alloc.vec.Vec
    (Array cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize))
    3#usize) × cartesian.stokes3.Stokes3Budget)
  := do
  cartesian.stokes3.stress.patch.prepare_tables_loop pointCall integralCall
    { start := 0#usize, «end» := 3#usize }
    (fun ww => let ⟨ sb, _, _ ⟩ := ww
               sb) shape normal tangents patch tables
    { budget, modes := 0#u64, calls := 0#u64 }

/-- [navier::cartesian::stokes3::stress::patch::{navier::cartesian::stokes3::stress::StaggeredStress3<'f, 'a>}::patch_traction]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 261:4-314:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.StaggeredStress3.patch_traction
  (self : cartesian.stokes3.stress.StaggeredStress3)
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
  (limits : cartesian.stokes3.stress.patch.PatchTraction3Limits)
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result cartesian.stokes3.stress.patch.PatchTraction3
    cartesian.stokes3.stress.patch.PatchTraction3Error) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let (r, budget1) ← cartesian.stokes3.Stokes3Budget.charge budget 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let before ← cartesian.stokes3.Stokes3Budget.remaining budget1
    let sf ← cartesian.stokes3.stress.StaggeredStress3.impl.frame self
    let fv ← cartesian.stokes3.StokesFrame3.impl.velocity sf
    let ps ← cartesian.stokes3.FaceVelocity3.impl.operator fv
    let grid ← cartesian.stokes3.PeriodicStokes3.impl.grid ps
    let shape ← cartesian.grid3.Grid3.shape grid
    let n ← cartesian.grid3.Grid3.cells grid
    let r1 ← planCall shape n patch limits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (workspace_bytes, weight_rows, _, _) := val
      let a ← cartesian.grid3.Axis3.index patch.axis
      let tangents ←
        cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.tangents patch
      let a1 ← cartesian.grid3.Grid3.impl.lengths grid
      let i ← Array.index_usize tangents 0#usize
      let fl ← Array.index_usize a1 i
      let i1 ← core.f64.F64.to_bits fl
      let i2 ← Array.index_usize tangents 1#usize
      let fl1 ← Array.index_usize a1 i2
      let i3 ← core.f64.F64.to_bits fl1
      let i4 ← Array.index_usize shape 0#usize
      let r2 ←
        cartesian.stokes3.stress.patch.allocate (Array
          cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize) i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i5 ← Array.index_usize shape 1#usize
        let r3 ←
          cartesian.stokes3.stress.patch.allocate (Array
            cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize) i5
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i6 ← Array.index_usize shape 2#usize
          let r4 ←
            cartesian.stokes3.stress.patch.allocate (Array
              cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize) i6
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r5, tables, budget2) ←
              cartesian.stokes3.stress.patch.prepare_tables pointCall integralCall shape a tangents
                patch (Array.make 3#usize [ val1, val2, val3 ]) budget1
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let (modes, calls) := val4
              let r6 ←
                cartesian.stokes3.stress.patch.allocate (Array Std.U64 3#usize)
                  n
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let (r7, val6, budget3) ←
                  cartesian.stokes3.stress.patch.prepare_cells normalCall shearCall self a n val5
                    budget2
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let s := alloc.vec.Vec.deref val6
                  let v ← Array.index_usize tables 0#usize
                  let s1 := alloc.vec.Vec.deref v
                  let v1 ← Array.index_usize tables 1#usize
                  let s2 := alloc.vec.Vec.deref v1
                  let v2 ← Array.index_usize tables 2#usize
                  let s3 := alloc.vec.Vec.deref v2
                  let (r8, budget4) ←
                    cartesian.stokes3.stress.patch.reduction.PreparedPatch.evaluate
                      {
                        grid,
                        patch,
                        lengths := (Array.make 2#usize [ i1, i3 ]),
                        pressure := val7,
                        samples := s,
                        tables := (Array.make 3#usize [ s1, s2, s3 ])
                      } budget3
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let i7 ← lift (UScalar.cast .U64 n)
                    let i8 ← 2#u64 * i7
                    let i9 ← lift (UScalar.cast .U64 n)
                    let i10 ← lift (UScalar.cast .U64 n)
                    let i11 ← 3#u64 * i10
                    let i12 ← cartesian.stokes3.Stokes3Budget.remaining budget4
                    let i13 ← before - i12
                    ok (core.result.Result.Ok
                      {
                        frame := sf,
                        patch,
                        samples := val6,
                        tables,
                        components := val8,
                        cost :=
                          {
                            workspace_bytes,
                            weight_rows,
                            mode_terms := modes,
                            phase_evaluations := calls,
                            sample_rows := i8,
                            pressure_rows := i9,
                            reduction_rows := i11,
                            integer_divisions := 8#u64,
                            operations := i13
                          }
                      }, budget4)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        cartesian.stokes3.stress.patch.PatchTraction3
                        (core.convert.FromSame
                        cartesian.stokes3.stress.patch.PatchTraction3Error)
                        residual
                    ok (r9, budget4)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      cartesian.stokes3.stress.patch.PatchTraction3
                      (core.convert.FromSame
                      cartesian.stokes3.stress.patch.PatchTraction3Error)
                      residual
                  ok (r8, budget3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    cartesian.stokes3.stress.patch.PatchTraction3
                    (core.convert.FromSame
                    cartesian.stokes3.stress.patch.PatchTraction3Error)
                    residual
                ok (r7, budget2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  cartesian.stokes3.stress.patch.PatchTraction3
                  (core.convert.FromSame
                  cartesian.stokes3.stress.patch.PatchTraction3Error) residual
              ok (r6, budget2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                cartesian.stokes3.stress.patch.PatchTraction3
                (core.convert.FromSame
                cartesian.stokes3.stress.patch.PatchTraction3Error) residual
            ok (r5, budget1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              cartesian.stokes3.stress.patch.PatchTraction3
              (core.convert.FromSame
              cartesian.stokes3.stress.patch.PatchTraction3Error) residual
          ok (r4, budget1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.stress.patch.PatchTraction3
            (core.convert.FromSame
            cartesian.stokes3.stress.patch.PatchTraction3Error) residual
        ok (r3, budget1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.stress.patch.PatchTraction3 (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
      ok (r2, budget1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.stress.patch.PatchTraction3
        cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error
        residual
    ok (r1, budget1)

end
end NavierXPatchCallerAssemblyCapture
