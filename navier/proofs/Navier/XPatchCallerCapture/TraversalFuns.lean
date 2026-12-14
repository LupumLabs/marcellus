-- Selected generated declarations with the checked cell-provider binding.
import Navier.XPatchCallerCapture.Funs
import Navier.ArithmeticSource.Funs

noncomputable section

namespace NavierXPatchCallerCapture

open Aeneas Aeneas.Std Result ControlFlow

abbrev reference.Register.ZERO := NavierArithmeticSource.reference.Register.ZERO

/-- [navier::cartesian::stokes3::stress::patch::arithmetic::{navier::cartesian::stokes3::stress::patch::arithmetic::Integer}::zero]:
    Source: 'src/cartesian/stokes3/stress/patch/arithmetic.rs', lines 16:4-21:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.arithmetic.Integer.zero
  : Result cartesian.stokes3.stress.patch.arithmetic.Integer := do
  ok { negative := false, magnitude := (reference.Register.ZERO 104#usize) }

section
variable (normalCall shearCall : StressRead)

/-- [navier::cartesian::stokes3::stress::patch::prepare_cells]: loop body 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 347:4-351:1 -/
@[rust_loop_body]
def cartesian.stokes3.stress.patch.prepare_cells_loop.body
  (stress : cartesian.stokes3.stress.StaggeredStress3) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (samples : alloc.vec.Vec (Array Std.U64 3#usize))
  (budget : cartesian.stokes3.Stokes3Budget)
  (pressure : cartesian.stokes3.stress.patch.arithmetic.Integer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × cartesian.stokes3.Stokes3Budget ×
    cartesian.stokes3.stress.patch.arithmetic.Integer) ((core.result.Result
    cartesian.stokes3.stress.patch.arithmetic.Integer
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × cartesian.stokes3.Stokes3Budget))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok pressure, samples, budget))
  | some cell =>
    let (r, samples1, budget1) ←
      cartesian.stokes3.stress.patch.prepare_cell normalCall shearCall stress a cell samples
        pressure budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, samples1, budget1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.stress.patch.arithmetic.Integer
          (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
      ok (done (r1, samples1, budget1))

/-- [navier::cartesian::stokes3::stress::patch::prepare_cells]: loop 0:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 347:4-351:1 -/
@[rust_loop]
def cartesian.stokes3.stress.patch.prepare_cells_loop
  (stress : cartesian.stokes3.stress.StaggeredStress3)
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  (samples : alloc.vec.Vec (Array Std.U64 3#usize))
  (budget : cartesian.stokes3.Stokes3Budget)
  (pressure : cartesian.stokes3.stress.patch.arithmetic.Integer) :
  Result ((core.result.Result cartesian.stokes3.stress.patch.arithmetic.Integer
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × cartesian.stokes3.Stokes3Budget)
  := do
  loop
    (fun (iter1, samples1, budget1, pressure1) =>
      cartesian.stokes3.stress.patch.prepare_cells_loop.body normalCall shearCall stress a iter1
      samples1 budget1 pressure1)
    (iter, samples, budget, pressure)

/-- [navier::cartesian::stokes3::stress::patch::prepare_cells]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 339:0-351:1 -/
def cartesian.stokes3.stress.patch.prepare_cells
  (stress : cartesian.stokes3.stress.StaggeredStress3) (a : Std.Usize)
  (n : Std.Usize) (samples : alloc.vec.Vec (Array Std.U64 3#usize))
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result cartesian.stokes3.stress.patch.arithmetic.Integer
    cartesian.stokes3.stress.patch.PatchTraction3Error) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × cartesian.stokes3.Stokes3Budget)
  := do
  let pressure ← cartesian.stokes3.stress.patch.arithmetic.Integer.zero
  cartesian.stokes3.stress.patch.prepare_cells_loop normalCall shearCall stress
    { start := 0#usize, «end» := n } a samples budget pressure

end
end NavierXPatchCallerCapture
