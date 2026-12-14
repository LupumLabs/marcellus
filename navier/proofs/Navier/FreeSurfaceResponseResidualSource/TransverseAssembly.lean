import Navier.FreeSurfaceResponseResidualSource.FunsParts.TransverseKinematic
import Navier.FreeSurfaceResponseResidualSource.LoadAssembly

/-! Actual transverse residual coefficients, retaining the complete primitive,
derivative and constant projected-shear contributions. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.TransverseAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore LoadAssembly
open PrimitiveAssembly (primitiveValue coefficientValue primitive_spec coefficient_spec)

noncomputable section

def interiorValue (workspace : Workspace) (time depth : Nat) : ℤ :=
  primitiveValue workspace.chi time depth 0 true false * tFactor workspace.factors 0 +
  coefficientValue workspace.chi time depth 1 false * tFactor workspace.factors 1 +
  primitiveValue workspace.chi time depth 0 false false * tFactor workspace.factors 2

def transverseValue (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time depth : Nat) : ℚ :=
  (interiorValue workspace time depth : ℚ) -
    if depth = 0 then projectedLoadValue receipt inputs mode phase time true * (tFactor workspace.factors 3 : ℚ) else 0

set_option backward.isDefEq.respectTransparency false in
theorem transverse_spec (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 9) :
    assembly.transverse receipt inputs workspace mode phase time depth ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = transverseValue receipt inputs workspace
        ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ time.val depth.val) returned ⦄ := by
  unfold assembly.transverse
  factor_capacity (primitive_spec workspace.chi time depth 0#usize true false
    (by decide) time_bound (by omega) (by decide)) as primitive0 with hprimitive0
  rw [tFactor_call workspace.factors 0#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive0
    (FactorAssembly.transverseRegister workspace.factors ⟨(0#usize : Usize).val, by decide⟩)) as term0 with hterm0
  factor_capacity (coefficient_spec workspace.chi time depth 1#usize false
    (by decide) time_bound (by omega) (by decide)) as coefficient1 with hcoefficient1
  rw [tFactor_call workspace.factors 1#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize coefficient1
    (FactorAssembly.transverseRegister workspace.factors ⟨(1#usize : Usize).val, by decide⟩)) as term1 with hterm1
  factor_capacity (SignedArithmetic.add_spec term0 term1) as sum01 with hsum01
  factor_capacity (primitive_spec workspace.chi time depth 0#usize false false
    (by decide) time_bound (by omega) (by decide)) as primitive2 with hprimitive2
  rw [tFactor_call workspace.factors 2#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive2
    (FactorAssembly.transverseRegister workspace.factors ⟨(2#usize : Usize).val, by decide⟩)) as term2 with hterm2
  factor_capacity (SignedArithmetic.add_spec sum01 term2) as interior with hinterior
  dsimp only [SignedArithmetic.Meaning] at hprimitive0 hterm0 hcoefficient1 hterm1 hsum01 hprimitive2 hterm2 hinterior
  have interior_integer : SignedArithmetic.denote interior = interiorValue workspace time.val depth.val := by
    simp only [hinterior, hsum01, hterm0, hterm1, hterm2, hprimitive0, hcoefficient1,
      hprimitive2, interiorValue, tFactor, natural]
    rfl
  have interior_rational : rational interior = (interiorValue workspace time.val depth.val : ℚ) := by
    change (SignedArithmetic.denote interior : ℚ) = _
    exact_mod_cast interior_integer
  by_cases boundary : depth = 0#usize
  · have boundary_value : depth.val = 0 := by rw [boundary]; rfl
    rw [if_pos boundary]
    factor_capacity (projected_load_spec receipt inputs mode phase time true bits_bound mode_bound phase_bound) as load with load_value
    rw [tFactor_call workspace.factors 3#usize (by decide), bind_tc_ok]
    factor_capacity (scale_rational_spec load (FactorAssembly.transverseRegister workspace.factors ⟨(3#usize : Usize).val, by decide⟩)) as shear with shear_value
    factor_capacity (subtract_rational_spec interior shear) as output with output_value
    dsimp only [SignedArithmetic.Meaning] at load_value shear_value output_value
    simp only [spec_ok, SignedArithmetic.Meaning]
    rw [output_value, interior_rational, shear_value, load_value]
    simp only [transverseValue, boundary_value, ↓reduceIte, tFactor]
    rfl
  · have boundary_value : depth.val ≠ 0 := by scalar_tac
    rw [if_neg boundary, spec_ok]
    change rational interior = _
    simpa only [transverseValue, if_neg boundary_value, sub_zero] using interior_rational

theorem transverse_successful (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 9) (output : Integer64)
    (called : assembly.transverse receipt inputs workspace mode phase time depth = ok (.Ok output)) :
    rational output = transverseValue receipt inputs workspace ⟨mode.val, mode_bound⟩
      ⟨phase.val, phase_bound⟩ time.val depth.val := by
  have result := transverse_spec receipt inputs workspace mode phase time depth bits_bound mode_bound phase_bound time_bound depth_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.TransverseAssembly
