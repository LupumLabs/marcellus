import Navier.FreeSurfaceResponseResidualSource.FunsParts.PoloidalInterior
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore

/-! Exact cleared integer poloidal interior, with arbitrary stored factors
and all once/twice primitive boundary coefficients retained. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PoloidalInteriorAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore
open PrimitiveAssembly (primitiveValue coefficientValue primitive_spec coefficient_spec)

noncomputable section

def interiorValue (workspace : Workspace) (time depth : Nat) : ℤ :=
  primitiveValue workspace.w time depth 0 true true * pFactor workspace.factors 0 +
  primitiveValue workspace.w time depth 1 true false * pFactor workspace.factors 1 +
  primitiveValue workspace.w time depth 1 false false * pFactor workspace.factors 2 +
  (coefficientValue workspace.w time depth 2 false * natural workspace.factors.s4 +
    coefficientValue workspace.w time depth 0 false * natural workspace.factors.a) * pFactor workspace.factors 3 +
  (primitiveValue workspace.w time depth 2 false true * natural workspace.factors.s4 +
    primitiveValue workspace.w time depth 0 false true * natural workspace.factors.a) * pFactor workspace.factors 4

set_option backward.isDefEq.respectTransparency false in
theorem poloidal_interior_spec (workspace : Workspace) (time depth : Usize)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 11) :
    assembly.poloidal_interior workspace time depth ⦃ returned => SignedArithmetic.Meaning
      (fun output => SignedArithmetic.denote output = interiorValue workspace time.val depth.val) returned ⦄ := by
  unfold assembly.poloidal_interior
  factor_capacity (primitive_spec workspace.w time depth 0#usize true true
    (by decide) time_bound depth_bound (by decide)) as primitive0 with hprimitive0
  rw [pFactor_call workspace.factors 0#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive0
    (FactorAssembly.poloidalRegister workspace.factors ⟨(0#usize : Usize).val, by decide⟩)) as term0 with hterm0
  factor_capacity (primitive_spec workspace.w time depth 1#usize true false
    (by decide) time_bound depth_bound (by decide)) as primitive1 with hprimitive1
  rw [pFactor_call workspace.factors 1#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive1
    (FactorAssembly.poloidalRegister workspace.factors ⟨(1#usize : Usize).val, by decide⟩)) as term1 with hterm1
  factor_capacity (SignedArithmetic.add_spec term0 term1) as sum01 with hsum01
  factor_capacity (primitive_spec workspace.w time depth 1#usize false false
    (by decide) time_bound depth_bound (by decide)) as primitive2 with hprimitive2
  rw [pFactor_call workspace.factors 2#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive2
    (FactorAssembly.poloidalRegister workspace.factors ⟨(2#usize : Usize).val, by decide⟩)) as term2 with hterm2
  factor_capacity (SignedArithmetic.add_spec sum01 term2) as sum012 with hsum012
  factor_capacity (coefficient_spec workspace.w time depth 2#usize false
    (by decide) time_bound depth_bound (by decide)) as second with hsecond
  factor_capacity (SignedArithmetic.scale_spec 64#usize second workspace.factors.s4) as scaled_second with hscaled_second
  factor_capacity (coefficient_spec workspace.w time depth 0#usize false
    (by decide) time_bound depth_bound (by decide)) as value with hvalue
  factor_capacity (SignedArithmetic.scale_spec 64#usize value workspace.factors.a) as scaled_value with hscaled_value
  factor_capacity (SignedArithmetic.add_spec scaled_second scaled_value) as combined with hcombined
  rw [pFactor_call workspace.factors 3#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize combined
    (FactorAssembly.poloidalRegister workspace.factors ⟨(3#usize : Usize).val, by decide⟩)) as term3 with hterm3
  factor_capacity (SignedArithmetic.add_spec sum012 term3) as sum0123 with hsum0123
  factor_capacity (primitive_spec workspace.w time depth 2#usize false true
    (by decide) time_bound depth_bound (by decide)) as primitive_second with hprimitive_second
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive_second workspace.factors.s4) as scaled_primitive_second with hscaled_primitive_second
  factor_capacity (primitive_spec workspace.w time depth 0#usize false true
    (by decide) time_bound depth_bound (by decide)) as primitive_value with hprimitive_value
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive_value workspace.factors.a) as scaled_primitive_value with hscaled_primitive_value
  factor_capacity (SignedArithmetic.add_spec scaled_primitive_second scaled_primitive_value) as primitive_combined with hprimitive_combined
  rw [pFactor_call workspace.factors 4#usize (by decide), bind_tc_ok]
  factor_capacity (SignedArithmetic.scale_spec 64#usize primitive_combined
    (FactorAssembly.poloidalRegister workspace.factors ⟨(4#usize : Usize).val, by decide⟩)) as term4 with hterm4
  factor_capacity (SignedArithmetic.add_spec sum0123 term4) as output with houtput
  dsimp only [SignedArithmetic.Meaning] at *
  simp only [spec_ok]
  simp only [interiorValue, houtput, hsum0123, hsum012, hsum01, hterm0, hterm1,
    hterm2, hterm3, hterm4, hcombined, hscaled_second, hscaled_value, hsecond, hvalue,
    hprimitive_combined, hscaled_primitive_second, hscaled_primitive_value,
    hprimitive_second, hprimitive_value, hprimitive0, hprimitive1, hprimitive2,
    pFactor, natural]
  rfl

theorem poloidal_interior_successful (workspace : Workspace) (time depth : Usize)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 11) (output : Integer64)
    (called : assembly.poloidal_interior workspace time depth = ok (.Ok output)) :
    SignedArithmetic.denote output = interiorValue workspace time.val depth.val := by
  have result := poloidal_interior_spec workspace time depth time_bound depth_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.PoloidalInteriorAssembly
