import Navier.FreeSurfaceResponseResidualSource.FunsParts.Poloidal
import Navier.FreeSurfaceResponseResidualSource.PoloidalInteriorAssembly
import Navier.FreeSurfaceResponseResidualSource.LoadAssembly

/-! Actual poloidal residual coefficients. The normal term has coefficients
+normal and -normal at depths zero and one. The depth-zero shear uses phase
1-phase with sign + at phase zero and - at phase one, exactly as emitted. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PoloidalAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore LoadAssembly PoloidalInteriorAssembly

noncomputable section

def oppositePhase (phase : Fin 2) : Fin 2 := ⟨1-phase.val, by have := phase.isLt; omega⟩

def heightValue (workspace : Workspace) (time : Nat) : ℤ :=
  if inside : time < 3 then SignedArithmetic.denote (readAt workspace.eta ⟨time, inside⟩) else 0

def normalValue (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time : Nat) : ℚ :=
  ((heightValue workspace time : ℚ) * (natural workspace.factors.k : ℚ) -
    loadValue receipt inputs mode phase time 0 * (natural workspace.factors.s3 : ℚ)) *
      (pFactor workspace.factors 5 : ℚ)

def shearCorrection (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time depth : Nat) : ℚ :=
  if depth = 0 then
    let shear := projectedLoadValue receipt inputs mode (oppositePhase phase) time false *
      (pFactor workspace.factors 6 : ℚ)
    if phase.val = 0 then shear else -shear
  else 0

def poloidalValue (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time depth : Nat) : ℚ :=
  (interiorValue workspace time depth : ℚ) +
    (if depth < 2 then
      if depth = 0 then normalValue receipt inputs workspace mode phase time
      else -normalValue receipt inputs workspace mode phase time
    else 0) + shearCorrection receipt inputs workspace mode phase time depth

private def shearTail (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (current : Integer64) :
    Result (core.result.Result Integer64 arithmetic.Capacity) := do
  if depth = 0#usize then
    let other ← 1#usize - phase
    let returned ← assembly.projected_load receipt inputs mode other time false
    let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
    match branch with
    | .Continue load => do
      let factor ← Array.index_usize workspace.factors.p 6#usize
      let returned ← arithmetic.Integer.scale 64#usize load factor
      let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
      match branch with
      | .Continue shear =>
        if phase = 0#usize then do
          let returned ← arithmetic.Integer.add current shear
          let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
          match branch with
          | .Continue output => ok (.Ok output)
          | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
        else do
          let returned ← arithmetic.Integer.subtract current shear
          let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
          match branch with
          | .Continue output => ok (.Ok output)
          | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
      | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
    | .Break residual => (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Integer64 (core.convert.FromSame arithmetic.Capacity) residual)
  else ok (.Ok current)

set_option backward.isDefEq.respectTransparency false in
private theorem shearTail_spec (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (current : Integer64)
    (bits_bound : inputs.fractional_bits.val < 256) (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) :
    shearTail receipt inputs workspace mode phase time depth current ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational current + shearCorrection receipt inputs workspace
        ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ time.val depth.val) returned ⦄ := by
  unfold shearTail
  by_cases boundary : depth = 0#usize
  · have boundary_value : depth.val = 0 := by rw [boundary]; rfl
    obtain ⟨other, subtracted, other_value⟩ := spec_imp_exists
      (Usize.sub_spec (x := 1#usize) (y := phase) (by scalar_tac))
    have other_eq : other.val = 1-phase.val := by scalar_tac
    have other_bound : other.val < 2 := by omega
    have other_phase : (⟨other.val, other_bound⟩ : Fin 2) = oppositePhase ⟨phase.val, phase_bound⟩ := Fin.ext other_eq
    rw [if_pos boundary, subtracted, bind_tc_ok]
    factor_capacity (projected_load_spec receipt inputs mode other time false bits_bound mode_bound other_bound) as load with load_value
    rw [pFactor_call workspace.factors 6#usize (by decide), bind_tc_ok]
    factor_capacity (scale_rational_spec load (FactorAssembly.poloidalRegister workspace.factors ⟨(6#usize : Usize).val, by decide⟩)) as shear with shear_value
    by_cases zero : phase = 0#usize
    · have zero_value : phase.val = 0 := by rw [zero]; rfl
      rw [if_pos zero]
      factor_capacity (add_rational_spec current shear) as output with output_value
      dsimp only [SignedArithmetic.Meaning] at load_value shear_value output_value
      simp only [spec_ok, SignedArithmetic.Meaning]
      rw [output_value, shear_value, load_value, other_phase]
      simp only [shearCorrection, boundary_value, zero_value, ↓reduceIte, pFactor]
      rfl
    · have zero_value : phase.val ≠ 0 := by scalar_tac
      rw [if_neg zero]
      factor_capacity (subtract_rational_spec current shear) as output with output_value
      dsimp only [SignedArithmetic.Meaning] at load_value shear_value output_value
      simp only [spec_ok, SignedArithmetic.Meaning]
      rw [output_value, shear_value, load_value, other_phase]
      simp only [shearCorrection, boundary_value, ↓reduceIte, if_neg zero_value, pFactor, sub_eq_add_neg]
      rfl
  · have boundary_value : depth.val ≠ 0 := by scalar_tac
    rw [if_neg boundary, spec_ok]
    simp only [SignedArithmetic.Meaning, shearCorrection, if_neg boundary_value, add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem poloidal_spec (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 11) :
    assembly.poloidal receipt inputs workspace mode phase time depth ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = poloidalValue receipt inputs workspace
        ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ time.val depth.val) returned ⦄ := by
  unfold assembly.poloidal
  factor_capacity (poloidal_interior_spec workspace time depth time_bound depth_bound) as interior with interior_integer
  have interior_rational : rational interior = (interiorValue workspace time.val depth.val : ℚ) := by
    change (SignedArithmetic.denote interior : ℚ) = _
    change SignedArithmetic.denote interior = _ at interior_integer
    exact_mod_cast interior_integer
  by_cases normal : depth < 2#usize
  · have normal_depth : depth.val < 2 := by scalar_tac
    rw [if_pos normal, readAt_call workspace.eta time (by scalar_tac), bind_tc_ok]
    factor_capacity (scale_rational_spec (readAt workspace.eta ⟨time.val, by scalar_tac⟩) workspace.factors.k) as restoring with restoring_value
    factor_capacity (load_spec receipt inputs mode phase time 0#usize bits_bound mode_bound phase_bound (by decide)) as normal_load with normal_load_value
    factor_capacity (scale_rational_spec normal_load workspace.factors.s3) as scaled_normal_load with scaled_normal_load_value
    factor_capacity (subtract_rational_spec restoring scaled_normal_load) as normal_difference with normal_difference_value
    rw [pFactor_call workspace.factors 5#usize (by decide), bind_tc_ok]
    factor_capacity (scale_rational_spec normal_difference (FactorAssembly.poloidalRegister workspace.factors ⟨(5#usize : Usize).val, by decide⟩)) as normal_term with normal_term_value
    dsimp only [SignedArithmetic.Meaning] at restoring_value normal_load_value scaled_normal_load_value normal_difference_value normal_term_value
    have exact_normal : rational normal_term = normalValue receipt inputs workspace
        ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ time.val := by
      rw [normal_term_value, normal_difference_value, restoring_value, scaled_normal_load_value, normal_load_value]
      simp only [normalValue, heightValue, dif_pos (by omega : time.val < 3), pFactor, rational]
      rfl
    by_cases boundary : depth = 0#usize
    · have boundary_value : depth.val = 0 := by rw [boundary]; rfl
      rw [if_pos boundary]
      factor_capacity (add_rational_spec interior normal_term) as current with current_value
      dsimp only [SignedArithmetic.Meaning] at current_value
      change shearTail receipt inputs workspace mode phase time depth current ⦃ _ ⦄
      apply WP.spec_mono (shearTail_spec receipt inputs workspace mode phase time depth current bits_bound mode_bound phase_bound)
      intro returned meaning
      cases returned with
      | Err _ => trivial
      | Ok output =>
        change rational output = _ at meaning ⊢
        rw [meaning, current_value, interior_rational, exact_normal]
        simp only [poloidalValue, boundary_value, if_pos (by decide : (0 : Nat) < 2), ↓reduceIte]
    · have boundary_value : depth.val ≠ 0 := by scalar_tac
      rw [if_neg boundary]
      factor_capacity (subtract_rational_spec interior normal_term) as current with current_value
      dsimp only [SignedArithmetic.Meaning] at current_value
      change shearTail receipt inputs workspace mode phase time depth current ⦃ _ ⦄
      apply WP.spec_mono (shearTail_spec receipt inputs workspace mode phase time depth current bits_bound mode_bound phase_bound)
      intro returned meaning
      cases returned with
      | Err _ => trivial
      | Ok output =>
        change rational output = _ at meaning ⊢
        rw [meaning, current_value, interior_rational, exact_normal]
        simp only [poloidalValue, if_pos normal_depth, if_neg boundary_value, sub_eq_add_neg]
  · have normal_depth : ¬depth.val < 2 := by scalar_tac
    rw [if_neg normal]
    change shearTail receipt inputs workspace mode phase time depth interior ⦃ _ ⦄
    apply WP.spec_mono (shearTail_spec receipt inputs workspace mode phase time depth interior bits_bound mode_bound phase_bound)
    intro returned meaning
    cases returned with
    | Err _ => trivial
    | Ok output =>
      change rational output = _ at meaning ⊢
      rw [meaning, interior_rational]
      simp only [poloidalValue, if_neg normal_depth, add_zero]

theorem poloidal_successful (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 11) (output : Integer64)
    (called : assembly.poloidal receipt inputs workspace mode phase time depth = ok (.Ok output)) :
    rational output = poloidalValue receipt inputs workspace ⟨mode.val, mode_bound⟩
      ⟨phase.val, phase_bound⟩ time.val depth.val := by
  have result := poloidal_spec receipt inputs workspace mode phase time depth bits_bound mode_bound phase_bound time_bound depth_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.PoloidalAssembly
