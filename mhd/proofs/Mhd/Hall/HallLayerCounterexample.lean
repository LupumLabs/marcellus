import Mhd.Hall.HallLayers

/-! Independent failures of material symmetry and transversality. -/

namespace Mhd.HallMidpoint.LayerCounterexample

open HallAdjoint (hallCross)
open HallAdjoint.Periodic (Field cartesian)
open NativeHallGuide

noncomputable section

abbrev Site := Fin 4 × Fin 4 × Fin 1

def grid : Grid Site := ⟨cartesian 4 4 1, (1, 1, 1), by norm_num⟩
def pulse : Density Site := fun p ↦ (0, if p.1 = 0 then 1 else 0, 0)
def material (p : Site) : ℝ := if p.2.1 = 0 then 2 else 1

private theorem pulse_current : gatherEdges grid (current grid pulse) = fun p ↦ (0, 0,
    ((pulse (grid.wraps.x p)).2.1 - (pulse (grid.wraps.x.symm p)).2.1) / 2) := by
  funext ⟨i,j,k⟩
  simp [-finRotate_apply, -finRotate_symm_apply, grid, cartesian, pulse, gatherEdges,
    current, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]

private theorem rate_at_jump : (rate grid material pulse (1, 1, 0)).2.2 = -1 / 16 := by
  have hb : gatherEdges grid (pairing grid pulse) = fun p ↦ (0,
      ((pulse (grid.wraps.x p)).2.1 + 2 * (pulse p).2.1 +
        (pulse (grid.wraps.x.symm p)).2.1) / 4, 0) := by
    funext ⟨i,j,k⟩
    simp [-finRotate_apply, -finRotate_symm_apply, grid, cartesian, pulse, gatherEdges,
      pairing, gatherFaces, scatter, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]
    by_cases h : i = 0 <;> simp [h] <;> ring
  rw [rate, electricField, pulse_current, hb]
  norm_num [grid, cartesian, pulse, material, curl, scatter, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, hallCross, show (1 : Fin 4) + 1 ≠ 0 by decide]

private theorem zero_guide (k : Site → ℝ) (a : Density Site) :
    guidePreconditioner grid k 0 2 a = a := by
  have hz := rate_add_constant grid k 0 a
  rw [show (constant 0 : Density Site) = 0 by rfl, add_zero] at hz
  have hl : guideLinearRate grid k 0 a = 0 := add_right_cancel (hz.symm.trans (zero_add _).symm)
  simp [guidePreconditioner, hl]

/-- With a 1 to 2 jump across the wrong axis, the linear residual is zero
and the nonlinear residual has a nonzero component. -/
theorem transverse_jump :
    TransverseLayers grid pulse ∧ ¬ Layered grid material ∧
    guidePreconditioner grid material 0 2 pulse = pulse ∧
    (midpointResidual grid material 0 2 pulse pulse (1, 1, 0)).2.2 = 1 / 16 := by
  have h0 : (constant 0 : Density Site) = 0 := rfl
  refine ⟨⟨⟨rfl, rfl⟩, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · intro hk
    have he : (1 : ℝ) = 2 := congrFun hk.y (0, 0, 0)
    norm_num at he
  · exact zero_guide material pulse
  · norm_num [midpointResidual, h0, rate_at_jump]

def normalPulse : Density Site := pulse + constant (1, 0, 0)

/-- Keeping the normal component in the fluctuation defeats the reduction
even with both symmetries and unit material. -/
theorem normal_fluctuation :
    Layered grid (fun _ ↦ (1 : ℝ)) ∧ Layered grid normalPulse ∧
    ¬ TransverseLayers grid normalPulse ∧
    guidePreconditioner grid (fun _ ↦ 1) 0 2 normalPulse = normalPulse ∧
    (midpointResidual grid (fun _ ↦ 1) 0 2 normalPulse normalPulse (0, 0, 0)).2.2 = -1 / 2 := by
  have hk : Layered grid (fun _ ↦ (1 : ℝ)) := ⟨rfl, rfl⟩
  have hp : TransverseLayers grid pulse := ⟨⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  refine ⟨hk, ⟨rfl, rfl⟩, ?_, zero_guide _ _, ?_⟩
  · intro hn
    have he := hn.normal (0, 0, 0)
    norm_num [normalPulse, pulse, constant] at he
  rw [midpointResidual, show (constant 0 : Density Site) = 0 by rfl, add_zero, sub_self,
    normalPulse, rate_add_constant, hp.rate_zero hk, add_zero]
  change ((0 - (2 / 2 : ℝ) • bilinearRate grid (fun _ ↦ 1) pulse
    (constant (1, 0, 0))) (0, 0, 0)).2.2 = _
  rw [bilinearRate, bilinearElectric, pulse_current]
  norm_num [grid, cartesian, pulse, curl, scatter, Module.End.mul_apply, constant, pairing,
    gatherFaces, gatherEdges, Field.ofComponents, Field.x, Field.y, Field.z, hallCross,
    show (1 : Fin 4) + 1 ≠ 0 by decide, show (-1 : Fin 4) - 1 ≠ 0 by decide]

end

end Mhd.HallMidpoint.LayerCounterexample
