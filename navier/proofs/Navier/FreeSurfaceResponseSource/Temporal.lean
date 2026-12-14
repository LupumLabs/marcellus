import Navier.FreeSurfaceResponseSource.Capture
import Navier.FreeSurfaceResponse.Rates
import Navier.FreeSurfaceResponse.OriginalLoad

/-! The emitted integer descriptor selects the exact original-word temporal
equation and affine-load node. Stored stage clock words remain observations;
no equality between a rounded clock and the exact physical node is assumed. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Temporal

open NavierFreeSurfaceResponseSource.free_surface.response
open Navier.FreeSurfaceResponse.Reconstruction
open Capture

noncomputable section

def rate (method : Method) (dt : ℝ) (old : Coefficients) (stages : Fin 2 → Coefficients)
    (stage : Fin 2) : Coefficients :=
  match method with
  | .BackwardEuler => eulerRate dt old (stages 0)
  | .RadauIIA => radauRate dt old stages stage

def node (method : Method) (stage : Fin 2) : ℝ :=
  match method with
  | .BackwardEuler => Navier.FreeSurfaceResponse.OriginalLoad.eulerNode
  | .RadauIIA => Navier.FreeSurfaceResponse.OriginalLoad.radauNode stage

theorem descriptor_count (method : Method) :
    (descriptor method).stages.val = stageCount method := by cases method <;> rfl

theorem descriptor_rate (method : Method) (dt : ℝ) (old : Coefficients)
    (stages : Fin 2 → Coefficients) (stage : Fin 2)
    (active : stage.val < stageCount method) (row : Fin 17) (phase : Fin 2) :
    (((descriptor method).scale.val : ℝ)*dt)⁻¹ *
      (((arrayAt (arrayAt (descriptor method).matrix stage) ⟨0, by decide⟩).val : ℝ) * stages 0 row phase +
       ((arrayAt (arrayAt (descriptor method).matrix stage) ⟨1, by decide⟩).val : ℝ) * stages 1 row phase -
       ((arrayAt (descriptor method).source stage).val : ℝ) * old row phase) =
      rate method dt old stages stage row phase := by
  cases method with
  | BackwardEuler =>
    have zero : stage = 0 := by apply Fin.ext; simp only [stageCount] at active; omega
    subst stage
    change (((1 : ℤ) : ℝ)*dt)⁻¹ *
      (((1 : ℤ) : ℝ)*stages 0 row phase + ((0 : ℤ) : ℝ)*stages 1 row phase -
        ((1 : ℤ) : ℝ)*old row phase) = _
    norm_num [rate, eulerRate, Pi.smul_apply, smul_eq_mul]
  | RadauIIA =>
    fin_cases stage
    · change (((2 : ℤ) : ℝ)*dt)⁻¹ *
        (((3 : ℤ) : ℝ)*stages 0 row phase + ((1 : ℤ) : ℝ)*stages 1 row phase -
          ((4 : ℤ) : ℝ)*old row phase) = _
      norm_num [rate, radauRate, radauNumerator, Pi.smul_apply, smul_eq_mul]
    · change (((2 : ℤ) : ℝ)*dt)⁻¹ *
        (((-9 : ℤ) : ℝ)*stages 0 row phase + ((5 : ℤ) : ℝ)*stages 1 row phase -
          ((-4 : ℤ) : ℝ)*old row phase) = _
      norm_num [rate, radauRate, radauNumerator, Pi.smul_apply, smul_eq_mul]

theorem descriptor_weight (method : Method) (stage : Fin 2)
    (active : stage.val < stageCount method) :
    ((arrayAt (descriptor method).weights stage).val : ℝ) /
        ((descriptor method).denominator.val : ℝ) =
      match method with
      | .BackwardEuler => 1
      | .RadauIIA => if stage = 0 then 3/4 else 1/4 := by
  cases method with
  | BackwardEuler =>
    have zero : stage = 0 := by apply Fin.ext; simp only [stageCount] at active; omega
    subst stage
    change ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    norm_num
  | RadauIIA =>
    fin_cases stage
    · change ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = if (0 : Fin 2) = 0 then 3/4 else 1/4
      norm_num
    · change ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = if (1 : Fin 2) = 0 then 3/4 else 1/4
      norm_num

theorem node_euler (stage : Fin 2) : node .BackwardEuler stage = 1 := rfl
theorem node_radau_first : node .RadauIIA 0 = 1/3 := rfl
theorem node_radau_last : node .RadauIIA 1 = 1 := rfl

end
end Navier.FreeSurfaceResponseSource.Temporal
