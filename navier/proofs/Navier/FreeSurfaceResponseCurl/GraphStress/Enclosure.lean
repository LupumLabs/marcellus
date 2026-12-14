import Navier.FreeSurfaceResponseCurl.GraphStress.NormBounds
import Navier.FreeSurfaceResponseCurl.GraphStress.SpectrumCaps
import Navier.FreeSurfaceResponseCurl.GraphStress.SpectrumNorm

/-! The exact receipt operands supply continuous numerator fields and the
rational uniform slope bound needed by the physical traction allowances. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress.Operands

open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def normalAllowance (o : Operands) : ℝ :=
  (o.slopeCap : ℝ) ^ 3 * (normRMS o.p (fun x => (o.physicalFields x).normalViscous) +
    (35 * o.p.physical.1.surfaceTension / 16) * normRMS o.p (fun x => (o.physicalFields x).curvature) +
    5 / 16 * normRMS o.p (fun x => (o.physicalFields x).normalApplied))

def tangentAllowance (o : Operands) : ℝ :=
  (o.slopeCap : ℝ) ^ 3 * (tangentRMS o.p (fun x => (o.physicalFields x).tangentViscous) +
    5 / 16 * tangentRMS o.p (fun x => (o.physicalFields x).tangentApplied))

private theorem slopeSquare_continuous (o : Operands) :
    Continuous (fun x => slopeSquare (o.slope x)) := continuous_of_values o.p o.value_slopeSquare

theorem curvature_eq_graph_divergence (o : Operands) (x : Horizontal) :
    curvature (o.slope x) (o.hessian x) = ∑ j : Fin 2, horizontalPartial
      (fun y => o.slope y j * invSqrt (slopeSquare (o.slope y))) x j := by
  apply curvature_eq_divergence o.graph ?_ x
  intro j
  simp only [heightGradient, graph, GraphFlux.Operands.graph, physicalHeight_horizontalPartial]
  exact (GraphFlux.physicalHeight_smooth _ _).differentiable (by simp)

private theorem normal_with_reference (o : Operands) (flat : Horizontal → ℝ) (hf : Continuous flat) :
    |normRMS o.p (fun x => o.exactNormal x - flat x) -
      normRMS o.p (fun x => (o.physicalFields x).normalFull - flat x)| ≤ o.normalAllowance := by
  let q (x : Horizontal) := slopeSquare (o.slope x)
  let base (x : Horizontal) := o.base (o.graph x) x
  let U (x : Horizontal) := (o.physicalFields x).normalViscous
  let C (x : Horizontal) := (o.physicalFields x).curvature
  let L (x : Horizontal) := (o.physicalFields x).normalApplied
  let γ := o.p.physical.1.surfaceTension
  have hBase : Continuous base := continuous_of_values o.p (fun x =>
    o.value_base o.volume.chart (o.graph x) x (o.volume.value_chart o.p rfl x))
  have hU : Continuous U := continuous_of_values o.p (fun x =>
    congrArg StressFields.normalViscous (o.value_spectra x))
  have hC : Continuous C := continuous_of_values o.p (fun x =>
    congrArg StressFields.curvature (o.value_spectra x))
  have hL : Continuous L := continuous_of_values o.p (fun x =>
    congrArg StressFields.normalApplied (o.value_spectra x))
  have bound := normalRMS_value_error o.p q base U (fun x => γ * C x) L flat (o.slopeCap : ℝ)
    o.slopeSquare_continuous hBase hU (hC.const_mul γ) hL hf
    (fun x => ⟨slopeSquare_nonneg _, o.slopeSquare_le x⟩)
  rw [normRMS_scale, abs_of_nonneg o.p.physical.2.surfaceTension.le] at bound
  calc
    _ ≤ (o.slopeCap : ℝ) ^ 3 * (normRMS o.p U + 35 / 16 * (γ * normRMS o.p C) +
        5 / 16 * normRMS o.p L) := bound
    _ = o.normalAllowance := by unfold normalAllowance U C L γ; ring

private theorem tangent_with_reference (o : Operands) (flat : Horizontal → Vector) (hf : Continuous flat) :
    |tangentRMS o.p (fun x => o.exactTangent x - flat x) -
      tangentRMS o.p (fun x => (o.physicalFields x).tangentFull - flat x)| ≤ o.tangentAllowance := by
  let U (x : Horizontal) := (o.physicalFields x).tangentViscous
  let L (x : Horizontal) := (o.physicalFields x).tangentApplied
  have hU : Continuous U := continuous_pi (fun i => continuous_of_values o.p (fun x =>
    congrArg (fun a => a.tangentViscous i) (o.value_spectra x)))
  have hL : Continuous L := continuous_pi (fun i => continuous_of_values o.p (fun x =>
    congrArg (fun a => a.tangentApplied i) (o.value_spectra x)))
  exact tangentRMS_value_error o.p (fun x => slopeSquare (o.slope x)) U L flat (o.slopeCap : ℝ)
    o.slopeSquare_continuous hU hL hf (fun x => ⟨slopeSquare_nonneg _, o.slopeSquare_le x⟩)

theorem normalRMS_full_le_error (o : Operands) :
    |normRMS o.p o.exactNormal - normRMS o.p (fun x => (o.physicalFields x).normalFull)| ≤
      o.normalAllowance := by
  simpa only [sub_zero] using o.normal_with_reference (fun _ => 0) continuous_const

theorem normalRMS_difference_le_error (o : Operands) :
    |normRMS o.p (fun x => o.exactNormal x - (o.physicalFields x).normalFlat) -
      normRMS o.p (fun x => (o.physicalFields x).normalDifference)| ≤ o.normalAllowance :=
  o.normal_with_reference _ (continuous_of_values o.p (fun x =>
    congrArg StressFields.normalFlat (o.value_spectra x)))

theorem tangentRMS_full_le_error (o : Operands) :
    |tangentRMS o.p o.exactTangent - tangentRMS o.p (fun x => (o.physicalFields x).tangentFull)| ≤
      o.tangentAllowance := by
  simpa only [sub_zero] using o.tangent_with_reference (fun _ => 0) continuous_const

theorem tangentRMS_difference_le_error (o : Operands) :
    |tangentRMS o.p (fun x => o.exactTangent x - (o.physicalFields x).tangentFlat) -
      tangentRMS o.p (fun x => (o.physicalFields x).tangentDifference)| ≤ o.tangentAllowance :=
  o.tangent_with_reference _ (continuous_pi (fun i => continuous_of_values o.p (fun x =>
    congrArg (fun a => a.tangentFlat i) (o.value_spectra x))))

end
end Navier.FreeSurfaceResponseCurl.GraphStress.Operands
