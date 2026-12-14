import Navier.FreeSurfaceGeometrySource.AdmissionGraph
import Navier.FreeSurfaceGeometrySource.WaveBounds

/-! Global slope bounds for the exact original-word three-mode graph. The
checked L1 wavevector budget dominates its Euclidean gradient norm. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SlopeBounds

open free_surface.geometry Arithmetic
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

theorem mode_slope_bound {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (mode : Fin 3) (axis : Fin 2) (x y : ℝ) :
    |Meaning.modeSlope graph mode axis x y| * scale ≤
      (Arrays.at3 graph.amplitudes mode).val * Meaning.wavenumber graph *
        ((arrayWord (Meaning.wave mode) axis).val : ℝ) := by
  have signs := Arrays.waves_nonnegative mode
  have waveNonnegative : (0 : ℝ) ≤ (arrayWord (Meaning.wave mode) axis).val := by
    fin_cases axis
    · exact_mod_cast signs.1
    · exact_mod_cast signs.2
  have angularBound := (WaveBounds.angular_derivative_bound graph mode x y).trans
    (sound.amplitude_bounds mode)
  have scaled := mul_le_mul_of_nonneg_right angularBound scale_pos.le
  have coefficientBound :
      |Meaning.coefficient graph mode 1*(Real.sqrt 2*Real.cos (Meaning.angle graph mode x y))-
        Meaning.coefficient graph mode 0*(Real.sqrt 2*Real.sin (Meaning.angle graph mode x y))| * scale ≤
      (Arrays.at3 graph.amplitudes mode).val := by
    exact scaled.trans_eq (by field_simp [ne_of_gt scale_pos])
  calc
    |Meaning.modeSlope graph mode axis x y| * scale =
        (|Meaning.coefficient graph mode 1*(Real.sqrt 2*Real.cos (Meaning.angle graph mode x y))-
          Meaning.coefficient graph mode 0*(Real.sqrt 2*Real.sin (Meaning.angle graph mode x y))| * scale) *
          Meaning.wavenumber graph * ((arrayWord (Meaning.wave mode) axis).val : ℝ) := by
      rw [Meaning.modeSlope, abs_mul, abs_mul, abs_of_nonneg sound.k0_positive.le,
        abs_of_nonneg waveNonnegative]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right coefficientBound sound.k0_positive.le) waveNonnegative

private theorem abs_three (a b c : ℝ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

theorem slope_l1_bound {graph : Graph} (sound : AdmissionGraph.Sound graph) (x y : ℝ) :
    (|Meaning.slope graph 0 x y|+|Meaning.slope graph 1 x y|) * scale ≤ graph.slope.val := by
  have firstTriangle := mul_le_mul_of_nonneg_right
    (abs_three (Meaning.modeSlope graph 0 0 x y) (Meaning.modeSlope graph 1 0 x y)
      (Meaning.modeSlope graph 2 0 x y)) scale_pos.le
  have secondTriangle := mul_le_mul_of_nonneg_right
    (abs_three (Meaning.modeSlope graph 0 1 x y) (Meaning.modeSlope graph 1 1 x y)
      (Meaning.modeSlope graph 2 1 x y)) scale_pos.le
  have mode00 := mode_slope_bound sound 0 0 x y
  have mode01 := mode_slope_bound sound 0 1 x y
  have mode10 := mode_slope_bound sound 1 0 x y
  have mode11 := mode_slope_bound sound 1 1 x y
  have mode20 := mode_slope_bound sound 2 0 x y
  have mode21 := mode_slope_bound sound 2 1 x y
  norm_num [Meaning.wave, Arrays.at3, free_surface.response.WAVES, arrayWord, Array.make] at mode00 mode01 mode10 mode11 mode20 mode21
  have budget := sound.slope_budget
  norm_num [Arrays.at3] at budget
  unfold Meaning.slope
  nlinarith only [firstTriangle, secondTriangle, mode00, mode01, mode10, mode11, mode20, mode21, budget]

theorem slope_budget_nonnegative {graph : Graph} (sound : AdmissionGraph.Sound graph) :
    0 ≤ (graph.slope.val : ℝ)/scale := by
  have bound := slope_l1_bound sound 0 0
  exact div_nonneg ((mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) scale_pos.le).trans bound)
    scale_pos.le

theorem slope_profile_bound {graph : Graph} (sound : AdmissionGraph.Sound graph) :
    (graph.slope.val : ℝ)/scale ≤ 3/20 := by
  have profile : (graph.slope.val : ℝ) ≤ 42221246506598 := by exact_mod_cast sound.slope_profile
  norm_num [scale] at *
  linarith

#print axioms mode_slope_bound
#print axioms slope_l1_bound
#print axioms slope_budget_nonnegative
#print axioms slope_profile_bound

end
end Navier.FreeSurfaceGeometrySource.SlopeBounds
