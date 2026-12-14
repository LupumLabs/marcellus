import Navier.Stokes3Analytic.TransientGain.SparseForm
import Navier.Stokes3FrameInitCapture.FrameValuesArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Outward products for the positive convection and the subtracted diffusion. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Navier.Stokes3Analytic.TransientGain

open Navier.Stokes3FrameInitCapture
open FrameValuesArithmetic (Words narrowEndpoint valueCap)

private def piWords : Words := Array.make 2#usize [884279535034383#i128, 884279816509360#i128]
private def piSquareWords : Words := Array.make 2#usize [2778045513027737#i128, 2778047281587090#i128]
private def convectionWords : Words := Array.make 2#usize [4385573957038#i128, 4385573957039#i128]
private def diffusionWords : Words := Array.make 2#usize [136875395717#i128, 136875395718#i128]

private theorem piWords_contains : PhaseNormalization.Contains piWords Real.pi := by
  change (884279535034383 : ℝ) / 281474976710656 ≤ Real.pi ∧
    Real.pi ≤ (884279816509360 : ℝ) / 281474976710656
  exact ⟨(show (884279535034383 : ℝ) / 281474976710656 ≤ 3.141592 by norm_num).trans
      Real.pi_gt_d6.le,
    Real.pi_lt_d6.le.trans (by norm_num)⟩

private theorem piSquareWords_contains : PhaseNormalization.Contains piSquareWords (Real.pi ^ 2) := by
  change (2778045513027737 : ℝ) / 281474976710656 ≤ Real.pi ^ 2 ∧
    Real.pi ^ 2 ≤ (2778047281587090 : ℝ) / 281474976710656
  exact ⟨(show (2778045513027737 : ℝ) / 281474976710656 ≤ (3.141592 : ℝ) ^ 2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2),
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2).trans (by norm_num)⟩

private theorem convectionWords_contains :
    PhaseNormalization.Contains convectionWords (trialConvectionCoefficient : ℝ) := by
  change (4385573957038 : ℝ) / 281474976710656 ≤ (trialConvectionCoefficient : ℝ) ∧
    (trialConvectionCoefficient : ℝ) ≤ (4385573957039 : ℝ) / 281474976710656
  rw [trialConvectionCoefficient_eq]
  norm_num

private theorem diffusionWords_contains :
    PhaseNormalization.Contains diffusionWords (witnessDiffusionCoefficient : ℝ) := by
  change (136875395717 : ℝ) / 281474976710656 ≤ (witnessDiffusionCoefficient : ℝ) ∧
    (witnessDiffusionCoefficient : ℝ) ≤ (136875395718 : ℝ) / 281474976710656
  rw [witnessDiffusionCoefficient_eq]
  norm_num

private theorem rounded_product (x y : Words) (a b : ℝ) (lower upper : ℤ)
    (xBound : FrameValuesArithmetic.Absolute x valueCap)
    (yBound : FrameValuesArithmetic.Absolute y PhaseNormalization.scale)
    (xContains : PhaseNormalization.Contains x a) (yContains : PhaseNormalization.Contains y b)
    (lowerWord : FrameValuesArithmetic.lowerProduct x y / PhaseNormalization.scale = lower)
    (upperWord : -(-FrameValuesArithmetic.upperProduct x y / PhaseNormalization.scale) = upper) :
    ∃ product rounded out, row.kernel.product x y = ok product ∧
      row.kernel.rounded product = ok rounded ∧ row.narrow rounded = ok (.Ok out) ∧
      (narrowEndpoint out 0).val = lower ∧ (narrowEndpoint out 1).val = upper ∧
      FrameValuesArithmetic.NarrowContains out (a * b) := by
  obtain ⟨p, pCall, pLow, pHigh, pBound⟩ := FrameValuesArithmetic.product_returns x y xBound yBound
  obtain ⟨r, rCall, rLow, rHigh, rBound⟩ := FrameValuesArithmetic.rounded_returns p pBound
  obtain ⟨out, nCall, nLow, nHigh, _⟩ := FrameValuesArithmetic.Internal.narrow_returns r rBound
  have hwide := FrameValuesArithmetic.product_contains x y p a b xContains yContains pLow pHigh
  have hround := FrameValuesArithmetic.rounded_contains p r (a * b) rLow rHigh hwide
  exact ⟨p, r, out, pCall, rCall, nCall, by rw [nLow, rLow, pLow, lowerWord],
    by rw [nHigh, rHigh, pHigh, upperWord],
    by simpa only [FrameValuesArithmetic.NarrowContains, PhaseNormalization.Contains, nLow, nHigh] using hround⟩

/-- Actual successful Q48 source calls for the convection product. -/
theorem convection_product_source :
    ∃ product rounded out, row.kernel.product piWords convectionWords = ok product ∧
      row.kernel.rounded product = ok rounded ∧ row.narrow rounded = ok (.Ok out) ∧
      (narrowEndpoint out 0).val = 13777684058838 ∧ (narrowEndpoint out 1).val = 13777688444417 ∧
      FrameValuesArithmetic.NarrowContains out (Real.pi * (trialConvectionCoefficient : ℝ)) := by
  refine rounded_product _ _ _ _ _ _ ?_ ?_ piWords_contains convectionWords_contains ?_ ?_
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

/-- Actual successful Q48 source calls for the diffusion product. -/
theorem diffusion_product_source :
    ∃ product rounded out, row.kernel.product piSquareWords diffusionWords = ok product ∧
      row.kernel.rounded product = ok rounded ∧ row.narrow rounded = ok (.Ok out) ∧
      (narrowEndpoint out 0).val = 1350905445873 ∧ (narrowEndpoint out 1).val = 1350906305897 ∧
      FrameValuesArithmetic.NarrowContains out (Real.pi ^ 2 * (witnessDiffusionCoefficient : ℝ)) := by
  refine rounded_product _ _ _ _ _ _ ?_ ?_ piSquareWords_contains diffusionWords_contains ?_ ?_
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

/-- Subtract the upper diffusion word from the lower convection word. -/
theorem principal_product_form_lower :
    (12426777752941 / 281474976710656 : ℝ) ≤
      Real.pi * (trialConvectionCoefficient : ℝ) - Real.pi ^ 2 * (witnessDiffusionCoefficient : ℝ) := by
  obtain ⟨_, _, _, _, _, _, convLow, _, convContains⟩ := convection_product_source
  obtain ⟨_, _, _, _, _, _, _, diffHigh, diffContains⟩ := diffusion_product_source
  have hc := convContains.1
  have hd := diffContains.2
  rw [convLow] at hc
  rw [diffHigh] at hd
  change (13777684058838 : ℝ) / 281474976710656 ≤ _ at hc
  change _ ≤ (1350906305897 : ℝ) / 281474976710656 at hd
  linarith only [hc, hd]

end Navier.Stokes3Analytic.TransientGain
