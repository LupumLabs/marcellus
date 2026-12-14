import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.FootprintNative

/-! The fourth crosswind harmonic separates the footprint from point and period observations. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Aeneas Aeneas.Std
open NavierHeightFootprintSource (footprintWords footprintWords_zero)
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_injective)
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem fourthWindow : Real.sinc (((4 : ℤ) : ℝ) * Real.pi / 4) = 0 := by
  rw [show ((4 : ℤ) : ℝ) * Real.pi / 4 = Real.pi by push_cast; ring,
    Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]

private theorem fourthCrosswind (p : Parameters) (k : Wavevector) (a : PhaseVector)
    (four : k 1 = 4) (nonzero : a ≠ 0) :
    let f := fun x => height k a (p.fundamental • x)
    (quarterFootprintMetres p).mean f = 0 ∧ (∃ x, f x ≠ 0) ∧
      0 < normalizedMean p (fun x => f x ^ 2) := by
  dsimp only
  have crossWindow : Real.sinc ((k 1 : ℝ) * Real.pi / 4) = 0 := by
    rw [four, fourthWindow]
  have notOpposite : k ≠ -k := by
    intro same
    have coordinate := congrFun same 1
    change k 1 = -(k 1) at coordinate
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [quarterFootprintMetres_scale, quarterFootprint_mean_height, quarterMultiplier, crossWindow,
      mul_zero, mul_zero]
  · by_cases cosineZero : a 0 = 0
    · have sineNonzero : a 1 ≠ 0 := by
        intro sineZero
        apply nonzero
        apply PiLp.ext
        intro j
        fin_cases j <;> assumption
      refine ⟨![0, Real.pi / 8 / p.fundamental], ?_⟩
      have scaled : p.fundamental • (![0, Real.pi / 8 / p.fundamental] : Horizontal) =
          ![0, Real.pi / 8] := by
        funext j
        fin_cases j
        · simp
        · change p.fundamental * (Real.pi / 8 / p.fundamental) = Real.pi / 8
          rw [mul_div_left_comm, div_self p.fundamental_pos.ne', mul_one]
      have angleAtCross : angle k ![0, Real.pi / 8] = Real.pi / 2 := by
        simp [angle, four]
        ring
      rw [scaled, height_apply, angleAtCross, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mul_zero, zero_add, mul_one]
      exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' sineNonzero
    · refine ⟨0, ?_⟩
      rw [smul_zero, height_origin]
      exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' cosineZero
  · simp only [normalizedMean, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul,
      pow_two, patchMean_height_product, if_true, if_neg notOpposite, add_zero,
      real_inner_self_eq_norm_sq]
    simpa only [pow_two] using sq_pos_of_pos (norm_pos_iff.mpr nonzero)

theorem quarterFootprint_blind_1_4 (p : Parameters) (a : PhaseVector) (nonzero : a ≠ 0) :
    let f := fun x => height ![1, 4] a (p.fundamental • x)
    (quarterFootprintMetres p).mean f = 0 ∧ (∃ x, f x ≠ 0) ∧
      0 < normalizedMean p (fun x => f x ^ 2) :=
  fourthCrosswind p ![1, 4] a rfl nonzero

theorem quarterFootprint_blind_2_4 (p : Parameters) (a : PhaseVector) (nonzero : a ≠ 0) :
    let f := fun x => height ![2, 4] a (p.fundamental • x)
    (quarterFootprintMetres p).mean f = 0 ∧ (∃ x, f x ≠ 0) ∧
      0 < normalizedMean p (fun x => f x ^ 2) :=
  fourthCrosswind p ![2, 4] a rfl nonzero

/-- A single fourth-crosswind wave contributes exactly zero to each
native numerator group, for either sign of the origin coefficient. -/
theorem footprintWords_fourth_crosswind_zero (x : Std.I32) (origin : Radical) :
    footprintWords (footprintNumerators (Finset.univ : Finset Unit)
      (fun _ => ![x, 4#i32]) (fun _ => origin)) = ⟨0, 0⟩ := by
  let wave : FootprintWave := ![x, 4#i32]
  have fourth : footprintWavevector wave 1 = 4 := rfl
  have numerator : footprintNumerator wave origin = 0 := by
    apply realRadical_injective
    rw [map_zero]
    have weight := footprintNumerator_denotes wave origin
    rw [quarterMultiplier, fourth, fourthWindow, mul_zero, mul_zero] at weight
    simpa only [zero_mul] using (div_eq_iff (pow_ne_zero _ Real.pi_ne_zero)).mp weight
  change footprintWords (footprintNumerators Finset.univ (fun _ : Unit => wave) (fun _ => origin)) = _
  have groups : footprintNumerators Finset.univ (fun _ : Unit => wave) (fun _ => origin) = fun _ => 0 := by
    funext power
    simp [footprintNumerators, numerator]
  rw [groups, footprintWords_zero]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
