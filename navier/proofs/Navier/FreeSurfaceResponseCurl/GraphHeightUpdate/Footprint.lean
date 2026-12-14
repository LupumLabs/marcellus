import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Navier.FreeSurfaceResponse.Readout
import Navier.Semantics.FreeSurfaceFiniteFootprint

/-! The physical observer is a centered, uniformly weighted square. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open FreeSurfaceFiniteFootprint
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

def quarterFootprint : Rectangle where
  lower := fun _ => -(Real.pi / 4)
  upper := fun _ => Real.pi / 4
  positive := fun _ => by linarith [Real.pi_pos]

def quarterFootprintMetres (p : Parameters) : Rectangle where
  lower := fun _ => -(Real.pi / 4) / p.fundamental
  upper := fun _ => (Real.pi / 4) / p.fundamental
  positive := fun i => div_lt_div_of_pos_right (quarterFootprint.positive i) p.fundamental_pos

theorem quarterFootprintMetres_width (p : Parameters) (i : Fin 2) :
    (quarterFootprintMetres p).upper i - (quarterFootprintMetres p).lower i = p.period / 4 := by
  change Real.pi / 4 / p.fundamental - -(Real.pi / 4) / p.fundamental =
    ((2 * Real.pi) / p.fundamental) / 4
  ring

/-- Under the physical chart, the two length factors in the rectangle mean
cancel the two Jacobian factors. The output keeps the field's units. -/
theorem quarterFootprintMetres_scale (p : Parameters) (f : Horizontal → ℝ) :
    (quarterFootprintMetres p).mean (fun x => f (p.fundamental • x)) = quarterFootprint.mean f := by
  let k := p.fundamental
  let t := Real.pi / 4
  have hk : k ≠ 0 := p.fundamental_pos.ne'
  have scale (x y : ℝ) : k • (![x, y] : Horizontal) = ![k * x, k * y] := by
    funext i
    fin_cases i <;> rfl
  have cancel (u : ℝ) : k * (u / k) = u := by
    rw [mul_div_left_comm, div_self hk, mul_one]
  have substitution (g : ℝ → ℝ) :
      (∫ x in (-t / k)..(t / k), g (k * x)) = k⁻¹ * ∫ x in -t..t, g x := by
    simpa only [cancel, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (a := -t / k) (b := t / k) g hk
  have normalization : (t / k - -t / k)⁻¹ * k⁻¹ = (t - -t)⁻¹ := by
    rw [← sub_div, inv_div, div_eq_mul_inv, mul_comm k, mul_assoc, mul_inv_cancel₀ hk, mul_one]
  have inner (x : ℝ) := substitution (fun y => f ![k * x, y])
  change (t / k - -t / k)⁻¹ * (∫ x in (-t / k)..(t / k),
    (t / k - -t / k)⁻¹ * ∫ y in (-t / k)..(t / k), f (k • ![x, y])) =
      (t - -t)⁻¹ * ∫ x in -t..t, (t - -t)⁻¹ * ∫ y in -t..t, f ![x, y]
  simp_rw [scale, inner, ← mul_assoc, normalization]
  rw [substitution (fun x => (t - -t)⁻¹ * ∫ y in -t..t, f ![x, y]),
    ← mul_assoc, normalization]

theorem quarter_sinWindow (n : ℤ) :
    sinWindow n (-(Real.pi / 4)) (Real.pi / 4) = 0 := by
  by_cases zero : n = 0
  · subst n
    exact sinWindow_zero _ _
  rw [sinWindow_nonzero n zero, mul_neg, Real.cos_neg, sub_self, zero_div]

theorem quarter_cosWindow (n : ℤ) :
    cosWindow n (-(Real.pi / 4)) (Real.pi / 4) = Real.sinc ((n : ℝ) * Real.pi / 4) := by
  by_cases zero : n = 0
  · subst n
    simpa [quarterFootprint] using cosWindow_zero (quarterFootprint.positive 0)
  let t := (n : ℝ) * Real.pi / 4
  have nonzero : (n : ℝ) ≠ 0 := by exact_mod_cast zero
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero nonzero Real.pi_ne_zero) (by norm_num)
  have argument : (n : ℝ) * (Real.pi / 4) = t := by dsimp [t]; ring
  have width : (Real.pi / 4 - -(Real.pi / 4)) * (n : ℝ) = 2 * t := by dsimp [t]; ring
  rw [cosWindow_nonzero n zero, mul_neg, Real.sin_neg, argument, width, Real.sinc_of_ne_zero ht]
  field_simp [ht]
  ring

def quarterMultiplier (k : Wavevector) : ℝ :=
  Real.sinc ((k 0 : ℝ) * Real.pi / 4) * Real.sinc ((k 1 : ℝ) * Real.pi / 4)

theorem height_origin (k : Wavevector) (a : PhaseVector) :
    height k a 0 = Real.sqrt 2 * a 0 := by
  simp [height_apply, angle]

theorem quarterFootprint_mean_height (k : Wavevector) (a : PhaseVector) :
    quarterFootprint.mean (height k a) = height k a 0 * quarterMultiplier k := by
  rw [mean_height, height_origin]
  simp [heightFunctional, FreeSurfaceFiniteFootprint.moment, quarterFootprint, quarterMultiplier, quarter_sinWindow,
    quarter_cosWindow, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem quarterFootprintMetres_bandHeight {ι : Type*} [Fintype ι]
    (p : Parameters) (band : Band ι) (a : ι → PhaseVector) :
    (quarterFootprintMetres p).mean (fun x => bandHeight band a (p.fundamental • x)) =
      ∑ i, height (band.frequency i).wavevector (a i) 0 * quarterMultiplier (band.frequency i).wavevector := by
  rw [quarterFootprintMetres_scale]
  unfold bandHeight
  rw [Rectangle.mean_sum _ _ _ (fun i _ => height_continuous (band.frequency i).wavevector (a i))]
  simp only [quarterFootprint_mean_height]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
