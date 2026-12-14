import Navier.Semantics.Erfc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The Gaussian envelope and its exact primitive on the reserved mass range. -/

namespace Navier.Semantics.DriftDepthMonotone

open Real Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-- Unit half-line Gaussian density in the rescaled depth. -/
def density (r : ℝ) : ℝ := 2 / √π * exp (-r ^ 2)

/-- The cumulative mass of the unit half-line Gaussian. -/
def erf (r : ℝ) : ℝ := 1 - Erfc.erfc r

theorem density_pos (r : ℝ) : 0 < density r := by
  unfold density
  positivity

theorem hasStrictDerivAt_erf (r : ℝ) : HasStrictDerivAt erf (density r) r := by
  have strict : HasStrictDerivAt Erfc.gaussPart (exp (-r ^ 2)) r :=
    Erfc.continuous_gauss.integral_hasStrictDerivAt 0 r
  have hd := strict.const_mul (2 / √π)
  have formula : erf = fun r => 2 / √π * Erfc.gaussPart r := by
    funext x
    simp [erf, Erfc.erfc]
  rw [formula]
  exact hd

theorem erf_zero : erf 0 = 0 := by simp [erf, Erfc.erfc_zero]

theorem continuous_erf : Continuous erf := continuous_iff_continuousAt.2
  fun r => (hasStrictDerivAt_erf r).hasDerivAt.continuousAt

theorem strictMono_erf : StrictMono erf := strictMono_of_deriv_pos fun r => by
  rw [(hasStrictDerivAt_erf r).hasDerivAt.deriv]
  exact density_pos r

theorem tendsto_erf : Tendsto erf atTop (𝓝 1) := by
  change Tendsto (fun x => 1 - Erfc.erfc x) atTop (𝓝 1)
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub Erfc.tendsto_erfc)

theorem exists_erf {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    ∃ r, 0 ≤ r ∧ erf r = w := by
  obtain ⟨b, hb⟩ := ((tendsto_erf.eventually_const_lt upper).and (eventually_ge_atTop 0)).exists
  have inside : w ∈ Icc (erf 0) (erf b) := ⟨by simpa only [erf_zero] using w₀, hb.1.le⟩
  obtain ⟨r, hr, equal⟩ := intermediate_value_Icc hb.2 continuous_erf.continuousOn inside
  exact ⟨r, hr.1, equal⟩

/-- The total inverse is used only on the image of erf. -/
def gaussianRadius : ℝ → ℝ := Function.invFun erf

theorem gaussianRadius_erf (r : ℝ) : gaussianRadius (erf r) = r :=
  Function.leftInverse_invFun strictMono_erf.injective r

theorem erf_gaussianRadius {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    erf (gaussianRadius w) = w := by
  obtain ⟨r, _, rfl⟩ := exists_erf w₀ upper
  rw [gaussianRadius_erf]

theorem gaussianRadius_nonneg {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    0 ≤ gaussianRadius w := by
  obtain ⟨r, r₀, rfl⟩ := exists_erf w₀ upper
  rwa [gaussianRadius_erf]

theorem gaussianRadius_zero : gaussianRadius 0 = 0 := by
  simpa only [erf_zero] using gaussianRadius_erf 0

theorem hasDerivAt_gaussianRadius {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    HasDerivAt gaussianRadius (density (gaussianRadius w))⁻¹ w := by
  have inverse := (hasStrictDerivAt_erf (gaussianRadius w)).to_local_left_inverse
    (density_pos (gaussianRadius w)).ne'
    (Eventually.of_forall gaussianRadius_erf)
  simpa only [erf_gaussianRadius w₀ upper] using inverse.hasDerivAt

/-- The Gaussian product of dimensionless depth and local density. -/
def envelope (w : ℝ) : ℝ := gaussianRadius w * density (gaussianRadius w)

def envelopePrime (w : ℝ) : ℝ := 1 - 2 * gaussianRadius w ^ 2

def envelopeSecond (w : ℝ) : ℝ := -4 * gaussianRadius w / density (gaussianRadius w)

def injectionFactor (w : ℝ) : ℝ := envelope w + (1 - w) * envelopePrime w

/-- The exact primitive on the Gaussian cumulative mass scale. -/
def primitive (w : ℝ) : ℝ := (1 - exp (-2 * gaussianRadius w ^ 2)) / π

private theorem hasDerivAt_density (r : ℝ) :
    HasDerivAt density (-2 * r * density r) r := by
  have hr := (((hasDerivAt_pow 2 r).neg).exp).const_mul (2 / √π)
  refine hr.congr_deriv ?_
  unfold density
  norm_num
  ring

theorem hasDerivAt_envelope {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    HasDerivAt envelope (envelopePrime w) w := by
  let r := gaussianRadius w
  have hr := hasDerivAt_gaussianRadius w₀ upper
  have hd := hr.mul ((hasDerivAt_density r).comp w hr)
  refine hd.congr_deriv ?_
  dsimp only [envelopePrime, r, Function.comp_apply]
  field_simp [(density_pos (gaussianRadius w)).ne']
  ring

theorem hasDerivAt_envelopePrime {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    HasDerivAt envelopePrime (envelopeSecond w) w := by
  have hd := (((hasDerivAt_gaussianRadius w₀ upper).pow 2).const_mul 2).const_sub 1
  refine hd.congr_deriv ?_
  simp only [envelopeSecond, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem envelope_zero : envelope 0 = 0 := by simp [envelope, gaussianRadius_zero]

theorem envelope_nonneg {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) : 0 ≤ envelope w :=
  mul_nonneg (gaussianRadius_nonneg w₀ upper) (density_pos _).le

theorem envelopePrime_le (w : ℝ) : envelopePrime w ≤ 1 := by unfold envelopePrime; nlinarith

theorem envelopeSecond_nonpos {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) : envelopeSecond w ≤ 0 := by
  unfold envelopeSecond
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [gaussianRadius_nonneg w₀ upper]) (density_pos _).le

theorem envelope_identity (w : ℝ) :
    envelope w * envelopeSecond w = 2 * (envelopePrime w - 1) := by
  unfold envelope envelopeSecond envelopePrime
  field_simp [(density_pos (gaussianRadius w)).ne']
  ring

/-- The injection term has its favorable sign even when the envelope decreases. -/
theorem injectionFactor_nonneg {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) : 0 ≤ injectionFactor w := by
  let r := gaussianRadius w
  have r₀ : 0 ≤ r := gaussianRadius_nonneg w₀ upper
  have tail : 1 - w = Erfc.erfc r := by
    have hr := erf_gaussianRadius w₀ upper
    unfold erf at hr
    linarith
  rw [injectionFactor, tail]
  by_cases sign : 0 ≤ envelopePrime w
  · exact add_nonneg (envelope_nonneg w₀ upper) (mul_nonneg (Erfc.erfc_nonneg _) sign)
  have positive : 0 < r := by
    by_contra! hr
    have rz : r = 0 := le_antisymm hr r₀
    exact sign (by unfold envelopePrime; change 0 ≤ 1 - 2 * r ^ 2; rw [rz]; norm_num)
  have mills := Erfc.erfc_le_mills positive
  have reduced : 2 * r ^ 2 * Erfc.erfc r ≤ envelope w := by
    refine (mul_le_mul_of_nonneg_left mills (by positivity)).trans_eq ?_
    change 2 * r ^ 2 * (exp (-r ^ 2) / (√π * r)) = r * density r
    unfold density
    field_simp [positive.ne', (Real.sqrt_pos.2 pi_pos).ne']
  change 0 ≤ envelope w + Erfc.erfc r * (1 - 2 * r ^ 2)
  linarith only [reduced, Erfc.erfc_nonneg r]

theorem primitive_zero : primitive 0 = 0 := by simp [primitive, gaussianRadius_zero]

theorem primitive_le (w : ℝ) : primitive w ≤ 1 / π :=
  div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) pi_pos.le

theorem hasDerivAt_primitive {w : ℝ} (w₀ : 0 ≤ w) (upper : w < 1) :
    HasDerivAt primitive (envelope w) w := by
  let r := gaussianRadius w
  have hr := hasDerivAt_gaussianRadius w₀ upper
  have hd := ((((hr.pow 2).const_mul (-2)).exp).const_sub 1).div_const π
  refine hd.congr_deriv ?_
  change -(exp (-2 * r ^ 2) * (-2 * (2 * r ^ 1 * (density r)⁻¹))) / π = r * density r
  have sq : (√π) ^ 2 = π := Real.sq_sqrt pi_pos.le
  rw [show -2 * r ^ 2 = -(r ^ 2) + -(r ^ 2) by ring, exp_add]
  unfold density
  field_simp [(exp_pos (-(r ^ 2))).ne', (Real.sqrt_pos.2 pi_pos).ne', pi_ne_zero]
  ring_nf
  rw [sq]

end

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.hasDerivAt_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.hasDerivAt_envelope

/-- info: 'Navier.Semantics.DriftDepthMonotone.hasDerivAt_envelopePrime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.hasDerivAt_envelopePrime

/-- info: 'Navier.Semantics.DriftDepthMonotone.envelope_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.envelope_identity

/-- info: 'Navier.Semantics.DriftDepthMonotone.injectionFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.injectionFactor_nonneg

/-- info: 'Navier.Semantics.DriftDepthMonotone.hasDerivAt_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.hasDerivAt_primitive
