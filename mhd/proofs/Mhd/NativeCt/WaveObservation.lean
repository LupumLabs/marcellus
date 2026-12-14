import Mhd.NativeCt.TwoFluidWaveValidity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Gauss density correction and the signed magnetic observation

The pressure calculation is for arbitrary complex density corrections. The
sign control uses synthetic observations in right-handed laboratory axes,
with wave axis `+z` and a common positive signed frequency.
-/

namespace Mhd.WaveObservation

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Complex (I)
open InnerProductSpace

def weightedDensity (ai ae : ℝ) (n : ℂ × ℂ) : ℂ :=
  (ai : ℂ) * n.1 + (ae : ℂ) * n.2

def pressureCorrectionCost (ai ae : ℝ) (δ : ℂ × ℂ) : ℝ :=
  ai * Complex.normSq δ.1 + ae * Complex.normSq δ.2

/-- The ion and electron corrections for a prescribed charge-density difference. -/
def gaussCorrection (ai ae : ℝ) (d : ℂ) : ℂ × ℂ :=
  ((ae : ℂ) * d / ((ai : ℂ) + ae), -(ai : ℂ) * d / ((ai : ℂ) + ae))

/-- Add the Gauss correction to a single common fractional density. -/
def gaussDensities (ai ae : ℝ) (n d : ℂ) : ℂ × ℂ :=
  (n, n) + gaussCorrection ai ae d

theorem gaussCorrection_constraints {ai ae : ℝ} (hA : ai + ae ≠ 0) (d : ℂ) :
    (gaussCorrection ai ae d).1 - (gaussCorrection ai ae d).2 = d ∧
      weightedDensity ai ae (gaussCorrection ai ae d) = 0 := by
  have hC : (ai : ℂ) + ae ≠ 0 := by exact_mod_cast hA
  constructor <;> dsimp [gaussCorrection, weightedDensity] <;> field_simp [hC] <;> ring

/-- Gauss' prescribed difference is obtained while preserving the common
pressure-weighted density. -/
theorem gaussDensities_constraints {ai ae : ℝ} (hi : 0 < ai) (he : 0 < ae) (n d : ℂ) :
    (gaussDensities ai ae n d).1 - (gaussDensities ai ae n d).2 = d ∧
      weightedDensity ai ae (gaussDensities ai ae n d) = ((ai : ℂ) + ae) * n := by
  obtain ⟨hd, hw⟩ := gaussCorrection_constraints (add_pos hi he).ne' d
  constructor
  · simp only [gaussDensities, Prod.fst_add, Prod.snd_add]
    linear_combination hd
  · simp only [gaussDensities, weightedDensity, Prod.fst_add, Prod.snd_add] at *
    linear_combination hw

/-- The energy splits into a prescribed charge cost and a nonnegative common
density cost when the pressure slopes are positive. -/
theorem pressureCorrectionCost_split {ai ae : ℝ} (hA : ai + ae ≠ 0) (δ : ℂ × ℂ) :
    pressureCorrectionCost ai ae δ =
      ai * ae / (ai + ae) * Complex.normSq (δ.1 - δ.2) +
        Complex.normSq (weightedDensity ai ae δ) / (ai + ae) := by
  simp only [pressureCorrectionCost, weightedDensity, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hA]
  ring

/-- The change in the pressure norm of the full density occurs entirely in
the charge component. -/
theorem gaussDensities_pressure_increment {ai ae : ℝ} (hi : 0 < ai) (he : 0 < ae) (n d : ℂ) :
    pressureCorrectionCost ai ae (gaussDensities ai ae n d) =
      (ai + ae) * Complex.normSq n + ai * ae / (ai + ae) * Complex.normSq d := by
  have hA := (add_pos hi he).ne'
  obtain ⟨hd, hw⟩ := gaussDensities_constraints hi he n d
  rw [pressureCorrectionCost_split hA, hd, hw, Complex.normSq_mul, ← Complex.ofReal_add,
    Complex.normSq_ofReal]
  field_simp [hA]
  ring

theorem gaussCorrection_cost {ai ae : ℝ} (hi : 0 < ai) (he : 0 < ae) (d : ℂ) :
    pressureCorrectionCost ai ae (gaussCorrection ai ae d) =
      ai * ae / (ai + ae) * Complex.normSq d := by
  have hA := (add_pos hi he).ne'
  obtain ⟨hd, hw⟩ := gaussCorrection_constraints hA d
  rw [pressureCorrectionCost_split hA, hd, hw, Complex.normSq_zero, zero_div, add_zero]

private theorem density_ext {ai ae : ℝ} (hA : ai + ae ≠ 0) {u v : ℂ × ℂ}
    (hd : u.1 - u.2 = v.1 - v.2) (hw : weightedDensity ai ae u = weightedDensity ai ae v) :
    u = v := by
  have hC : (ai : ℂ) + ae ≠ 0 := by exact_mod_cast hA
  unfold weightedDensity at hw
  apply Prod.ext
  · exact mul_left_cancel₀ hC (by linear_combination hw + (ae : ℂ) * hd)
  · exact mul_left_cancel₀ hC (by linear_combination hw - (ai : ℂ) * hd)

/-- Among all complex pairs with difference `d`, the Gauss correction is the
unique minimizer of the positive pressure cost. -/
theorem gaussCorrection_unique_minimum {ai ae : ℝ} (hi : 0 < ai) (he : 0 < ae)
    (d : ℂ) (δ : ℂ × ℂ) (hd : δ.1 - δ.2 = d) :
    ai * ae / (ai + ae) * Complex.normSq d ≤ pressureCorrectionCost ai ae δ ∧
      (pressureCorrectionCost ai ae δ = ai * ae / (ai + ae) * Complex.normSq d ↔
        δ = gaussCorrection ai ae d) := by
  have hA : 0 < ai + ae := add_pos hi he
  rw [pressureCorrectionCost_split hA.ne', hd]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (Complex.normSq_nonneg _) hA.le)
  · obtain ⟨hg, hw⟩ := gaussCorrection_constraints hA.ne' d
    constructor
    · intro h
      have hz : Complex.normSq (weightedDensity ai ae δ) / (ai + ae) = 0 := by linarith only [h]
      have hδ := Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hA.ne')
      exact density_ext hA.ne' (hd.trans hg.symm) (hδ.trans hw.symm)
    · rintro rfl
      simp [hw]

section StateLift

open TwoFluidWaveValidity (Parameters RealVector State state dot constraints ni ne magnetic electric)

/-- Insert the corrected densities into the full physical state at the given
velocity and field amplitudes. -/
def gaussLift (p : Parameters) (k : RealVector) (n : ℂ)
    (ui ue b E : TwoFluidWaveValidity.Vector) : State :=
  let d := I * (p.alpha : ℂ) ^ 2 * dot k E
  let densities := gaussDensities p.ai p.ae n d
  state densities.1 densities.2 ui ue b E

/-- With transverse magnetic data, the lift satisfies both native constraints
and uniquely minimizes the pressure cost of the required density correction. -/
theorem gaussLift_admissible (p : Parameters) (k : RealVector) (n : ℂ)
    (ui ue b E : TwoFluidWaveValidity.Vector) (hb : dot k b = 0) :
    let d := I * (p.alpha : ℂ) ^ 2 * dot k E
    let x := gaussLift p k n ui ue b E
    let δ := (ni x - n, ne x - n)
    constraints p k x = 0 ∧
    TwoFluidWaveValidity.ui x = ui ∧ TwoFluidWaveValidity.ue x = ue ∧
    magnetic x = b ∧ electric x = E ∧
    weightedDensity p.ai p.ae (ni x, ne x) = ((p.ai : ℂ) + p.ae) * n ∧
    pressureCorrectionCost p.ai p.ae δ =
      p.ai * p.ae / (p.ai + p.ae) * Complex.normSq d ∧
    ∀ η : ℂ × ℂ, η.1 - η.2 = d →
      pressureCorrectionCost p.ai p.ae δ ≤ pressureCorrectionCost p.ai p.ae η ∧
      (pressureCorrectionCost p.ai p.ae η = pressureCorrectionCost p.ai p.ae δ ↔ η = δ) := by
  intro d x δ
  obtain ⟨hd, hw⟩ := gaussDensities_constraints p.ai_pos p.ae_pos n d
  have hc : constraints p k x = 0 := by
    have hcharge : d - (gaussDensities p.ai p.ae n d).1 + (gaussDensities p.ai p.ae n d).2 = 0 := by
      linear_combination -hd
    change (dot k b, d - (gaussDensities p.ai p.ae n d).1 + (gaussDensities p.ai p.ae n d).2) = (0, 0)
    rw [hb, hcharge]
  have hδ : δ = gaussCorrection p.ai p.ae d := by
    change ((gaussDensities p.ai p.ae n d).1 - n, (gaussDensities p.ai p.ae n d).2 - n) = _
    simp [gaussDensities]
  have hcost : pressureCorrectionCost p.ai p.ae δ =
      p.ai * p.ae / (p.ai + p.ae) * Complex.normSq d := by
    rw [hδ, gaussCorrection_cost p.ai_pos p.ae_pos]
  refine ⟨hc, rfl, rfl, rfl, rfl, hw, hcost, ?_⟩
  intro η hη
  rw [hcost, hδ]
  exact gaussCorrection_unique_minimum p.ai_pos p.ae_pos d η hη

end StateLift

abbrev Axis := Fin 3
abbrev Vector := EuclideanSpace ℂ Axis
abbrev JointObservation := EuclideanSpace ℂ (Axis ⊕ Axis)

private def magneticScale : ℝ := (5 * Real.sqrt 401)⁻¹

private theorem magneticScale_sq : magneticScale ^ 2 = (1 : ℝ) / 10025 := by
  norm_num [magneticScale, inv_pow, mul_pow, Real.sq_sqrt]

/-- Both signs share this ion velocity along the positive x axis. -/
def controlIonVelocity : Vector := !₂[(Real.sqrt (24 / 25) : ℂ), 0, 0]

/-- The two ellipses have components proportional to `(20, ±i, 0)`. -/
def controlMagnetic (positive : Bool) : Vector :=
  !₂[((20 * magneticScale : ℝ) : ℂ), ⟨0, if positive then magneticScale else -magneticScale⟩, 0]

/-- The six channels are ion velocity followed by magnetic field. -/
def controlObservation (positive : Bool) : JointObservation :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ controlIonVelocity i) (fun i ↦ controlMagnetic positive i))

def controlFrequency : ℝ := 1

/-- Along the positive z axis, the spin operator is `i (e_z × b)`. -/
def spinOperatorZ (b : Vector) : Vector := !₂[-I * b 1, I * b 0, 0]

/-- The normalized magnetic spin for visible magnetic vectors. -/
def magneticSpinZ (b : Vector) : ℝ := (inner ℂ b (spinOperatorZ b)).re / ‖b‖ ^ 2

private theorem controlIonVelocity_sq : ‖controlIonVelocity‖ ^ 2 = 24 / 25 := by
  have h : ‖controlIonVelocity‖ ^ 2 = Complex.normSq (Real.sqrt (24 / 25) : ℂ) := by
    simp [controlIonVelocity, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm]
  rw [h, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]

private theorem controlMagnetic_sq (positive : Bool) : ‖controlMagnetic positive‖ ^ 2 = 1 / 25 := by
  have h : ‖controlMagnetic positive‖ ^ 2 = 401 * magneticScale ^ 2 := by
    cases positive <;>
      simp [controlMagnetic, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Complex.sq_norm, Complex.normSq_apply] <;> ring
  rw [h, magneticScale_sq]
  norm_num

theorem controlIonVelocity_norm : ‖controlIonVelocity‖ = Real.sqrt (24 / 25) := by
  rw [← Real.sqrt_sq (norm_nonneg controlIonVelocity), controlIonVelocity_sq]

theorem controlMagnetic_norm (positive : Bool) : ‖controlMagnetic positive‖ = 1 / 5 := by
  rw [← Real.sqrt_sq (norm_nonneg (controlMagnetic positive)), controlMagnetic_sq,
    show (1 : ℝ) / 25 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem controlObservation_sq (positive : Bool) :
    ‖controlObservation positive‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [controlObservation, Fintype.sum_sum_type, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, controlIonVelocity_sq,
    controlMagnetic_sq]
  norm_num

theorem controlObservation_norm (positive : Bool) : ‖controlObservation positive‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg (controlObservation positive)), controlObservation_sq, Real.sqrt_one]

theorem controlMagnetic_inner :
    inner ℂ (controlMagnetic true) (controlMagnetic false) = (399 / 10025 : ℂ) := by
  have h : inner ℂ (controlMagnetic true) (controlMagnetic false) =
      ((399 * magneticScale ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
      simp [controlMagnetic, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
        Complex.mul_re, Complex.mul_im]
    ring
  rw [h, magneticScale_sq]
  norm_num

theorem controlObservation_inner :
    inner ℂ (controlObservation true) (controlObservation false) = (1 - 2 / 10025 : ℂ) := by
  have h : inner ℂ (controlObservation true) (controlObservation false) =
      inner ℂ controlIonVelocity controlIonVelocity +
        inner ℂ (controlMagnetic true) (controlMagnetic false) := by
    simp only [controlObservation, PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [h, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, controlIonVelocity_sq, controlMagnetic_inner]
  norm_num

theorem controlMagnetic_spin (positive : Bool) :
    magneticSpinZ (controlMagnetic positive) =
      if positive then (40 : ℝ) / 401 else -(40 / 401) := by
  have h : (inner ℂ (controlMagnetic positive) (spinOperatorZ (controlMagnetic positive))).re =
      (if positive then 40 else -40) * magneticScale ^ 2 := by
    cases positive <;> simp [spinOperatorZ, controlMagnetic, PiLp.inner_apply, RCLike.inner_apply,
      Fin.sum_univ_three, PiLp.toLp_apply, Complex.mul_re, Complex.mul_im] <;> ring
  rw [magneticSpinZ, h, controlMagnetic_sq, magneticScale_sq]
  cases positive <;> norm_num

/-- The inner-product expression for the distance between two nonzero
observed line projectors. -/
def lineDistance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) : ℝ :=
  Real.sqrt (1 - Complex.normSq (inner ℂ u v) / (‖u‖ ^ 2 * ‖v‖ ^ 2))

theorem controlObservation_lineDistance :
    lineDistance (controlObservation true) (controlObservation false) < (0.020 : ℝ) := by
  rw [lineDistance, controlObservation_inner, controlObservation_norm, controlObservation_norm,
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 0.020)]
  norm_num [Complex.normSq_apply]

theorem controlMagnetic_lineDistance :
    lineDistance (controlMagnetic true) (controlMagnetic false) = 40 / 401 := by
  rw [lineDistance, controlMagnetic_inner, controlMagnetic_norm, controlMagnetic_norm]
  have h : 1 - Complex.normSq (399 / 10025 : ℂ) / ((1 / 5 : ℝ) ^ 2 * (1 / 5) ^ 2) =
      ((40 : ℝ) / 401) ^ 2 := by norm_num [Complex.normSq_apply]
  rw [h, Real.sqrt_sq (by norm_num)]

private theorem inner_self_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hx]

private theorem residual_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : ‖x‖ = 1) (y : H) :
    ⟪x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_unit hx, mul_one, sub_self]

private theorem residual_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : ‖x‖ = 1) (y : H) :
    ‖y - ⟪x, y⟫_ℂ • x‖ ^ 2 = ‖y‖ ^ 2 - Complex.normSq ⟪x, y⟫_ℂ := by
  rw [@norm_sub_sq ℂ, norm_smul, hx, mul_one, Complex.sq_norm,
    inner_smul_right, ← inner_conj_symm y x, Complex.mul_conj]
  change ‖y‖ ^ 2 - 2 * ((Complex.normSq ⟪x, y⟫_ℂ : ℂ)).re + Complex.normSq ⟪x, y⟫_ℂ = _
  rw [Complex.ofReal_re]
  ring

/-- Distance between rank-one orthogonal projectors of two unit observations. -/
private theorem unit_projector_distance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖rankOne ℂ x x - rankOne ℂ y y‖ = ‖y - ⟪x, y⟫_ℂ • x‖ := by
  let r := y - ⟪x, y⟫_ℂ • x
  let d := ‖r‖
  have hg : ‖x - ⟪y, x⟫_ℂ • y‖ = d := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    dsimp [d, r]
    rw [residual_sq hy, residual_sq hx, hx, hy, ← inner_conj_symm x y, Complex.normSq_conj]
  change ‖rankOne ℂ x x - rankOne ℂ y y‖ = d
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r)
    intro z
    -- Split the input into the line of y and its orthogonal complement.
    let c := ⟪y, z⟫_ℂ
    let q := z - c • y
    have hOrth : ⟪y, q⟫_ℂ = 0 := residual_orthogonal hy z
    have hInner : ⟪x, q⟫_ℂ = ⟪x - ⟪y, x⟫_ℂ • y, q⟫_ℂ := by
      simp [inner_sub_left, inner_smul_left, hOrth]
    have hD : (rankOne ℂ x x - rankOne ℂ y y) z =
        ⟪x, q⟫_ℂ • x - c • r := by
      simp only [q, c, r, sub_apply, rankOne_apply, inner_sub_right,
        inner_smul_right, smul_sub, sub_smul, smul_smul]
      module
    have hOrth' : ⟪⟪x, q⟫_ℂ • x, -(c • r)⟫_ℂ = 0 := by
      simp [inner_neg_right, inner_smul_left, inner_smul_right, show ⟪x, r⟫_ℂ = 0 from
        residual_orthogonal hx y]
    have hPyth : ‖⟪x, q⟫_ℂ • x + -(c • r)‖ ^ 2 =
        ‖⟪x, q⟫_ℂ • x‖ ^ 2 + ‖-(c • r)‖ ^ 2 := by
      simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth'
    have hNorm : ‖(rankOne ℂ x x - rankOne ℂ y y) z‖ ^ 2 =
        ‖⟪x, q⟫_ℂ‖ ^ 2 + (‖c‖ * d) ^ 2 := by
      rw [hD, sub_eq_add_neg, hPyth, norm_smul, hx, mul_one, norm_neg, norm_smul]
    have hB : ‖⟪x, q⟫_ℂ‖ ≤ d * ‖q‖ := by
      rw [hInner]
      simpa only [hg] using (norm_inner_le_norm (𝕜 := ℂ) (x - ⟪y, x⟫_ℂ • y) q)
    have hSplit : ‖q‖ ^ 2 + ‖c‖ ^ 2 = ‖z‖ ^ 2 := by
      dsimp [q, c]
      rw [residual_sq hy, Complex.sq_norm]
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg r) (norm_nonneg _))).mp
    rw [hNorm]
    calc
      _ ≤ (d * ‖q‖) ^ 2 + (‖c‖ * d) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hB 2) le_rfl
      _ = (d * ‖z‖) ^ 2 := by linear_combination d ^ 2 * hSplit
  · have hb := (rankOne ℂ x x - rankOne ℂ y y).le_opNorm y
    have hD : (rankOne ℂ x x - rankOne ℂ y y) y = -r := by
      rw [sub_apply, rankOne_apply, rankOne_apply, inner_self_unit hy, one_smul, ← neg_sub]
    rw [hD, norm_neg, hy, mul_one] at hb
    exact hb

/-- The projector onto a nonzero observed line is the outer product of its
unit representative with itself. -/
def lineProjector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : H →L[ℂ] H :=
  let u := ((‖x‖ : ℂ)⁻¹) • x
  rankOne ℂ u u

/-- The operator norm of the projector difference equals the report's
normalized inner-product expression. -/
theorem lineProjector_distance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖lineProjector x - lineProjector y‖ = lineDistance x y := by
  let u := ((‖x‖ : ℂ)⁻¹) • x
  let v := ((‖y‖ : ℂ)⁻¹) • y
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, norm_ne_zero_iff.mpr hx]
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, norm_ne_zero_iff.mpr hy]
  have hi : Complex.normSq ⟪u, v⟫_ℂ =
      Complex.normSq ⟪x, y⟫_ℂ / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    simp only [u, v, inner_smul_left, inner_smul_right, Complex.normSq_mul, Complex.normSq_conj,
      map_inv₀, Complex.normSq_ofReal, ← sq]
    field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
  change ‖rankOne ℂ u u - rankOne ℂ v v‖ = lineDistance x y
  rw [unit_projector_distance u v hu hv, ← Real.sqrt_sq (norm_nonneg (v - ⟪u, v⟫_ℂ • u)),
    residual_sq hu, hv, one_pow, hi]
  rfl

theorem controlObservation_projectorDistance :
    ‖lineProjector (controlObservation true) - lineProjector (controlObservation false)‖ <
      (0.020 : ℝ) := by
  have nonzero (s : Bool) : controlObservation s ≠ 0 :=
    norm_ne_zero_iff.mp (by simp [controlObservation_norm])
  rw [lineProjector_distance (nonzero true) (nonzero false)]
  exact controlObservation_lineDistance

theorem controlMagnetic_projectorDistance :
    ‖lineProjector (controlMagnetic true) - lineProjector (controlMagnetic false)‖ =
      (40 : ℝ) / 401 := by
  have nonzero (s : Bool) : controlMagnetic s ≠ 0 :=
    norm_ne_zero_iff.mp (by norm_num [controlMagnetic_norm])
  rw [lineProjector_distance (nonzero true) (nonzero false), controlMagnetic_lineDistance]

/-- The synthetic observations pass the visibility and joint-line tests while
the signed magnetic gate rejects their opposite resolved spins. -/
theorem control_sign_gate :
    0 < controlFrequency ∧ ‖controlObservation true‖ = 1 ∧ ‖controlObservation false‖ = 1 ∧
    ‖controlMagnetic true‖ = 0.2 ∧ ‖controlMagnetic false‖ = 0.2 ∧
    ‖lineProjector (controlObservation true) - lineProjector (controlObservation false)‖ < 0.020 ∧
    (0.08 : ℝ) < magneticSpinZ (controlMagnetic true) ∧
    magneticSpinZ (controlMagnetic false) < -(0.08 : ℝ) ∧
    (0.199 : ℝ) < magneticSpinZ (controlMagnetic true) - magneticSpinZ (controlMagnetic false) := by
  rw [controlObservation_norm, controlObservation_norm, controlMagnetic_norm, controlMagnetic_norm,
    controlMagnetic_spin, controlMagnetic_spin]
  norm_num [controlFrequency]
  simpa only [show (0.020 : ℝ) = 1 / 50 by norm_num] using controlObservation_projectorDistance

/-- info: 'Mhd.WaveObservation.gaussCorrection_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussCorrection_constraints

/-- info: 'Mhd.WaveObservation.gaussDensities_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussDensities_constraints

/-- info: 'Mhd.WaveObservation.pressureCorrectionCost_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressureCorrectionCost_split

/-- info: 'Mhd.WaveObservation.gaussDensities_pressure_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussDensities_pressure_increment

/-- info: 'Mhd.WaveObservation.gaussCorrection_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussCorrection_cost

/-- info: 'Mhd.WaveObservation.gaussCorrection_unique_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussCorrection_unique_minimum

/-- info: 'Mhd.WaveObservation.gaussLift_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussLift_admissible

/-- info: 'Mhd.WaveObservation.controlIonVelocity_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlIonVelocity_norm

/-- info: 'Mhd.WaveObservation.controlMagnetic_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlMagnetic_norm

/-- info: 'Mhd.WaveObservation.controlObservation_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlObservation_norm

/-- info: 'Mhd.WaveObservation.controlMagnetic_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlMagnetic_inner

/-- info: 'Mhd.WaveObservation.controlObservation_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlObservation_inner

/-- info: 'Mhd.WaveObservation.controlMagnetic_spin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlMagnetic_spin

/-- info: 'Mhd.WaveObservation.controlObservation_lineDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlObservation_lineDistance

/-- info: 'Mhd.WaveObservation.controlMagnetic_lineDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlMagnetic_lineDistance

/-- info: 'Mhd.WaveObservation.lineProjector_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineProjector_distance

/-- info: 'Mhd.WaveObservation.controlObservation_projectorDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlObservation_projectorDistance

/-- info: 'Mhd.WaveObservation.controlMagnetic_projectorDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms controlMagnetic_projectorDistance

/-- info: 'Mhd.WaveObservation.control_sign_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms control_sign_gate

end

end Mhd.WaveObservation
