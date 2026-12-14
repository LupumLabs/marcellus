import Mhd.Joule.ChannelHeatCertificate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An endpoint-weighted variance bound for exponential trajectories

In a backward-Euler spectral mode of dimensionless rate `x`, multiplication
by `rateProfile x s` reconstructs the exact continuous state at normalized
time `s` from the discrete endpoint coefficient.
-/

namespace Mhd.ChannelReceiptVariance

open Matrix MeasureTheory Set
open scoped MatrixOrder

noncomputable section

/-- Multiplier taking a backward-Euler endpoint coefficient to its exact trajectory at time `s`. -/
def rateProfile (x s : ℝ) : ℝ := (1 + x) * Real.exp (-(s * x))

@[fun_prop]
theorem continuous_rateProfile (x : ℝ) : Continuous (rateProfile x) := by
  unfold rateProfile
  fun_prop

private theorem decay_hasDerivAt (v s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * v))) (-v * Real.exp (-(s * v))) s := by
  convert! ((hasDerivAt_id s).mul_const v).neg.exp using 1
  dsimp
  ring

private theorem profile_hasDerivAt (x s : ℝ) :
    HasDerivAt (rateProfile x) (-x * rateProfile x s) s := by
  unfold rateProfile
  convert! (decay_hasDerivAt x s).const_mul (1 + x) using 1
  ring

/-- With `v = x + μ`, the integrated product of the two profiles is
`(1 + μ) * crossFactor μ v` for `v > 0`. -/
private def crossFactor (μ v : ℝ) : ℝ := (v + 1 - μ) * (1 - Real.exp (-v)) / v

private def slopeNumerator (μ v : ℝ) : ℝ :=
  Real.exp (-v) * (v ^ 2 + (1 - μ) * (v + 1)) - (1 - μ)

private theorem slopeNumerator_hasDerivAt (μ v : ℝ) :
    HasDerivAt (slopeNumerator μ) (Real.exp (-v) * v * (1 + μ - v)) v := by
  have hi := hasDerivAt_id v
  unfold slopeNumerator
  convert! (hi.neg.exp.mul ((hi.pow 2).add ((hi.add_const 1).const_mul (1 - μ)))).sub_const
    (1 - μ) using 1
  dsimp
  ring

private theorem crossFactor_hasDerivAt (μ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (crossFactor μ) (slopeNumerator μ v / v ^ 2) v := by
  have hi := hasDerivAt_id v
  unfold crossFactor slopeNumerator
  convert! ((((hi.add_const 1).sub_const μ).mul (hi.neg.exp.const_sub 1)).div hi hv) using 1
  dsimp
  ring

/-- The slope numerator starts at zero, increases up to `1 + μ`, then decreases.
If it is nonnegative at `r`, it is nonnegative throughout `[0,r]`. -/
private theorem slope_nonneg_before {μ r z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z)
    (hzr : z ≤ r) (hr : 0 ≤ slopeNumerator μ r) : 0 ≤ slopeNumerator μ z := by
  have hc : Continuous (slopeNumerator μ) :=
    continuous_iff_continuousAt.mpr fun v ↦ (slopeNumerator_hasDerivAt μ v).continuousAt
  by_cases h : z ≤ 1 + μ
  · have hm : MonotoneOn (slopeNumerator μ) (Icc 0 (1 + μ)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun v _ ↦ (slopeNumerator_hasDerivAt μ v).hasDerivWithinAt)
      intro v hv
      have hv' : v ∈ Icc 0 (1 + μ) := interior_subset hv
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hv'.1) (sub_nonneg.mpr hv'.2)
    have h0 := hm (show (0 : ℝ) ∈ Icc 0 (1 + μ) from ⟨le_rfl, by linarith⟩) ⟨hz, h⟩ hz
    simpa [slopeNumerator] using h0
  · have ha : AntitoneOn (slopeNumerator μ) (Ici (1 + μ)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
          (fun v _ ↦ (slopeNumerator_hasDerivAt μ v).hasDerivWithinAt)
      intro v hv
      have hv' : 1 + μ ≤ v := interior_subset hv
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_nonneg _) (by linarith))
        (sub_nonpos.mpr hv')
    have hz' : 1 + μ ≤ z := le_of_not_ge h
    exact hr.trans (ha hz' (hz'.trans hzr) hzr)

private theorem crossFactor_monotoneOn {μ r : ℝ} (hμ : 0 < μ)
    (hr : 0 ≤ slopeNumerator μ r) : MonotoneOn (crossFactor μ) (Icc μ r) := by
  have hd : ∀ v ∈ Icc μ r, HasDerivAt (crossFactor μ) (slopeNumerator μ v / v ^ 2) v :=
    fun v hv ↦ crossFactor_hasDerivAt μ (hμ.trans_le hv.1).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hd v (interior_subset hv)).hasDerivWithinAt)
  intro v hv
  have hv' : v ∈ Icc μ r := interior_subset hv
  exact div_nonneg (slope_nonneg_before hμ.le (hμ.le.trans hv'.1) hv'.2 hr) (sq_nonneg v)

private theorem linear_mul_decay_le_one (v : ℝ) : (1 + v) * Real.exp (-v) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos v)]
  linarith [Real.add_one_le_exp v]

private theorem diagonal_crossFactor_le_one {μ : ℝ} (hμ : 0 < μ) :
    crossFactor μ (μ + μ) ≤ 1 := by
  let g := fun s : ℝ ↦ (1 + s) * Real.exp (-(s * 2)) - (1 - s)
  have hd (s : ℝ) : HasDerivAt g (1 - (1 + s * 2) * Real.exp (-(s * 2))) s := by
    have hi := hasDerivAt_id s
    dsimp [g]
    convert! (((hi.const_add 1).mul (decay_hasDerivAt 2 s)).sub (hi.const_sub 1)) using 1
    dsimp
    ring
  have hm : Monotone g := monotone_of_hasDerivAt_nonneg hd fun s ↦
    sub_nonneg.mpr (linear_mul_decay_le_one (s * 2))
  have h := hm hμ.le
  simp only [g, zero_mul, neg_zero, Real.exp_zero, add_zero, mul_one, sub_zero, sub_self] at h
  rw [crossFactor, div_le_one (by positivity), show μ + μ = μ * 2 by ring]
  nlinarith

/-- Once the slope is negative, the cross factor is already above one. -/
private theorem one_lt_crossFactor_of_slope_neg {μ v : ℝ} (hv : 0 < v) (hμv : μ ≤ v)
    (hn : slopeNumerator μ v < 0) : 1 < crossFactor μ v := by
  have hp : v + 1 - μ ≤ v ^ 2 + (1 - μ) * (v + 1) := by
    nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hμv)]
  have h := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-v))
  unfold slopeNumerator at hn
  rw [crossFactor, lt_div_iff₀ hv]
  nlinarith

private theorem crossFactor_secant_nonneg {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) :
    0 ≤ (x - μ) * (crossFactor μ (x + μ) - crossFactor μ (μ + μ)) := by
  have hf := diagonal_crossFactor_le_one hμ
  have hd : 0 ≤ slopeNumerator μ (μ + μ) := by
    by_contra! h
    exact (not_lt_of_ge hf) (one_lt_crossFactor_of_slope_neg (by positivity) (by linarith) h)
  rcases le_total x μ with h | h
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    apply sub_nonpos.mpr
    exact crossFactor_monotoneOn hμ hd ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith)
  · apply mul_nonneg (sub_nonneg.mpr h)
    apply sub_nonneg.mpr
    by_cases hn : 0 ≤ slopeNumerator μ (x + μ)
    · exact crossFactor_monotoneOn hμ hn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith)
    · exact hf.trans (one_lt_crossFactor_of_slope_neg (by positivity) (by linarith)
        (lt_of_not_ge hn)).le

private theorem integral_decay {v : ℝ} (hv : v ≠ 0) :
    (∫ s in (0 : ℝ)..1, Real.exp (-(s * v))) = (1 - Real.exp (-v)) / v := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t * v)) / v)
      (Real.exp (-(s * v))) s := by
    convert! (decay_hasDerivAt v s).neg.div_const v using 1
    field_simp
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(s * v))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable 0 1)]
  simp only [one_mul, zero_mul, neg_zero, Real.exp_zero]
  ring

private theorem integral_profile_product {x μ : ℝ} (hv : x + μ ≠ 0) :
    (∫ s in (0 : ℝ)..1, rateProfile x s * rateProfile μ s) =
      (1 + μ) * crossFactor μ (x + μ) := by
  calc
    _ = ∫ s in (0 : ℝ)..1, ((1 + x) * (1 + μ)) * Real.exp (-(s * (x + μ))) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [show -(s * (x + μ)) = -(s * x) + -(s * μ) by ring, Real.exp_add]
      unfold rateProfile
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_decay hv]
      unfold crossFactor
      ring

private theorem integrated_cross_nonneg {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    0 ≤ ∫ s in (0 : ℝ)..1, (x - μ) * ((rateProfile x s - rateProfile μ s) * rateProfile μ s) := by
  simp_rw [sub_mul (rateProfile x _) (rateProfile μ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (f := fun s ↦ rateProfile x s * rateProfile μ s)
    (g := fun s ↦ rateProfile μ s * rateProfile μ s)
    (((continuous_rateProfile x).mul (continuous_rateProfile μ)).intervalIntegrable 0 1)
    (((continuous_rateProfile μ).mul (continuous_rateProfile μ)).intervalIntegrable 0 1)]
  rcases hμ.eq_or_lt with h | hμ
  · subst μ
    rcases hx.eq_or_lt with h | hx
    · subst x
      simp
    · rw [integral_profile_product (show x + 0 ≠ 0 by positivity)]
      simp only [add_zero, rateProfile, mul_zero, neg_zero, Real.exp_zero, one_mul,
        sub_zero, intervalIntegral.integral_const, smul_eq_mul]
      apply mul_nonneg hx.le
      rw [sub_nonneg, crossFactor, sub_zero, le_div_iff₀ hx]
      nlinarith [linear_mul_decay_le_one x]
  · rw [integral_profile_product (show x + μ ≠ 0 by positivity),
        integral_profile_product (show μ + μ ≠ 0 by positivity)]
    convert! mul_nonneg (show 0 ≤ 1 + μ by linarith) (crossFactor_secant_nonneg hx hμ) using 1
    ring

/-- The integrated total-form error of one physical mode relative to any
nonnegative reference rate. Both zero rates and coincident rates are included. -/
theorem scalar_reference_error_le {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    (∫ s in (0 : ℝ)..1, x * (rateProfile x s - rateProfile μ s) ^ 2) ≤ (x - μ) ^ 2 / 2 := by
  let d := fun s ↦ rateProfile x s - rateProfile μ s
  have h0 : d 0 = x - μ := by simp [d, rateProfile]
  have hd (s : ℝ) : HasDerivAt d (-x * d s - (x - μ) * rateProfile μ s) s := by
    convert! (profile_hasDerivAt x s).sub (profile_hasDerivAt μ s) using 1
    dsimp [d]
    ring
  have henergy (s : ℝ) : HasDerivAt (fun t ↦ -(d t) ^ 2 / 2)
      (x * (d s) ^ 2 + (x - μ) * (d s * rateProfile μ s)) s := by
    convert! ((hd s).pow 2).neg.div_const 2 using 1
    dsimp
    ring
  have hc : Continuous d := (continuous_rateProfile x).sub (continuous_rateProfile μ)
  have he : Continuous (fun s ↦ x * (d s) ^ 2) := continuous_const.mul (hc.pow 2)
  have hp : Continuous (fun s ↦ (x - μ) * (d s * rateProfile μ s)) :=
    continuous_const.mul (hc.mul (continuous_rateProfile μ))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ henergy s)
    ((he.add hp).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (he.intervalIntegrable 0 1) (hp.intervalIntegrable 0 1), h0] at h
  have hp0 : 0 ≤ ∫ s in (0 : ℝ)..1, (x - μ) * (d s * rateProfile μ s) :=
    integrated_cross_nonneg hx hμ
  change (∫ s in (0 : ℝ)..1, x * (d s) ^ 2) ≤ _
  linarith [sq_nonneg (d 1)]

variable {ι : Type*} [Fintype ι]

/-- Endpoint kinetic energy from the real modal coefficients. -/
def endpointEnergy (c : ι → ℝ) : ℝ := (∑ i, c i ^ 2) / 2

/-- Endpoint physical heat for the dimensionless rates `xᵢ = h λᵢ`. -/
def endpointHeat (x c : ι → ℝ) : ℝ := ∑ i, c i ^ 2 * x i

/-- Backward-Euler temporal loss, half the squared source-to-endpoint change. -/
def temporalLoss (x c : ι → ℝ) : ℝ := (∑ i, c i ^ 2 * x i ^ 2) / 2

/-- The scalar rate determined by the endpoint energy and physical heat. -/
def effectiveRate (x c : ι → ℝ) : ℝ := endpointHeat x c / (2 * endpointEnergy c)

/-- The variance energy obtained from the three receipt scalars. -/
def receiptVariance (x c : ι → ℝ) : ℝ :=
  temporalLoss x c - (endpointHeat x c) ^ 2 / (4 * endpointEnergy c)

/-- The total-form squared error relative to the scalar trajectory at rate `μ`. -/
def totalReferenceError (x c : ι → ℝ) (μ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∑ i, x i * (c i * (rateProfile (x i) s - rateProfile μ s)) ^ 2

private theorem centered_moment (x c : ι → ℝ) (μ : ℝ) :
    (∑ i, c i ^ 2 * (x i - μ) ^ 2) / 2 =
      temporalLoss x c - μ * endpointHeat x c + μ ^ 2 * endpointEnergy c := by
  have h (i : ι) : c i ^ 2 * (x i - μ) ^ 2 =
      c i ^ 2 * x i ^ 2 - (c i ^ 2 * x i) * (2 * μ) + c i ^ 2 * μ ^ 2 := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    temporalLoss, endpointHeat, endpointEnergy]
  ring

/-- The centered second moment is precisely `T - Q_A² / (4 E₁)`. -/
theorem receipt_variance_identity (x c : ι → ℝ) (hE : 0 < endpointEnergy c) :
    (∑ i, c i ^ 2 * (x i - effectiveRate x c) ^ 2) / 2 = receiptVariance x c := by
  rw [centered_moment]
  unfold effectiveRate receiptVariance
  field_simp [hE.ne']
  ring

theorem receiptVariance_nonneg (x c : ι → ℝ) (hE : 0 < endpointEnergy c) :
    0 ≤ receiptVariance x c := by
  rw [← receipt_variance_identity x c hE]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (by norm_num)

/-- The one-mode inequality integrates and sums across any finite spectrum,
with no restriction on multiplicities or on the zero-rate coefficients. -/
theorem finite_reference_error_le (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {μ : ℝ} (hμ : 0 ≤ μ) :
    totalReferenceError x c μ ≤ (∑ i, c i ^ 2 * (x i - μ) ^ 2) / 2 := by
  let term := fun (i : ι) (s : ℝ) ↦ x i * (c i * (rateProfile (x i) s - rateProfile μ s)) ^ 2
  have hc (i : ι) : Continuous (term i) := by dsimp [term]; fun_prop
  change (∫ s in (0 : ℝ)..1, ∑ i, term i s) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hc i).intervalIntegrable 0 1), Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  calc
    (∫ s in (0 : ℝ)..1, term i s) =
        c i ^ 2 * ∫ s in (0 : ℝ)..1, x i * (rateProfile (x i) s - rateProfile μ s) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [term]
      ring
    _ ≤ c i ^ 2 * ((x i - μ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (scalar_reference_error_le (hx i) hμ) (sq_nonneg _)
    _ = _ := by ring

/-- The receipt variance bounds the integrated total-form error of the
continuous trajectory relative to its endpoint-weighted exponential reference. -/
theorem spectral_reference_error_le (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hE : 0 < endpointEnergy c) :
    totalReferenceError x c (effectiveRate x c) ≤ receiptVariance x c := by
  have hQ : 0 ≤ endpointHeat x c := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hx i)
  have hμ : 0 ≤ effectiveRate x c := div_nonneg hQ (by positivity : 0 ≤ 2 * endpointEnergy c)
  exact (finite_reference_error_le x c hx hμ).trans_eq (receipt_variance_identity x c hE)

/-! ## Channel forms in the spectral basis

The spectral basis diagonalizes the total dimensionless generator. In this
basis `K` represents the dimensionless channel form, including the duration
of the step. It can have arbitrary off-diagonal entries consistent with its
Loewner bounds.
-/

/-- Exact continuous trajectory of the frozen model in the spectral basis. -/
def modalTrajectory (x c : ι → ℝ) (s : ℝ) : ι → ℝ := fun i ↦ c i * rateProfile (x i) s

/-- The scalar reference profile multiplying the backward-Euler endpoint vector. -/
def referenceTrajectory (μ : ℝ) (c : ι → ℝ) (s : ℝ) : ι → ℝ := rateProfile μ s • c

omit [Fintype ι] in
private theorem continuous_modalTrajectory (x c : ι → ℝ) : Continuous (modalTrajectory x c) :=
  continuous_pi fun i ↦ continuous_const.mul (continuous_rateProfile (x i))

omit [Fintype ι] in
private theorem continuous_referenceTrajectory (μ : ℝ) (c : ι → ℝ) :
    Continuous (referenceTrajectory μ c) := (continuous_rateProfile μ).smul continuous_const

/-- The dimensionless channel quadratic form evaluated at a state. -/
def channelPower (K : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ (K *ᵥ z)

/-- Physical interval heat for the given trajectory in normalized time. -/
def pathHeat (K : Matrix ι ι ℝ) (u : ℝ → ι → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, channelPower K (u s)

/-- A zero-energy endpoint gives the zero trajectory and exact zero channel heat. -/
theorem zero_endpoint_trajectory_and_heat (x c : ι → ℝ) (K : Matrix ι ι ℝ)
    (hE : endpointEnergy c = 0) :
    modalTrajectory x c = 0 ∧ pathHeat K (modalTrajectory x c) = 0 := by
  have hsum : (∑ i, c i ^ 2) = 0 := by
    unfold endpointEnergy at hE
    linarith
  have zeroPath : modalTrajectory x c = 0 := by
    funext s i
    have hsquare := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (c j))).mp hsum i
      (Finset.mem_univ i)
    have hi : c i = 0 := by simpa using hsquare
    simp [modalTrajectory, hi]
  exact ⟨zeroPath, by simp [zeroPath, pathHeat, channelPower]⟩

private theorem continuous_channelPower (K : Matrix ι ι ℝ) {u : ℝ → ι → ℝ} (hu : Continuous u) :
    Continuous (fun s ↦ channelPower K (u s)) := hu.dotProduct (continuous_const.matrix_mulVec hu)

private theorem power_le_diagonal [DecidableEq ι] {x : ι → ℝ} {K : Matrix ι ι ℝ}
    (hdom : K ≤ diagonal x) (z : ι → ℝ) : channelPower K z ≤ ∑ i, x i * z i ^ 2 := by
  have h := (Matrix.le_iff.mp hdom).dotProduct_mulVec_nonneg z
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h
  apply h.trans_eq
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- Domination by the total form transfers the same integrated modal error
bound to the channel, even with off-diagonal couplings. -/
theorem channel_reference_error_le [DecidableEq ι] (x c : ι → ℝ) {K : Matrix ι ι ℝ}
    (hdom : K ≤ diagonal x) (hx : ∀ i, 0 ≤ x i) (hE : 0 < endpointEnergy c) :
    pathHeat K (fun s ↦ modalTrajectory x c s - referenceTrajectory (effectiveRate x c) c s) ≤
      receiptVariance x c := by
  let μ := effectiveRate x c
  let d := fun s ↦ modalTrajectory x c s - referenceTrajectory μ c s
  have hd : Continuous d :=
    (continuous_modalTrajectory x c).sub (continuous_referenceTrajectory μ c)
  have hg : Continuous (fun s ↦ ∑ i, x i * (c i * (rateProfile (x i) s - rateProfile μ s)) ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_const.mul ((continuous_rateProfile _).sub (continuous_rateProfile _))).pow 2)
  refine le_trans ?_ (spectral_reference_error_le x c hx hE)
  change (∫ s in (0 : ℝ)..1, channelPower K (d s)) ≤ _
  apply intervalIntegral.integral_mono_on zero_le_one
      ((continuous_channelPower K hd).intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
  intro s _
  apply (power_le_diagonal hdom (d s)).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  dsimp [d, modalTrajectory, referenceTrajectory]
  ring

/-- Squared time norm of the unit scalar reference, with its zero-rate value. -/
def referenceScale (μ : ℝ) : ℝ :=
  if μ = 0 then 1 else (1 + μ) ^ 2 * (1 - Real.exp (-(2 * μ))) / (2 * μ)

theorem integral_profile_sq (μ : ℝ) :
    (∫ s in (0 : ℝ)..1, rateProfile μ s ^ 2) = referenceScale μ := by
  by_cases h : μ = 0
  · subst μ
    simp [rateProfile, referenceScale]
  · simp_rw [sq]
    rw [integral_profile_product (show μ + μ ≠ 0 by intro h'; apply h; linarith)]
    rw [referenceScale, if_neg h, crossFactor, show μ + μ = 2 * μ by ring]
    ring

theorem reference_heat_eq (K : Matrix ι ι ℝ) (μ : ℝ) (c : ι → ℝ) :
    pathHeat K (referenceTrajectory μ c) = referenceScale μ * channelPower K c := by
  unfold pathHeat
  calc
    _ = ∫ s in (0 : ℝ)..1, rateProfile μ s ^ 2 * channelPower K c := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [referenceTrajectory, channelPower, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_profile_sq]

private theorem pathHeat_nonneg {K : Matrix ι ι ℝ} (hK : 0 ≤ K) (u : ℝ → ι → ℝ) :
    0 ≤ pathHeat K u := by
  apply intervalIntegral.integral_nonneg_of_forall zero_le_one
  intro s
  simpa only [channelPower, star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg (u s)

/-- The heat along `r u - v` is a quadratic in `r`. Its leading coefficient
and its constant term are the heats along the two trajectories. -/
private theorem pathHeat_quadratic (K : Matrix ι ι ℝ) {u v : ℝ → ι → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    ∃ b : ℝ, ∀ r : ℝ, pathHeat K (fun s ↦ r • u s - v s) =
      pathHeat K u * (r * r) + b * r + pathHeat K v := by
  let mixed := fun s ↦ -(u s ⬝ᵥ (K *ᵥ v s) + v s ⬝ᵥ (K *ᵥ u s))
  have hm : Continuous mixed :=
    ((hu.dotProduct (continuous_const.matrix_mulVec hv)).add
      (hv.dotProduct (continuous_const.matrix_mulVec hu))).neg
  refine ⟨∫ s in (0 : ℝ)..1, mixed s, fun r ↦ ?_⟩
  have hpoly (s : ℝ) : channelPower K (r • u s - v s) =
      channelPower K (u s) * (r * r) + mixed s * r + channelPower K (v s) := by
    simp only [channelPower, mixed, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h1 : Continuous (fun s ↦ channelPower K (u s) * (r * r)) :=
    (continuous_channelPower K hu).mul continuous_const
  have h2 : Continuous (fun s ↦ mixed s * r) := hm.mul continuous_const
  unfold pathHeat
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add
        (f := fun s ↦ channelPower K (u s) * (r * r) + mixed s * r)
        (g := fun s ↦ channelPower K (v s))
        ((h1.add h2).intervalIntegrable 0 1) ((continuous_channelPower K hv).intervalIntegrable 0 1),
      intervalIntegral.integral_add (f := fun s ↦ channelPower K (u s) * (r * r))
        (g := fun s ↦ mixed s * r) (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_mul_const]

/-- Reverse triangle inequality for the square roots of two path heats, valid
also when the channel has a kernel. -/
theorem sqrt_heat_sub_sq_le {K : Matrix ι ι ℝ} (hK : 0 ≤ K) {u v : ℝ → ι → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (Real.sqrt (pathHeat K u) - Real.sqrt (pathHeat K v)) ^ 2 ≤
      pathHeat K (fun s ↦ u s - v s) := by
  obtain ⟨b, hb⟩ := pathHeat_quadratic K hu hv
  have hpos (r : ℝ) : 0 ≤ pathHeat K u * (r * r) + b * r + pathHeat K v :=
    (pathHeat_nonneg hK _).trans_eq (hb r)
  have h1 := hb 1
  simp only [one_smul, mul_one] at h1
  rw [h1]
  exact ChannelHeatCertificate.sqrt_sub_sq_le_of_quadratic_nonneg
    (pathHeat_nonneg hK u) (pathHeat_nonneg hK v) hpos

/-- Channel heat certificate from endpoint receipt scalars. The integral on the
left is the physical heat. The surrogate uses the endpoint channel heat and the scalar
factor `R(μ)`, and the error uses only the three total receipt scalars. Use
`zero_endpoint_trajectory_and_heat` when the endpoint energy is zero. -/
theorem channel_receipt_certificate [DecidableEq ι] (x c : ι → ℝ) {K : Matrix ι ι ℝ}
    (hK : 0 ≤ K) (hdom : K ≤ diagonal x) (hx : ∀ i, 0 ≤ x i) (hE : 0 < endpointEnergy c) :
    |Real.sqrt (pathHeat K (modalTrajectory x c)) -
      Real.sqrt (referenceScale (effectiveRate x c) * channelPower K c)| ≤
        Real.sqrt (receiptVariance x c) := by
  rw [← reference_heat_eq]
  apply Real.abs_le_sqrt
  exact (sqrt_heat_sub_sq_le hK (continuous_modalTrajectory x c)
    (continuous_referenceTrajectory _ c)).trans (channel_reference_error_le x c hdom hx hE)

end

/-- info: 'Mhd.ChannelReceiptVariance.scalar_reference_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_reference_error_le

/-- info: 'Mhd.ChannelReceiptVariance.receipt_variance_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms receipt_variance_identity

/-- info: 'Mhd.ChannelReceiptVariance.receiptVariance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms receiptVariance_nonneg

/-- info: 'Mhd.ChannelReceiptVariance.finite_reference_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_reference_error_le

/-- info: 'Mhd.ChannelReceiptVariance.spectral_reference_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectral_reference_error_le

/-- info: 'Mhd.ChannelReceiptVariance.channel_reference_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms channel_reference_error_le

/-- info: 'Mhd.ChannelReceiptVariance.zero_endpoint_trajectory_and_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_endpoint_trajectory_and_heat

/-- info: 'Mhd.ChannelReceiptVariance.reference_heat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reference_heat_eq

/-- info: 'Mhd.ChannelReceiptVariance.sqrt_heat_sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_heat_sub_sq_le

/-- info: 'Mhd.ChannelReceiptVariance.channel_receipt_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms channel_receipt_certificate

end Mhd.ChannelReceiptVariance
