import Navier.Analysis.ShearFourierSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward and backward heat propagation for one shear mode

Time is the physical time on the closed slab. The sign in the integrating
factor also multiplies the source, so integrating from the terminal point
gives a positive kernel in the backward problem.
-/

namespace Navier.Shear.Nonlinear.Fourier

open MeasureTheory Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (back : Bool) (k : K)

private theorem slab_nonneg (hT : T ∈ Icc (0.598 : ℝ) 0.7) : 0 ≤ T := by
  linarith [hT.1]

def heatTime : Icc (0 : ℝ) T :=
  ⟨if back then T else 0, by
    cases back
    · exact left_mem_Icc.mpr (slab_nonneg hT)
    · exact right_mem_Icc.mpr (slab_nonneg hT)⟩

def heatDir : ℝ := if back then -1 else 1

def heatEval (f : Path T) (t : ℝ) : Vec := f (projIcc 0 T (slab_nonneg hT) t)

theorem heatEval_eq (f : Path T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    heatEval hT f t = f ⟨t, ht⟩ := by
  rw [heatEval, projIcc_of_mem _ ht]

theorem heatEval_continuous (f : Path T) : Continuous (heatEval hT f) :=
  f.continuous.comp continuous_projIcc

private theorem abs_heatDir : |heatDir back| = 1 := by cases back <;> simp [heatDir]

private def decay : ℝ := heatDir back * (-d k)

private def kernel (t s : ℝ) : ℝ := Real.exp (decay back k * (t - s))

private theorem decay_neg : decay back (-k) = decay back k := by simp [decay, d]

private theorem kernel_pos (t s : ℝ) : 0 < kernel back k t s := Real.exp_pos _

private theorem kernel_le (t : Icc (0 : ℝ) T) {s : ℝ}
    (hs : s ∈ uIcc (heatTime hT back : ℝ) (t : ℝ)) : kernel back k t s ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hd := d_nonneg k
  cases back
  · change s ∈ uIcc 0 (t : ℝ) at hs
    rw [uIcc_of_le t.property.1] at hs
    simp only [decay, heatDir, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr hs.2)
  · change s ∈ uIcc T (t : ℝ) at hs
    rw [uIcc_of_ge t.property.2] at hs
    simp only [decay, heatDir, ↓reduceIte, neg_mul, one_mul, neg_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hs.1)

/-- Heat flow from the initial or terminal coefficient. -/
def heatFree : Vec →ₗ[ℝ] Path T where
  toFun x := ⟨fun t => kernel back k t (heatTime hT back) • x,
    by unfold kernel; fun_prop⟩
  map_add' x y := ContinuousMap.ext fun _ => smul_add _ x y
  map_smul' c x := ContinuousMap.ext fun _ => smul_comm _ c x

theorem heatFree_apply (x : Vec) (t : Icc (0 : ℝ) T) :
    heatFree hT back k x t =
      Real.exp (heatDir back * (-d k) * ((t : ℝ) - (heatTime hT back : ℝ))) • x := rfl

theorem heatFree_neg : heatFree hT back (-k) = heatFree hT back k := by
  apply LinearMap.ext
  intro x
  exact ContinuousMap.ext fun t => by simp [heatFree, kernel, decay_neg]

theorem heatFree_start (x : Vec) : heatFree hT back k x (heatTime hT back) = x := by
  simp [heatFree, kernel]

theorem heatFree_le (x : Vec) : ‖heatFree hT back k x‖ ≤ ‖x‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  change ‖kernel back k t (heatTime hT back) • x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (kernel_pos _ _ _ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (kernel_le hT back k t left_mem_uIcc)

theorem heatFree_comm (L : Vec →ₗ[ℝ] Vec) (x : Vec) (t : Icc (0 : ℝ) T) :
    L (heatFree hT back k x t) = heatFree hT back k (L x) t :=
  L.map_smul _ _

private def source (f : Path T) (s : ℝ) : Vec :=
  Real.exp (-(decay back k * s)) • heatDir back • heatEval hT f s

private theorem source_continuous (f : Path T) : Continuous (source hT back k f) :=
  (by fun_prop : Continuous fun s => Real.exp (-(decay back k * s))).smul
    (continuous_const.smul (heatEval_continuous hT f))

private def response (f : Path T) (t : ℝ) : Vec :=
  Real.exp (decay back k * t) • ∫ s in (heatTime hT back : ℝ)..t, source hT back k f s

private theorem response_continuous (f : Path T) : Continuous (response hT back k f) :=
  (by fun_prop : Continuous fun t => Real.exp (decay back k * t)).smul
    (intervalIntegral.continuous_primitive (source_continuous hT back k f).intervalIntegrable _)

/-- The zero-data solution operator for a continuous forcing. -/
def heatForce : Path T →ₗ[ℝ] Path T where
  toFun f := ⟨fun t => response hT back k f t,
    (response_continuous hT back k f).comp continuous_subtype_val⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro t
    change response hT back k (f + g) t = response hT back k f t + response hT back k g t
    have he (s : ℝ) : source hT back k (f + g) s =
        source hT back k f s + source hT back k g s := by simp [source, heatEval, smul_add]
    simp only [response, he, intervalIntegral.integral_add
      ((source_continuous hT back k f).intervalIntegrable _ _)
      ((source_continuous hT back k g).intervalIntegrable _ _), smul_add]
  map_smul' c f := by
    apply ContinuousMap.ext
    intro t
    change response hT back k (c • f) t = c • response hT back k f t
    have he (s : ℝ) : source hT back k (c • f) s = c • source hT back k f s := by
      unfold source
      rw [smul_comm c, smul_comm c]
      rfl
    simp only [response, he, intervalIntegral.integral_smul]
    exact smul_comm _ _ _

theorem heatForce_start (f : Path T) : heatForce hT back k f (heatTime hT back) = 0 := by
  simp [heatForce, response]

theorem heatForce_comm (L : Vec →ₗ[ℝ] Vec) (f g : Path T) (he : ∀ s, L (f s) = g s)
    (t : Icc (0 : ℝ) T) :
    L (heatForce hT back k f t) = heatForce hT back k g t := by
  let A := LinearMap.toContinuousLinearMap L
  have hs (s : ℝ) : A (source hT back k f s) = source hT back k g s := by
    change L (source hT back k f s) = _
    simp only [source, heatEval, map_smul, he]
  change A (response hT back k f t) = response hT back k g t
  rw [response, map_smul, ← A.intervalIntegral_comp_comm
    ((source_continuous hT back k f).intervalIntegrable _ _)]
  simp only [hs, response]

theorem heatForce_neg : heatForce hT back (-k) = heatForce hT back k := by
  apply LinearMap.ext
  intro f
  exact ContinuousMap.ext fun t => by simp [heatForce, response, source, decay_neg]

theorem heatForce_apply (f : Path T) (t : Icc (0 : ℝ) T) :
    heatForce hT back k f t =
      ∫ s in (heatTime hT back : ℝ)..(t : ℝ),
        Real.exp (heatDir back * (-d k) * ((t : ℝ) - s)) • heatDir back • heatEval hT f s := by
  change response hT back k f t = _
  rw [response, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [source, decay]
  rw [smul_smul, ← Real.exp_add, mul_sub, sub_eq_add_neg]

private theorem kernel_estimate (f : Path T) (t s : ℝ) :
    ‖kernel back k t s • heatDir back • heatEval hT f s‖ ≤ kernel back k t s * ‖f‖ := by
  rw [norm_smul, Real.norm_of_nonneg (kernel_pos _ _ _ _).le, norm_smul, Real.norm_eq_abs,
    abs_heatDir, one_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (kernel_pos _ _ _ _).le

theorem heatForce_le (f : Path T) : ‖heatForce hT back k f‖ ≤ 0.7 * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [heatForce_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans ?_
  · intro s hs
    exact (kernel_estimate hT back k f t s).trans (mul_le_of_le_one_left (norm_nonneg _)
      (kernel_le hT back k t (uIoc_subset_uIcc hs)))
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_le]
    have ha := (heatTime hT back).property
    constructor <;> linarith [ha.1, ha.2, t.property.1, t.property.2, hT.2]

private theorem kernel_mass (t : Icc (0 : ℝ) T) :
    |∫ s in (heatTime hT back : ℝ)..(t : ℝ), d k * kernel back k t s| ≤ 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => heatDir back * kernel back k t r)
      (d k * kernel back k t s) s := by
    have h := (((hasDerivAt_id' s).const_sub (t : ℝ)).const_mul (decay back k)).exp.const_mul
      (heatDir back)
    convert! h using 1
    cases back <;> simp [kernel, decay, heatDir] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by unfold kernel; fun_prop : Continuous fun s => d k * kernel back k t s).intervalIntegrable _ _),
    ← mul_sub, abs_mul, abs_heatDir, one_mul]
  have he : kernel back k t t = 1 := by simp [kernel]
  rw [he, abs_of_nonneg (sub_nonneg.mpr (kernel_le hT back k t left_mem_uIcc))]
  exact sub_le_self _ (kernel_pos _ _ _ _).le

theorem heatForce_d_le (f : Path T) : d k * ‖heatForce hT back k f‖ ≤ ‖f‖ := by
  rw [← Real.norm_of_nonneg (d_nonneg k), ← norm_smul]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  rw [ContinuousMap.smul_apply, heatForce_apply, ← intervalIntegral.integral_smul]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le
    (g := fun s => d k * kernel back k t s * ‖f‖) ?_ ?_).trans ?_
  · refine Filter.Eventually.of_forall fun s => ?_
    rw [norm_smul, Real.norm_of_nonneg (d_nonneg k), mul_assoc (d k)]
    exact mul_le_mul_of_nonneg_left (kernel_estimate hT back k f t s) (d_nonneg k)
  · exact (by unfold kernel; fun_prop :
      Continuous fun s => d k * kernel back k t s * ‖f‖).intervalIntegrable _ _
  · rw [intervalIntegral.integral_mul_const, abs_mul, abs_of_nonneg (norm_nonneg f)]
    exact mul_le_of_le_one_left (norm_nonneg _) (kernel_mass hT back k t)

theorem heatForce_wt_le (f : Path T) : wt k * ‖heatForce hT back k f‖ ≤ ‖f‖ := by
  by_cases hk : k = 0
  · subst k
    have hz : wt 0 = 1 := by simp [wt, d]
    rw [hz, one_mul]
    exact (heatForce_le hT back 0 f).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
  · have hle : wt k ≤ d k := by
      rw [← wt_sq hk, sq]
      exact le_mul_of_one_le_right (wt_pos k).le (one_le_wt k)
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (heatForce_d_le hT back k f)

theorem heatFree_deriv (x : Vec) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (heatEval hT (heatFree hT back k x))
      (heatDir back • ((-d k) • heatEval hT (heatFree hT back k x) t)) (Icc 0 T) t := by
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : heatEval hT (heatFree hT back k x) s =
      kernel back k s (heatTime hT back) • x := heatEval_eq hT _ hs
  have hd := (((hasDerivAt_id' t).sub_const (heatTime hT back : ℝ)).const_mul
    (decay back k)).exp.smul_const x
  rw [he t ht, smul_smul (heatDir back), smul_smul]
  rw [mul_one, mul_comm (Real.exp _)] at hd
  exact hd.hasDerivWithinAt.congr he (he t ht)

private theorem response_deriv (f : Path T) (t : ℝ) :
    HasDerivAt (response hT back k f)
      (heatDir back • ((-d k) • response hT back k f t + heatEval hT f t)) t := by
  have hc := source_continuous hT back k f
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (heatTime hT back : ℝ) t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := ((hasDerivAt_id' t).const_mul (decay back k)).exp.smul hi
  have hs : Real.exp (decay back k * t) • source hT back k f t =
      heatDir back • heatEval hT f t := by
    rw [source, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [mul_one, hs, add_comm, mul_comm (Real.exp _), ← smul_smul] at hd
  rw [smul_add, smul_smul (heatDir back)]
  exact hd

theorem heatForce_deriv (f : Path T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (heatEval hT (heatForce hT back k f))
      (heatDir back • ((-d k) • heatEval hT (heatForce hT back k f) t + heatEval hT f t))
      (Icc 0 T) t := by
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : heatEval hT (heatForce hT back k f) s =
      response hT back k f s := heatEval_eq hT _ hs
  rw [he t ht]
  exact (response_deriv hT back k f t).hasDerivWithinAt.congr he (he t ht)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatFree_start' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatFree_start

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatFree_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatFree_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatFree_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatFree_comm

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatFree_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatFree_neg

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatFree_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatFree_deriv

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_start' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_start

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_comm

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_neg

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_d_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_d_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_wt_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_wt_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_deriv
