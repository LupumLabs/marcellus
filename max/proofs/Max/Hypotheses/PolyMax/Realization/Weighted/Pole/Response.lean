import Max.Hypotheses.PolyMax.Realization.Weighted.Pole.Shift

/-! # The differential of the chord-weighted moments -/

namespace Max.Hypotheses.PolyMax.Realization.Weighted.Pole

open Complex Topology Filter Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

/-- The parameter in `point` is half the rotation angle. -/
def deform (x : Data D) (j : Fin (2*L)) := point j (shift j x)

theorem deform_zero (j : Fin (2*L)) : deform (0:Data D) j = node j := by
  rw [deform, map_zero, point_zero]

theorem deform_smooth (D L : ℕ) : ContDiff ℝ 2 (deform (D := D) (L := L)) := by
  unfold deform point
  simp_rw [← ofRealCLM_apply]
  fun_prop

def signal (L k : ℕ) (x : Data D) : ℂ :=
  ∑ j : Fin (2*L), ((Fourier.sign j * gain 1 (deform x j) : ℝ) : ℂ) * deform x j ^ k

private def wave (j : Fin (2*L)) (k : ℕ) (c : ℂ) (x : Data D) : ℂ :=
  node j ^ k * exp (c * I * shift j x)

private theorem local_signal (L k : ℕ) :
    ∀ᶠ x : Data D in 𝓝 0, signal L k x =
      I * ((∑ j : Fin (2*L), wave j (L+1+k) (2*k+1) x) -
        ∑ j : Fin (2*L), wave j (L+k) (2*k-1) x) := by
  have near (j : Fin (2*L)) : Tendsto (shift (D := D) j) (𝓝 0) (𝓝 0) := by
    simpa using (shift (D := D) j).continuous.tendsto 0
  filter_upwards [eventually_all.mpr fun j : Fin (2*L) => (near j).eventually (signed_chord j)]
    with x hx
  rw [signal, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [deform, hx j, point, mul_pow, ← exp_nat_mul, wave, wave, pow_add _ (L+1), pow_add _ L]
  have plus (s : ℂ) : (2*k+1) * I * s = s*I + k * (2*s*I) := by ring
  have minus (s : ℂ) : (2*k-1) * I * s = -s*I + k * (2*s*I) := by ring
  rw [plus, minus, exp_add, exp_add]
  ring

theorem signal_zero (h : D < L) (k : ℕ) (hk : k ≤ D) :
    signal L k (0:Data D) = 0 := by
  rw [(local_signal L k).self_of_nhds]
  simp only [wave, map_zero, ofReal_zero, mul_zero, exp_zero, mul_one,
    sum_eq (by omega : 0 < L+1+k) (by omega : L+1+k < 2*L+1),
    sum_eq (by omega : 0 < L+k) (by omega : L+k < 2*L+1), sub_self]

private def slope (L k : ℕ) (c : ℂ) : Data D →L[ℝ] ℂ :=
  ∑ j : Fin (2*L), (node j ^ k * (c * I)) • ofRealCLM.comp (shift j)

private theorem sum_deriv (L k : ℕ) (c : ℂ) :
    HasFDerivAt (fun x : Data D => ∑ j : Fin (2*L), wave j k c x) (slope L k c) 0 := by
  apply HasFDerivAt.fun_sum
  intro j _
  let f := (c * I) • ofRealCLM.comp (shift (D := D) j)
  have hd := ((f.hasFDerivAt (x := 0)).cexp).const_mul (node j ^ k)
  rw [map_zero, exp_zero, one_smul] at hd
  exact hd.congr_fderiv (by rw [smul_smul])

private theorem slope_eval (L k : ℕ) (c : ℂ) (x : Data D) :
    slope L k c x = c * I * ∑ j : Fin (2*L), node j ^ k * (shift j x : ℂ) := by
  simp only [slope, _root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem signal_deriv (L k : ℕ) :
    HasFDerivAt (signal (D := D) L k)
      (I • (slope L (L+1+k) (2*k+1) - slope L (L+k) (2*k-1))) 0 :=
  (((sum_deriv L (L+1+k) (2*k+1)).sub
    (sum_deriv L (L+k) (2*k-1))).const_mul I).congr_of_eventuallyEq (local_signal L k)

theorem positive_deriv (h : D < L) (m : Fin D) :
    HasFDerivAt (signal (D := D) L (m.val+1))
      ((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.snd ℝ ℝ _)) 0 := by
  apply (signal_deriv L (m.val+1)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, smul_eq_mul, sub_apply, slope_eval, slope_eval,
    show L+(m.val+1) = L+1+m.val by omega,
    synthesis h (m.val+1) m.isLt, synthesis h m.val m.isLt.le]
  change _ = x.2 m
  calc
    _ = -I^2 * ((2 * (↑(m.val+1 : ℕ) : ℂ) - 1) * velocity D m.val x -
        (2 * (↑(m.val+1 : ℕ) : ℂ) + 1) * velocity D (m.val+1) x) := by ring
    _ = _ := by rw [I_sq, neg_neg, one_mul, velocity_step]

theorem mass_deriv (h : D < L) :
    HasFDerivAt (signal (D := D) L 0)
      (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ _)) 0 := by
  apply (signal_deriv L 0).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  have neg : ∑ j : Fin (2*L), node j ^ L * (shift j x : ℂ) = conj (velocity D 0 x) := by
    rw [← synthesis h 0 (Nat.zero_le D), map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_ofReal, reflect j 0 (by omega), starRingEnd_self_apply, Nat.sub_zero]
  rw [smul_apply, smul_eq_mul, sub_apply, slope_eval, slope_eval,
    synthesis h 0 (Nat.zero_le D), Nat.add_zero, neg, velocity_zero]
  change _ = (x.1 : ℂ)
  simp only [Nat.cast_zero, map_div₀, map_neg, conj_ofReal, map_ofNat]
  linear_combination -(x.1 : ℂ) * I_sq

end
end Max.Hypotheses.PolyMax.Realization.Weighted.Pole
