import Navier.Stokes3Analytic.LongWaveShear.Chain
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The third velocity component in the spanwise-independent Kolmogorov shear.

For `e^{iax}` and `e^{imy}` Fourier conventions, this component obeys the scalar
advection-diffusion equation. The normalized coefficients of `i sin y` are
`1/2` at `1` and `-1/2` at `-1`, giving the two shifts below.
-/

namespace Navier.Stokes3Analytic.LongWaveShear

open scoped ComplexConjugate

noncomputable section

/-- The passive scalar generator on the full transverse Fourier chain. -/
def passiveGenerator (a : ℝ) (v : ℤ → ℂ) (m : ℤ) : ℂ :=
  ((-(viscosity * laplaceSymbol a m) : ℝ) : ℂ) * v m -
    ((a / 2 : ℝ) : ℂ) * (v (m - 1) - v (m + 1))

private theorem memℓp_two_iff_normSq {v : ℤ → ℂ} :
    Memℓp v 2 ↔ Summable (fun m => Complex.normSq (v m)) := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp [Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 500000 in
/-- The passive eigenmode equation on square-summable coefficients forces
square summability after application of the Laplacian symbol. -/
theorem passiveEigenmode_laplace_summable {a : ℝ} {lam : ℂ} {v : ℤ → ℂ}
    (hSq : Summable fun m => Complex.normSq (v m))
    (hEigen : ∀ m, lam * v m = passiveGenerator a v m) :
    Summable (fun m => Complex.normSq ((laplaceSymbol a m : ℂ) * v m)) := by
  have hv := memℓp_two_iff_normSq.mpr hSq
  have hMinus : Memℓp (fun m => v (m - 1)) 2 :=
    memℓp_two_iff_normSq.mpr ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hSq)
  have hPlus : Memℓp (fun m => v (m + 1)) 2 :=
    memℓp_two_iff_normSq.mpr ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hSq)
  have hShift : Memℓp (fun m => v (m - 1) - v (m + 1)) 2 := hMinus.sub hPlus
  have hTerms : Memℓp (fun m =>
      lam * v m + ((a / 2 : ℝ) : ℂ) * (v (m - 1) - v (m + 1))) 2 :=
    (hv.const_mul lam).add (hShift.const_mul _)
  have hVisc : -(viscosity : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by norm_num [viscosity]))
  have hDiagonal (m : ℤ) : (laplaceSymbol a m : ℂ) * v m =
      (-(viscosity : ℂ))⁻¹ *
        (lam * v m + ((a / 2 : ℝ) : ℂ) * (v (m - 1) - v (m + 1))) := by
    simp only [hEigen m, passiveGenerator, sub_add_cancel, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [← neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hVisc, one_mul]
  have hWeighted : Memℓp (fun m => (laplaceSymbol a m : ℂ) * v m) 2 := by
    simp only [hDiagonal]
    exact hTerms.const_mul (-(viscosity : ℂ))⁻¹
  exact memℓp_two_iff_normSq.mp hWeighted

private def correlation (shift : ℤ) (v : ℤ → ℂ) (m : ℤ) : ℝ :=
  (v (m + shift) * conj (v m)).re

private theorem correlation_summable (shift : ℤ) {v : ℤ → ℂ}
    (hSq : Summable fun m => Complex.normSq (v m)) :
    Summable (correlation shift v) := by
  have hShift : Summable fun m => Complex.normSq (v (m + shift)) :=
    (Equiv.addRight shift).summable_iff.mpr hSq
  refine Summable.of_norm_bounded ((hShift.add hSq).div_const 2) (fun m => ?_)
  rw [Real.norm_eq_abs, correlation]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖v (m + shift)‖ - ‖v m‖)]

private theorem correlation_shift (v : ℤ → ℂ) :
    (∑' m, correlation (-1) v m) = ∑' m, correlation 1 v m := by
  calc
    _ = ∑' m, correlation 1 v ((Equiv.addRight (-1 : ℤ)) m) := by
      apply tsum_congr
      intro m
      change (v (m + -1) * conj (v m)).re =
        (v (m + -1 + 1) * conj (v (m + -1))).re
      rw [show m + -1 + 1 = m by omega]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := (Equiv.addRight (-1 : ℤ)).tsum_eq _

/-- A nonzero square-summable passive eigenmode has at least the streamwise
diffusion rate. Its equation implies convergence of the transverse diffusion
pairing used in the proof. The shift terms cancel by reindexing the entire
integer chain. -/
theorem passiveEigenvalue_re_le {a : ℝ} {lam : ℂ} {v : ℤ → ℂ}
    (hSq : Summable fun m => Complex.normSq (v m)) (hNonzero : ∃ m, v m ≠ 0)
    (hEigen : ∀ m, lam * v m = passiveGenerator a v m) :
    lam.re ≤ -viscosity * a ^ 2 := by
  let transverse (m : ℤ) : ℝ := -viscosity * (m : ℝ) ^ 2 * Complex.normSq (v m)
  let shift (m : ℤ) : ℝ := (a / 2) * (correlation (-1) v m - correlation 1 v m)
  have hMinus := correlation_summable (-1) hSq
  have hPlus := correlation_summable 1 hSq
  have hShift : Summable shift := (hMinus.sub hPlus).mul_left _
  have hCancel : (∑' m, shift m) = 0 := by
    simp only [shift, tsum_mul_left, hMinus.tsum_sub hPlus, correlation_shift, sub_self, mul_zero]
  have hPair (m : ℤ) : transverse m =
      (lam.re + viscosity * a ^ 2) * Complex.normSq (v m) + shift m := by
    have he := congrArg (fun z : ℂ => (z * conj (v m)).re) (hEigen m)
    simp only [passiveGenerator, sub_mul, mul_assoc, Complex.mul_conj, Complex.mul_re
      lam (Complex.normSq (v m)), Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
      Complex.sub_re, Complex.re_ofReal_mul] at he
    simp only [laplaceSymbol, sub_eq_add_neg] at he
    dsimp only [transverse, shift, correlation]
    linarith
  have hLong := hSq.mul_left (lam.re + viscosity * a ^ 2)
  have hBalance : (∑' m, transverse m) =
      (lam.re + viscosity * a ^ 2) * (∑' m, Complex.normSq (v m)) := by
    simp only [hPair, hLong.tsum_add hShift, tsum_mul_left, hCancel, add_zero]
  have hDissipation : (∑' m, transverse m) ≤ 0 := by
    apply tsum_nonpos
    intro m
    unfold transverse
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num [viscosity]) (sq_nonneg _))
      (Complex.normSq_nonneg _)
  obtain ⟨m, hm⟩ := hNonzero
  have hMass : 0 < ∑' m, Complex.normSq (v m) :=
    hSq.tsum_pos (fun n => Complex.normSq_nonneg (v n)) m (Complex.normSq_pos.mpr hm)
  rw [hBalance] at hDissipation
  have hRate := nonpos_of_mul_nonpos_left hDissipation hMass
  linarith

/-- The coefficients of `sin y` with respect to the normalized circle measure. -/
def passiveSineCoeff (m : ℤ) : ℂ := (-firstPair m / 2) • Complex.I

/-- The mean-zero passive cell corrector on the transverse circle. -/
def passiveCorrector (m : ℤ) : ℂ := (1 / viscosity) • passiveSineCoeff m

@[simp] theorem passiveCorrector_zero : passiveCorrector 0 = 0 := by
  norm_num [passiveCorrector, passiveSineCoeff, firstPair]

/-- The scalar cell equation `-ν ∂ᵧ² χ = sin y` in Fourier coefficients. -/
theorem passiveCorrector_equation (m : ℤ) :
    (viscosity * (m : ℝ) ^ 2) • passiveCorrector m = passiveSineCoeff m := by
  by_cases h₁ : m = 1
  · subst m
    rw [passiveCorrector, smul_smul]
    norm_num [viscosity]
  by_cases h₂ : m = -1
  · subst m
    rw [passiveCorrector, smul_smul]
    norm_num [viscosity]
  simp [passiveCorrector, passiveSineCoeff, firstPair, h₁, h₂]

private theorem passive_corrector_pair (m : ℤ) :
    (passiveSineCoeff m * conj (passiveCorrector m)).re = (5 / 12) * (firstPair m) ^ 2 := by
  simp only [passiveSineCoeff, passiveCorrector, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.I_re, Complex.I_im]
  norm_num [viscosity]
  ring

/-- The passive effective diffusivity from the normalized Fourier pairing with
the scalar cell corrector. -/
theorem passiveEffectiveDiffusivity_eq :
    viscosity + (∑' m, (passiveSineCoeff m * conj (passiveCorrector m)).re) = 43 / 30 := by
  rw [tsum_eq_sum (s := {1, -1}), Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  · simp only [passive_corrector_pair]
    norm_num [firstPair, viscosity]
  · intro m hm
    have hm' : m ≠ 1 ∧ m ≠ -1 := by simpa using hm
    rw [passive_corrector_pair]
    simp [firstPair, hm'.1, hm'.2]

end

end Navier.Stokes3Analytic.LongWaveShear
