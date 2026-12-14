import Navier.Stokes3Analytic.TransientGain.Equilibrium.Model

/-! The unshifted steady residual on a finite polynomial in the imaginary-row convention. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

def ordinaryNormalReal (l : Mode) : RealRow := fun j => (ordinaryNormal l j : ℝ)

theorem ordinaryNormalReal_norm_sq (l : Mode) :
    ‖kappa equilibriumLengths l‖ ^ 2 = (Real.pi / 15) ^ 2 * rowDot (ordinaryNormalReal l) (ordinaryNormalReal l) := by
  simp only [kappa_norm_sq_eq_ordinaryNormal, ordinaryNormalReal, rowDot, Int.cast_sum, Int.cast_mul]

theorem dot_imaginaryRow (l : Mode) (v : RealRow) :
    Bilinear.dot equilibriumLengths l (imaginaryRow v) =
      -Complex.I * ((Real.pi / 15 * rowDot (ordinaryNormalReal l) v : ℝ) : ℂ) := by
  simp only [Bilinear.dot, kappa_eq_ordinaryNormal, imaginaryRow_apply, rowDot,
    ordinaryNormalReal, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem convolve_imaginaryRow_finite (a : Mode → RealRow) (s : Finset Mode)
    (hs : ∀ l ∉ s, a l = 0) (hsol : Solenoidal equilibriumLengths (fun l => imaginaryRow (a l))) (l : Mode) :
    Bilinear.convolve equilibriumLengths (fun l => imaginaryRow (a l)) (fun l => imaginaryRow (a l)) l =
      imaginaryRow (fun j => Real.pi / 15 * ∑ m ∈ s, rowDot (ordinaryNormalReal l) (a (l - m)) * a m j) := by
  rw [Bilinear.convolve, tsum_eq_sum (s := s)]
  · ext j
    change (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 3 => ℂ) j) (∑ m ∈ s, _) = _
    rw [map_sum]
    change (∑ m ∈ s, Bilinear.term equilibriumLengths (fun k => imaginaryRow (a k))
      (fun k => imaginaryRow (a k)) l m j) = _
    simp only [imaginaryRow_apply, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Bilinear.term, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Bilinear.dot_output_frequency hsol, dot_imaginaryRow, Complex.ofReal_mul]
    have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc
      _ = (Complex.I * -Complex.I) * ((Real.pi / 15 : ℝ) : ℂ) *
          ((rowDot (ordinaryNormalReal l) (a (l - m)) : ℝ) : ℂ) * (-Complex.I * (a m j : ℂ)) := by ring
      _ = _ := by rw [hI, one_mul]; ring
  · intro m hm
    simp [Bilinear.term, hs m hm]

private theorem ordinaryNormal_sq_pos {l : Mode} (hl : l ≠ 0) :
    0 < rowDot (ordinaryNormalReal l) (ordinaryNormalReal l) := by
  rw [rowDot]
  obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := by
    by_contra! he
    exact hl (funext he)
  have hcoord : ordinaryNormalReal l j ≠ 0 := by
    fin_cases j <;> simpa [ordinaryNormalReal, ordinaryNormal] using hj
  apply (mul_self_pos.mpr hcoord).trans_le
  exact Finset.single_le_sum (fun i _ => mul_self_nonneg (ordinaryNormalReal l i)) (Finset.mem_univ j)

private theorem leray_imaginaryRow (l : Mode) (hl : l ≠ 0) (v : RealRow) :
    Bilinear.leray equilibriumLengths l (imaginaryRow v) =
      imaginaryRow (fun j => let d := ordinaryNormalReal l
        v j - d j * (rowDot d v / rowDot d d)) := by
  ext j
  rw [Bilinear.leray_apply equilibriumLengths hl, dot_imaginaryRow,
    ordinaryNormalReal_norm_sq, kappa_eq_ordinaryNormal]
  simp only [imaginaryRow_apply, ordinaryNormalReal, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hnormal : ((rowDot (ordinaryNormalReal l) (ordinaryNormalReal l) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ordinaryNormal_sq_pos hl).ne'
  change _ = _
  field_simp [hpi, hnormal]
  ring

private theorem ordinaryNormalReal_zero : ordinaryNormalReal 0 = 0 := by
  ext j
  fin_cases j <;> simp [ordinaryNormalReal, ordinaryNormal]

/-- The full steady residual equals the finite flux calculation with the output normal in
the convolution and the ordinary Leray projection applied to that flux. -/
theorem steadyResidual_imaginaryRow_finite (a : Mode → RealRow) (s : Finset Mode)
    (hs : ∀ l ∉ s, a l = 0) (hsol : Solenoidal equilibriumLengths (fun l => imaginaryRow (a l))) (l : Mode) :
    steadyResidual (fun m => imaginaryRow (a m)) l =
      imaginaryRow (fun j =>
        let d := ordinaryNormalReal l
        let c : RealRow := fun k => ∑ m ∈ s, rowDot d (a (l - m)) * a m k
        ‖kappa equilibriumLengths l‖ ^ 2 / 20 * (a l j - rowReal (seedAmplitudes l) j) +
          Real.pi / 15 * (c j - d j * (rowDot d c / rowDot d d))) := by
  by_cases hl : l = 0
  · subst l
    simp [steadyResidual, equilibriumForce, Bilinear.B, Bilinear.leray, kappa_zero, ordinaryNormalReal_zero, rowDot]
    exact imaginaryRow_zero.symm
  · unfold steadyResidual equilibriumForce Bilinear.B
    rw [convolve_imaginaryRow_finite a s hs hsol l, leray_imaginaryRow l hl]
    let d := ordinaryNormalReal l
    let c : RealRow := fun k => ∑ m ∈ s, rowDot d (a (l - m)) * a m k
    have hdot (r : ℝ) : rowDot d (fun j => r * c j) = r * rowDot d c := by
      rw [rowDot, rowDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change _ + imaginaryRow (fun j => Real.pi / 15 * c j -
      d j * (rowDot d (fun k => Real.pi / 15 * c k) / rowDot d d)) - _ =
      imaginaryRow (fun j => _ + Real.pi / 15 * (c j - d j * (rowDot d c / rowDot d d)))
    ext j
    simp only [imaginaryRow_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hdot, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div]
    ring

end

end Navier.Stokes3Analytic.TransientGain
