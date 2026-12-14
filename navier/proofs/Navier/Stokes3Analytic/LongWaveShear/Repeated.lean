import Navier.Stokes3Analytic.LongWaveShear.Domain
import Navier.Stokes3Analytic.LongWaveShear.ShearAction

/-! The reconstructed velocity is an eigenmode of the repeated-cell coefficient generator. -/

namespace Navier.Stokes3Analytic.LongWaveShear

open Bilinear

noncomputable section

/-- The linearized Navier–Stokes generator about `(sin y, 0, 0)` on the repeated cell. -/
def repeatedGenerator (M : ℕ) (hM : 0 < M) (z : Coeff) : Coeff :=
  let L := repeatedLengths M hM
  (viscosity : ℂ) • Momentum.lapCoeff L z - B L shear z - B L z shear

private theorem realSector_apply_positive {a : ℝ} {phi : ℤ → ℝ} {l : Mode}
    (hl : l 0 = 1 ∧ l 2 = 0) (i : Fin 3) :
    realSector a phi l i = velocity a phi (l 1) i / 2 := by
  simp [realSector, positiveSector, hl]

private theorem realSector_eq_zero_off {a : ℝ} {phi : ℤ → ℝ} {l : Mode}
    (hp : ¬ (l 0 = 1 ∧ l 2 = 0)) (hn : ¬ ((-l) 0 = 1 ∧ (-l) 2 = 0)) :
    realSector a phi l = 0 := by
  ext i
  simp only [realSector, positiveSector, if_neg hp, if_neg hn, PiLp.toLp_apply,
    PiLp.zero_apply, map_zero, add_zero, zero_div]

private theorem repeatedGenerator_isReal (M : ℕ) (hM : 0 < M) {z : Coeff}
    (hz : IsReal z) : IsReal (repeatedGenerator M hM z) := by
  intro l i
  have hleft := B_isReal shear_isReal hz (summable_norm_term_shear_left M hM z) l i
  have hright := B_isReal hz shear_isReal (summable_norm_term_shear_right M hM z) l i
  simp only [repeatedGenerator, Momentum.lapCoeff, Pi.sub_apply, Pi.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, kappa_neg, norm_neg,
    hleft, hright, hz l i, map_sub, map_mul, Complex.conj_ofReal]

private theorem repeated_momentum_positive {M : ℕ} (hM : 0 < M) {lam : ℝ}
    {phi : ℤ → ℝ} (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (l : Mode)
    (hl : l 0 = 1 ∧ l 2 = 0) :
    let a : ℝ := 1 / M
    let L := repeatedLengths M hM
    let z := realSector a phi
    (harmonicDiagonal a lam (l 1) : ℂ) • z l + convolve L shear z l +
      convolve L z shear l + (Complex.I * pressure a lam phi (l 1) / 2) • kappaC L l = 0 := by
  dsimp only
  have ha : 0 < (1 : ℝ) / M := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  obtain ⟨h₀, h₁, h₂⟩ := h.velocity_momentum ha (l 1)
  have hm : (l - shearMode 1) 0 = 1 ∧ (l - shearMode 1) 2 = 0 := by
    simpa [Pi.sub_apply, shearMode] using hl
  have hp : (l + shearMode 1) 0 = 1 ∧ (l + shearMode 1) 2 = 0 := by
    simpa [Pi.add_apply, shearMode] using hl
  have hm₁ : (l - shearMode 1) 1 = l 1 - 1 := rfl
  have hp₁ : (l + shearMode 1) 1 = l 1 + 1 := rfl
  rw [convolve_shear_left, convolve_shear_right, repeatedKappa_first, hl.1, Int.cast_one]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply,
    realSector_apply_positive hl, realSector_apply_positive hm, realSector_apply_positive hp,
    hm₁, hp₁, kappaC]
  fin_cases i
  · simp [repeatedKappa_first, hl.1]
    simp [momentumResidual] at h₀
    linear_combination (1 / 2 : ℂ) * h₀
  · simp [repeatedKappa_second]
    simp [momentumResidual] at h₁
    linear_combination (1 / 2 : ℂ) * h₁
  · simp [repeatedKappa_third, hl.2]
    simp [momentumResidual] at h₂
    linear_combination (1 / 2 : ℂ) * h₂

private theorem StreamEigenmode.repeated_realSector_eigen_positive {M : ℕ} (hM : 0 < M)
    {lam : ℝ} {phi : ℤ → ℝ} (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (l : Mode)
    (hl : l 0 = 1 ∧ l 2 = 0) :
    let z := realSector (1 / (M : ℝ)) phi
    repeatedGenerator M hM z l = (lam : ℂ) • z l := by
  let a : ℝ := 1 / M
  let L := repeatedLengths M hM
  let z := realSector a phi
  change repeatedGenerator M hM z l = _
  have hlne : l ≠ 0 := by
    intro hzero
    simp [hzero] at hl
  let P := (ℂ ∙ kappaC L l)ᗮ.starProjection
  have hfix : P (z l) = z l := Submodule.starProjection_eq_self_iff.mpr <|
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [← dot_eq_inner]
      exact realSector_solenoidal M hM phi l)
  have hgrad : P (kappaC L l) = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr <|
    Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)
  have hprojected := congrArg P (repeated_momentum_positive hM h l hl)
  change P ((harmonicDiagonal a lam (l 1) : ℂ) • z l + convolve L shear z l +
    convolve L z shear l + (Complex.I * pressure a lam phi (l 1) / 2) • kappaC L l) = P 0
    at hprojected
  simp only [map_add, map_smul, map_zero, hfix, hgrad, smul_zero, add_zero] at hprojected
  have hB (x y : Coeff) : P (convolve L x y l) = B L x y l :=
    (leray_eq_starProjection L hlne _).symm
  rw [hB, hB, harmonicDiagonal, ← repeatedKappa_sq_positive M hM l hl,
    Complex.ofReal_add, Complex.ofReal_mul] at hprojected
  change (viscosity : ℂ) • Momentum.lapCoeff L z l - B L shear z l - B L z shear l =
    (lam : ℂ) • z l
  simp only [Momentum.lapCoeff, Complex.ofReal_neg, neg_smul, smul_neg, smul_smul]
  apply sub_eq_zero.mp
  calc
    _ = -(((lam : ℂ) + (viscosity : ℂ) * (↑(‖kappa L l‖ ^ 2) : ℂ)) • z l +
        B L shear z l + B L z shear l) := by
      rw [add_smul]
      abel
    _ = 0 := by rw [hprojected, neg_zero]

/-- The full viscous generator on the repeated cell has the paired real velocity eigenmode. -/
theorem StreamEigenmode.repeated_realSector_eigen {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    let z := realSector (1 / (M : ℝ)) phi
    repeatedGenerator M hM z = (lam : ℂ) • z := by
  let a : ℝ := 1 / M
  let z := realSector a phi
  change repeatedGenerator M hM z = (lam : ℂ) • z
  funext l
  by_cases hp : l 0 = 1 ∧ l 2 = 0
  · exact h.repeated_realSector_eigen_positive hM l hp
  by_cases hn : (-l) 0 = 1 ∧ (-l) 2 = 0
  · ext i
    have hz := realSector_isReal a phi
    have hg := repeatedGenerator_isReal M hM hz (-l) i
    have hv := hz (-l) i
    rw [neg_neg] at hg hv
    have he := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i)
      (h.repeated_realSector_eigen_positive hM (-l) hn)
    change repeatedGenerator M hM z l i = (lam : ℂ) * z l i
    rw [hg, hv, he, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hzero : z l = 0 := realSector_eq_zero_off hp hn
  have hminus : z (l - shearMode 1) = 0 := realSector_eq_zero_off
    (by simpa [Pi.sub_apply, shearMode] using hp)
    (by
      change ¬ (-(l 0 - 0) = 1 ∧ -(l 2 - 0) = 0)
      simpa only [Pi.neg_apply, sub_zero] using hn)
  have hplus : z (l + shearMode 1) = 0 := realSector_eq_zero_off
    (by simpa [Pi.add_apply, shearMode] using hp)
    (by
      change ¬ (-(l 0 + 0) = 1 ∧ -(l 2 + 0) = 0)
      simpa only [Pi.neg_apply, add_zero] using hn)
  simp [repeatedGenerator, Momentum.lapCoeff, B, convolve_shear_left, convolve_shear_right,
    hzero, hminus, hplus, Lattice.leray_zero]

/-- The same shear has a positive primitive energy gap and a growing real velocity
eigenmode in the repeated-cell `H²` domain for every streamwise repetition of at least ten
cells. -/
theorem coercive_shear_growing_repetition (M : ℕ) (hM : 10 ≤ M) :
    let hM' : 0 < M := by omega
    let L := repeatedLengths M hM'
    Energy.Coercive viscosity primitiveLengths (⊤ : AddSubgroup Mode) shear (1 / 10) ∧
      ∃ (lam : ℝ) (z : Coeff), Energy.Admissible (⊤ : AddSubgroup Mode) L z ∧ z ≠ 0 ∧
        Summable (fun l : Mode => ‖kappa L l‖ ^ 4 * ‖z l‖ ^ 2) ∧
        repeatedGenerator M hM' z = (lam : ℂ) • z ∧
        29 / (150 * (M : ℝ) ^ 2) ≤ lam ∧ 0 < lam := by
  let hpos : 0 < M := by omega
  obtain ⟨lam, phi, h, hlow, hrate⟩ := exists_growing_repetition M hM
  obtain ⟨hreal, hmean, hsol, hne⟩ := h.repeated_realSector hpos
  refine ⟨shear_primitive_coercive, lam, realSector (1 / (M : ℝ)) phi, ?_, hne,
    h.repeated_realSector_h2 hpos, h.repeated_realSector_eigen hpos, hlow, hrate⟩
  exact ⟨fun l hl => (hl (AddSubgroup.mem_top l)).elim, hreal, hmean, hsol,
    h.repeated_realSector_inE hpos, h.repeated_realSector_inD hpos⟩

end

end Navier.Stokes3Analytic.LongWaveShear
