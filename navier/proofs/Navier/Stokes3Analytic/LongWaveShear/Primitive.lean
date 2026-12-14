import Navier.Stokes3Analytic.LongWaveShear.Witness
import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.Moment

/-! The exact same-cell energy gap for the shear used in the long-wave chain. -/

namespace Navier.Stokes3Analytic.LongWaveShear

open Bilinear Energy

noncomputable section

def primitiveLengths : Lengths :=
  ⟨fun _ => 2 * Real.pi, fun _ => mul_pos (by norm_num) Real.pi_pos⟩

@[simp] theorem primitiveKappa_apply (l : Mode) (i : Fin 3) :
    kappa primitiveLengths l i = (l i : ℝ) := by
  rw [kappa_apply]
  change 2 * Real.pi * (l i : ℝ) / (2 * Real.pi) = (l i : ℝ)
  exact (div_eq_iff (by positivity)).2 (mul_comm _ _)

def shearMode (m : ℤ) : Mode := ![0, m, 0]

private theorem neg_shearMode (m : ℤ) : -shearMode m = shearMode (-m) := by
  funext i
  fin_cases i <;> simp [shearMode]

def shearSupport : Finset Mode := {shearMode 1, shearMode (-1)}

private theorem shearModes_ne : shearMode 1 ≠ shearMode (-1) := by
  intro h
  have h₁ := congrFun h 1
  norm_num [shearMode] at h₁

/-- The Fourier coefficients of `(sin y, 0, 0)` on the `2π` cube. -/
def shear : Coeff := fun l =>
  (if l = shearMode 1 then -(Complex.I / 2) else
    if l = shearMode (-1) then Complex.I / 2 else 0) • EuclideanSpace.single 0 (1 : ℂ)

theorem shear_finiteSupport : FiniteSupport shearSupport shear := by
  intro l hl
  have h : l ≠ shearMode 1 ∧ l ≠ shearMode (-1) := by simpa [shearSupport] using hl
  simp [shear, h.1, h.2]

theorem shear_meanZero : MeanZero shear := by
  apply shear_finiteSupport 0
  have hr (m : ℤ) (hm : m ≠ 0) : (0 : Mode) ≠ shearMode m := by
    intro h
    have h' := congrFun h 1
    exact hm (by simpa [shearMode] using h'.symm)
  simp [shearSupport, hr 1 (by norm_num), hr (-1) (by norm_num)]

theorem shear_isReal : IsReal shear := by
  intro l i
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    change starRingEnd ℂ ((2 : ℕ) : ℂ) = _
    rw [map_natCast]
    norm_num
  have hneg (m : ℤ) : -l = shearMode m ↔ l = shearMode (-m) := by
    rw [neg_eq_iff_eq_neg, neg_shearMode]
  by_cases h₁ : l = shearMode 1
  · subst l
    fin_cases i <;> simp [shear, neg_shearMode, shearModes_ne.symm, htwo, neg_div]
  by_cases h₂ : l = shearMode (-1)
  · subst l
    fin_cases i <;> simp [shear, neg_shearMode, shearModes_ne.symm, htwo, neg_div]
  have h₃ : -l ≠ shearMode 1 := fun h => h₂ ((hneg 1).mp h)
  have h₄ : -l ≠ shearMode (-1) := fun h => h₁ (by simpa using (hneg (-1)).mp h)
  simp [shear, h₁, h₂, h₃, h₄]

theorem shear_solenoidal : Solenoidal primitiveLengths shear := by
  intro l
  by_cases h₁ : l = shearMode 1
  · subst l
    simp [shear, shearMode]
  by_cases h₂ : l = shearMode (-1)
  · subst l
    simp [shear, shearMode]
  simp [shear, h₁, h₂]

theorem shear_H_zero : H 0 primitiveLengths shear = 1 := by
  rw [H_zero_eq_sum shear_finiteSupport, shearSupport, Finset.sum_pair shearModes_ne]
  have hn (m : ℤ) : ‖kappa primitiveLengths (shearMode m)‖ ^ 2 = (m : ℝ) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, shearMode]
  have hp : ‖kappa primitiveLengths (shearMode 1)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
    simpa only [Int.cast_one] using hn 1
  have hm : ‖kappa primitiveLengths (shearMode (-1))‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
    simpa only [Int.cast_neg, Int.cast_one, neg_sq] using hn (-1)
  norm_num [shear, shearModes_ne.symm, hp, hm, norm_smul, norm_div]

theorem primitive_energy_le_enstrophy {w : Coeff} (hmean : MeanZero w)
    (he : InE w) (hd : InD primitiveLengths w) :
    energy w ≤ enstrophy primitiveLengths w := by
  apply he.tsum_le_tsum _ hd
  intro l
  by_cases hl : l = 0
  · subst l
    simp [show w 0 = 0 from hmean]
  have hgap : (1 : ℝ) ≤ ‖kappa primitiveLengths l‖ := by
    simpa [primitiveLengths, div_self (show (2 : ℝ) * Real.pi ≠ 0 by positivity)]
      using Moment.gap_full primitiveLengths hl
  have hgap₂ : (1 : ℝ) ≤ ‖kappa primitiveLengths l‖ ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hgap 2
  simpa using mul_le_mul_of_nonneg_right hgap₂ (sq_nonneg ‖w l‖)

/-- Coercivity on all three-dimensional primitive-cell perturbations with zero mean. -/
theorem shear_primitive_coercive :
    Coercive viscosity primitiveLengths (⊤ : AddSubgroup Mode) shear (1 / 10) := by
  intro w hw
  obtain ⟨_, hreal, hmean, _, he, hd⟩ := hw
  have hh := primitive_energy_le_enstrophy hmean he hd
  have hs := strain_le shear_finiteSupport shear_solenoidal hreal he
  rw [shear_H_zero] at hs
  unfold energyForm viscosity
  linarith [(abs_le.mp hs).1]

theorem shear_self_advection_zero : B primitiveLengths shear shear = 0 := by
  have hdot (l m : Mode) (hm : m ∈ shearSupport) :
      dot primitiveLengths m (shear (l - m)) = 0 := by
    have hm₀ : m 0 = 0 := by
      simp [shearSupport] at hm
      rcases hm with rfl | rfl <;> rfl
    unfold dot shear
    split
    · simp [hm₀]
    · split <;> simp [hm₀]
  funext l
  rw [B, convolve_eq_sum shear_finiteSupport]
  have hz : (∑ m ∈ shearSupport, term primitiveLengths shear shear l m) = 0 :=
    Finset.sum_eq_zero (fun m hm => by simp [term, hdot l m hm])
  rw [hz, Lattice.leray_zero]
  rfl

end

end Navier.Stokes3Analytic.LongWaveShear
