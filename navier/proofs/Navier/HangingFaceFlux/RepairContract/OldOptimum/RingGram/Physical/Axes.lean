import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Basis
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Physical.Window
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Arithmetic

/-! Exact scalar integrals of the physical axis shapes, slopes and RT₀ weights. -/

open MeasureTheory Set

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

open FiniteComparison.SplitRT0 (polynomialValue)
open TargetGap (lo hi)
open PhysicalRT0 (centeredCoordinate referenceCoordinate)

noncomputable section

private theorem interval_moment {m n : ℕ} (a b : ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) :
    (∫ x in (a : ℝ)..(b : ℝ), polynomialValue p x * polynomialValue q x) =
      (axisProductMoment a b p q : ℝ) := by
  let term (i : Fin m) (j : Fin n) (x : ℝ) :=
    ((p i : ℝ) * (q j : ℝ)) * x ^ (i.val + j.val)
  have expand (x : ℝ) : polynomialValue p x * polynomialValue q x = ∑ i, ∑ j, term i j x := by
    unfold polynomialValue
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, term, pow_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ht (i : Fin m) (j : Fin n) : Continuous (term i j) := by unfold term; fun_prop
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => ht i j)).intervalIntegrable a b)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (ht _ j).intervalIntegrable a b),
    term, intervalIntegral.integral_const_mul, integral_pow]
  push_cast [axisProductMoment]
  rfl

private theorem window_value (m : Fin 3) :
    (Icc (0 : ℝ) 1).EqOn (axisWindow m) (polynomialValue (axisCoefficients m)) := by
  intro x hx
  rw [axisWindow, PolynomialCauchy.window_on hx, sub_zero]
  fin_cases m <;> norm_num [axisCoefficients, polynomialValue, Fin.sum_univ_succ] <;> ring

private theorem shape_derivative (m : Fin 3) (x : ℝ) :
    HasDerivAt (axisShape m) (polynomialValue (slopeCoefficients m) x) x := by
  have hx := hasDerivAt_id x
  have h := (((hx.pow 3).mul (((hasDerivAt_const x (1:ℝ)).sub hx).pow 3)).mul
    (((hx.const_mul 2).sub_const 1).pow m.val))
  change HasDerivAt (axisShape m) _ x at h
  apply h.congr_deriv
  fin_cases m <;> norm_num [slopeCoefficients, axisCoefficients, polynomialValue, Fin.sum_univ_succ, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply] <;> ring

private theorem window_derivative (m : Fin 3) :
    (Icc (0 : ℝ) 1).EqOn (deriv (axisWindow m)) (polynomialValue (slopeCoefficients m)) := by
  intro x hx
  have eqn : (Icc (0 : ℝ) 1).EqOn (axisWindow m) (axisShape m) := fun y hy => by
    simp [axisWindow, axisShape, PolynomialCauchy.window_on hy]
  have hp := ((shape_derivative m x).hasDerivWithinAt.congr_of_mem eqn hx).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)
  rwa [DifferentiableAt.derivWithin ((axisWindow_smooth m).differentiable (by norm_num) x)
    (uniqueDiffOn_Icc_zero_one x hx)] at hp

private theorem physical_moment {m n : ℕ} {f g : ℝ → ℝ} {p : Fin m → ℚ} {q : Fin n → ℚ}
    (a b : ℚ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : (Icc (0 : ℝ) 1).EqOn f (polynomialValue p))
    (hg : (Icc (0 : ℝ) 1).EqOn g (polynomialValue q)) :
    (∫ x in (a : ℝ)..(b : ℝ), f x * g x) = (axisProductMoment a b p q : ℝ) := by
  rw [← interval_moment]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by exact_mod_cast hab)]
  intro x hx
  have h : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by exact_mod_cast ha) hx.1,
    le_trans hx.2 (by exact_mod_cast hb)⟩
  exact congrArg₂ (· * ·) (hf h) (hg h)

theorem window_mass (m n : Fin 3) :
    (∫ x : ℝ in 0..1, axisWindow m x * axisWindow n x) = (axisMass m n : ℝ) := by
  rw [axisMass_eq_moment]
  simpa only [Rat.cast_zero, Rat.cast_one] using
    physical_moment 0 1 (by decide) (by decide) (by decide) (window_value m) (window_value n)

theorem window_stiffness (m n : Fin 3) :
    (∫ x : ℝ in 0..1, deriv (axisWindow m) x * deriv (axisWindow n) x) =
      (axisStiffness m n : ℝ) := by
  rw [axisStiffness_eq_moment]
  simpa only [Rat.cast_zero, Rat.cast_one] using
    physical_moment 0 1 (by decide) (by decide) (by decide) (window_derivative m) (window_derivative n)

private theorem half_moment {m n : ℕ} {f g : ℝ → ℝ} {p : Fin m → ℚ} {q : Fin n → ℚ}
    (c : Fin 2) (hf : (Icc (0 : ℝ) 1).EqOn f (polynomialValue p))
    (hg : (Icc (0 : ℝ) 1).EqOn g (polynomialValue q)) :
    (∫ x in lo c..hi c, f x * g x) =
      (axisProductMoment ((c.val:ℚ)/2) ((c.val:ℚ)/2 + 1/2) p q : ℝ) := by
  have h := physical_moment ((c.val:ℚ)/2) ((c.val:ℚ)/2 + 1/2)
    (by linarith) (by positivity) (by fin_cases c <;> norm_num) hf hg
  push_cast at h
  exact h

private theorem constant_value : (Icc (0 : ℝ) 1).EqOn (fun _ => 1)
    (polynomialValue (![1] : Fin 1 → ℚ)) := fun _ _ => by simp [polynomialValue]

private theorem centered_value (c : Fin 2) : (Icc (0 : ℝ) 1).EqOn (centeredCoordinate c)
    (polynomialValue (![-4*((c.val:ℚ)/2)-1, 4] : Fin 2 → ℚ)) := by
  intro x _
  norm_num [centeredCoordinate, referenceCoordinate, lo, polynomialValue, Fin.sum_univ_two]
  ring

theorem window_mean (c : Fin 2) (m : Fin 3) :
    (∫ x in lo c..hi c, axisWindow m x) = (axisMean c m : ℝ) := by
  rw [axisMean_eq_moment]
  simpa only [mul_one] using half_moment c (window_value m) constant_value

theorem window_centered (c : Fin 2) (m : Fin 3) :
    (∫ x in lo c..hi c, axisWindow m x * centeredCoordinate c x) = (axisCentered c m : ℝ) := by
  rw [axisCentered_eq_moment]
  exact half_moment c (window_value m) (centered_value c)

theorem window_derivative_mean (c : Fin 2) (m : Fin 3) :
    (∫ x in lo c..hi c, deriv (axisWindow m) x) = (axisDerivative c m : ℝ) := by
  rw [axisDerivative_eq_moment]
  simpa only [mul_one] using half_moment c (window_derivative m) constant_value

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram
