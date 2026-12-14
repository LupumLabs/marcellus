import Max.Hypotheses.Electrostatics.KernelLatitudeAdjoint
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Transferring the circular average to a polynomial test

The normalized mean contracts uniform errors. Both interval pairings
therefore pass to the same limit under polynomial approximation.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r c : ℝ}

open Set

variable {f g w : ℝ → ℝ} {M ε t : ℝ}

private theorem mean_bound (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, |f x| ≤ M) : |mean c f t| ≤ M := by
  have pos : 0 < 2*Real.pi := by positivity
  rw [mean, average, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
      (f := fun φ => f (dot c t φ)) fun φ _ => by
        rw [Real.norm_eq_abs]
        exact bound _ (dot_mem hc ht φ)

private theorem mean_error (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, |f x - g x| ≤ ε) :
    |mean c f t - mean c g t| ≤ ε := by
  have cont (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (-1) 1)) :
      Continuous (fun φ => u (dot c t φ)) :=
    hu.comp_continuous (by unfold dot; fun_prop) (dot_mem hc ht)
  have eq : mean c (fun s => f s - g s) t = mean c f t - mean c g t := by
    unfold mean average
    rw [intervalIntegral.integral_sub ((cont f hf).intervalIntegrable _ _)
      ((cont g hg).intervalIntegrable _ _), sub_div]
  rw [← eq]
  exact mean_bound hc ht bound

private theorem test_error (hw : ContinuousOn w (Icc (-1) 1))
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (weight : ∀ x ∈ Icc (-1:ℝ) 1, |w x| ≤ M)
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, |f x - g x| ≤ ε) :
    |(∫ t in (-1:ℝ)..1, w t * f t) - (∫ t in (-1:ℝ)..1, w t * g t)| ≤ M*ε*2 := by
  have le : (-1:ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le le]; exact hw.mul hf))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le le]; exact hw.mul hg))]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t => w t * f t - w t * g t) (C := M*ε) (by
      rw [uIoc_of_le le]
      intro t ht
      have h := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (weight t h) (bound t h) (abs_nonneg _) ((abs_nonneg _).trans (weight t h)))
  norm_num [Real.norm_eq_abs] at h
  exact h

theorem mean_adjoint (dim : finrank ℝ V = 3) (a : UnitNode V)
    (hc : c ∈ Icc (-1:ℝ) 1) (p : ℝ[X]) (hf : ContinuousOn f (Icc (-1) 1)) :
    (∫ t in (-1:ℝ)..1, p.eval t * mean c f t) =
      ∫ t in (-1:ℝ)..1, mean c (fun s => p.eval s) t * f t := by
  have hm : ContinuousOn (mean c f) (Icc (-1) 1) := by
    have h : Continuous (Function.uncurry
        (fun t : Icc (-1:ℝ) 1 => fun φ => f (dot c t φ))) :=
      hf.comp_continuous (show Continuous (fun z : Icc (-1:ℝ) 1 × ℝ => dot c z.1 z.2) by
        unfold dot; fun_prop) (fun z => dot_mem hc z.1.2 z.2)
    exact continuousOn_iff_continuous_restrict.2
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) h 0 (2*Real.pi)).div_const _)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuousOn
  let M := |B|+1
  have pos : 0 < M := by unfold M; positivity
  have hp (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |p.eval t| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hB t ht).trans ((le_abs_self _).trans (by unfold M; linarith))
  by_contra hne
  have gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  generalize hd : |(_ : ℝ) - _| = d at gap
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf (d/(8*M)) (by positivity)
  have bound := fun t ht => (hq t ht).le
  have left := test_error p.continuousOn (mean_poly_cont c q).continuousOn hm hp
    (fun t ht => mean_error hc ht q.continuousOn hf bound)
  have right := test_error (mean_poly_cont c p).continuousOn q.continuousOn hf
    (fun t ht => mean_bound hc ht hp) bound
  rw [polynomial_adjoint dim a hc p q] at left
  simp_rw [mul_comm (q.eval _) (mean c _ _)] at left
  have scale : M * (d / (8*M)) * 2 = d/4 := by field_simp; ring
  rw [scale, abs_le] at left right
  rw [abs_eq (by linarith : 0 ≤ d)] at hd
  rcases hd with hd | hd <;> linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
