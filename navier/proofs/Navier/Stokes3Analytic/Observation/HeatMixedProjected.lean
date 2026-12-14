import Navier.Stokes3Analytic.Observation.Tail

/-! The projected mixed pair at a common output frequency. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedProjected

open Bilinear Pressure

private theorem dot_proj_norm_sq {L : Lengths} {l : Mode} (nonzero : l ≠ 0)
    (x : EuclideanSpace ℂ (Fin 3)) :
    ((‖dot L l x‖ / ‖kappa L l‖) ^ 2 + ‖leray L l x‖ ^ 2) = ‖x‖ ^ 2 := by
  have pos : 0 < ‖kappa L l‖ := norm_pos_iff.mpr fun h => nonzero ((kappa_eq_zero_iff L l).mp h)
  have split := Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℂ ∙ kappaC L l)
  rw [Submodule.starProjection_singleton, ← leray_eq_starProjection L nonzero, ← dot_eq_inner,
    norm_smul, norm_div] at split
  simp only [RCLike.ofReal_pow, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), norm_kappaC] at split
  have scalar : ‖dot L l x‖ / ‖kappa L l‖ ^ 2 * ‖kappa L l‖ = ‖dot L l x‖ / ‖kappa L l‖ := by
    field_simp
  rw [scalar] at split
  exact split.symm

private theorem cauchy_cross {a b c d u v : ℝ}
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (c₀ : 0 ≤ c) (d₀ : 0 ≤ d)
    (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) (ha : a ^ 2 + b ^ 2 = u ^ 2) (hc : c ^ 2 + d ^ 2 = v ^ 2) :
    a * d + c * b ≤ u * v := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← ha, ← hc]
  nlinarith only [sq_nonneg (a * c - b * d)]

/-- Both projected terms share one output wave vector. -/
theorem norm_leray_dot_pair_le (L : Lengths) (l : Mode) (x y : EuclideanSpace ℂ (Fin 3)) :
    ‖leray L l (dot L l x • y + dot L l y • x)‖ ≤ ‖kappa L l‖ * ‖x‖ * ‖y‖ := by
  by_cases zero : l = 0
  · simp [leray, zero, kappa_zero]
  have q₀ : 0 < ‖kappa L l‖ :=
    norm_pos_iff.mpr fun h => zero ((kappa_eq_zero_iff L l).mp h)
  have hb := cauchy_cross (div_nonneg (norm_nonneg _) q₀.le) (norm_nonneg _)
    (div_nonneg (norm_nonneg _) q₀.le) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (dot_proj_norm_sq zero x) (dot_proj_norm_sq zero y)
  rw [leray_add, leray_smul, leray_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc
    _ = ‖kappa L l‖ * (‖dot L l x‖ / ‖kappa L l‖ * ‖leray L l y‖ +
        ‖dot L l y‖ / ‖kappa L l‖ * ‖leray L l x‖) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb q₀.le).trans_eq (mul_assoc _ _ _).symm

/-- The two mixed advection summands align the same reference and error inputs. -/
theorem norm_leray_mixed_terms_le {L : Lengths} {v e : Coeff}
    (sv : Solenoidal L v) (se : Solenoidal L e) (l m : Mode) :
    ‖leray L l (term L v e l (l - m) + term L e v l m)‖ ≤
      ‖kappa L l‖ * ‖v m‖ * ‖e (l - m)‖ := by
  rw [term, term, dot_output_frequency sv, dot_output_frequency se, sub_sub_cancel,
    ← smul_add, leray_smul, norm_smul, Complex.norm_I, one_mul]
  exact norm_leray_dot_pair_le L l _ _

/-- This factor is at most the separate derivative factors at the same shift. -/
theorem output_le_separate (L : Lengths) (j m : Mode) :
    ‖kappa L (j + m)‖ ≤ min ‖kappa L j‖ ‖kappa L (j + m)‖ + ‖kappa L m‖ := by
  rw [← min_add_add_right]
  exact le_min (norm_kappa_add_le L j m) (le_add_of_nonneg_right (norm_nonneg _))

end Navier.Stokes3Analytic.Observation.HeatMixedProjected

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.norm_leray_dot_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.norm_leray_dot_pair_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.norm_leray_mixed_terms_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.norm_leray_mixed_terms_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjected.output_le_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjected.output_le_separate
