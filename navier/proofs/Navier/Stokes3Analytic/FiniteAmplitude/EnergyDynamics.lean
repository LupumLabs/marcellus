import Navier.Stokes3Analytic.FiniteAmplitude.EnergyComparison

/-! Real energy testing of the odd/even perturbation equations. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The spatial inputs for the projected perturbation equation. For periodic
Navier–Stokes the ambient space uses the averaged physical inner product
and the domain is the real solenoidal mean-zero `H²` subspace. The linear
operator contains viscosity and both advection terms around the base.
The bilinear operator includes the minus sign and Leray projection. -/
structure EnergyForms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (nu S : ℝ) where
  domain : Submodule ℝ H
  linear : domain →ₗ[ℝ] H
  advection : domain →ₗ[ℝ] domain →ₗ[ℝ] H
  gradientNorm : domain → ℝ
  spatialSup : domain → ℝ
  gradient_nonneg : ∀ v, 0 ≤ gradientNorm v
  strain_bound : ∀ v : domain,
    ⟪(v : H), linear v⟫_ℝ ≤ S * ‖(v : H)‖ ^ 2 - nu * gradientNorm v ^ 2
  skew_advection : ∀ x y z : domain,
    ⟪(z : H), advection x y⟫_ℝ = -⟪(y : H), advection x z⟫_ℝ
  self_tensor : ∀ x z : domain, |⟪(z : H), advection x x⟫_ℝ| ≤
    (spatialSup x * ‖(x : H)‖ / Real.sqrt 3) * gradientNorm z
  mixed_tensor : ∀ x y z : domain, |⟪(z : H), advection x y + advection y x⟫_ℝ| ≤
    (2 * spatialSup x * ‖(y : H)‖ / Real.sqrt 3) * gradientNorm z

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nu S D lambda T a : ℝ}

/-- An admitted real trajectory of the parity equations and its linear
comparison. `p` and `q` are the orthogonal odd and even parts of the
perturbation. Absolute continuity is in the RMS space, with the equations
tested at almost every time where the fields lie in the operator domain. -/
structure ParityTrajectory (forms : EnergyForms H nu S) (D lambda T a : ℝ) (f : H)
    (p q u : ℝ → H) (oddSup : ℝ → ℝ) : Prop where
  unit_initial : ‖f‖ = 1
  odd_initial : p 0 = a • f
  even_initial : q 0 = 0
  linear_initial : u 0 = f
  orthogonal : ∀ t ∈ Icc 0 T, ⟪p t, q t⟫_ℝ = 0
  odd_ac : AbsolutelyContinuousOnInterval p 0 T
  even_ac : AbsolutelyContinuousOnInterval q 0 T
  linear_ac : AbsolutelyContinuousOnInterval u 0 T
  sup_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ oddSup t
  sup_growth : ∀ t ∈ Icc 0 T, oddSup t ≤ D * |a| * Real.exp (lambda * t)
  equations : ∀ᵐ t, t ∈ Icc 0 T →
    ∃ P Q U : forms.domain, (P : H) = p t ∧ (Q : H) = q t ∧ (U : H) = u t ∧
      forms.spatialSup P ≤ oddSup t ∧
      HasDerivAt p (forms.linear P + forms.advection P Q + forms.advection Q P) t ∧
      HasDerivAt q (forms.linear Q + forms.advection P P + forms.advection Q Q) t ∧
      HasDerivAt u (forms.linear U) t

omit [InnerProductSpace ℝ H] in
private theorem norm_sq_ac {v : ℝ → H} (hv : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖ ^ 2) 0 T := by
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖v t‖) 0 T := by
    rw [absolutelyContinuousOnInterval_iff] at hv ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hv ε hε
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans_lt (h E hE hlen)
    simpa only [dist_eq_norm] using dist_norm_norm_le (v (E.2 i).1) (v (E.2 i).2)
  simpa only [pow_two] using hn.fun_mul hn

theorem EnergyForms.self_advection_cancel (forms : EnergyForms H nu S)
    (x y : forms.domain) : ⟪(y : H), forms.advection x y⟫_ℝ = 0 := by
  linarith only [forms.skew_advection x y y]

variable {forms : EnergyForms H nu S} {f : H} {p q u : ℝ → H} {oddSup : ℝ → ℝ}

theorem ParityTrajectory.initial_energy
    (h : ParityTrajectory forms D lambda T a f p q u oddSup) :
    ‖p 0 + q 0‖ ^ 2 = a ^ 2 := by
  rw [h.odd_initial, h.even_initial, add_zero, norm_smul, h.unit_initial, mul_one,
    Real.norm_eq_abs, sq_abs]

theorem ParityTrajectory.gain_eq_ratio
    (h : ParityTrajectory forms D lambda T a f p q u oddSup) (t : ℝ) :
    normalizedGain a (p t + q t) = ‖p t + q t‖ ^ 2 / ‖p 0 + q 0‖ ^ 2 := by
  rw [h.initial_energy, normalizedGain]

/-- Summing the parity equations gives the full self-advection, whose real
energy pairing vanishes by skew-adjointness in its transported argument. -/
theorem ParityTrajectory.total_dissipative
    (h : ParityTrajectory forms D lambda T a f p q u oddSup) :
    ∀ᵐ t, t ∈ Icc 0 T → ∃ g : ℝ,
      deriv (fun s => ‖p s + q s‖ ^ 2) t / 2 ≤ S * ‖p t + q t‖ ^ 2 - nu * g ^ 2 := by
  filter_upwards [h.equations] with t heq ht
  obtain ⟨P, Q, U, hP, hQ, _, _, dp, dq, _⟩ := heq ht
  let W := P + Q
  have hW : (W : H) = p t + q t := by simp [W, hP, hQ]
  have dw : HasDerivAt (fun s => p s + q s) (forms.linear W + forms.advection W W) t := by
    convert dp.fun_add dq using 1
    simp only [W, map_add, LinearMap.add_apply]
    abel
  refine ⟨forms.gradientNorm W, ?_⟩
  rw [dw.norm_sq.deriv, ← hW, inner_add_right, forms.self_advection_cancel W W, add_zero]
  linarith only [forms.strain_bound W]

/-- The total energy bound controls the RMS norm of the orthogonal odd part. -/
theorem ParityTrajectory.odd_rms_le
    (h : ParityTrajectory forms D lambda T a f p q u oddSup) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖p t‖ ≤ |a| * Real.exp (S * t) := by
  have rate : ∀ᵐ s, s ∈ Icc 0 T →
      deriv (fun x => ‖p x + q x‖ ^ 2) s ≤ 2 * S * ‖p s + q s‖ ^ 2 + (fun _ => 0) s := by
    filter_upwards [h.total_dissipative] with s hs hmem
    obtain ⟨g, hgs⟩ := hs hmem
    linarith only [hgs, mul_nonneg hnu (sq_nonneg g)]
  have energy := energy_le_of_deriv_le (norm_sq_ac (h.odd_ac.fun_add h.even_ac))
    continuous_const rate ht
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, h.initial_energy] at energy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  calc
    ‖p t‖ ^ 2 ≤ ‖p t + q t‖ ^ 2 := by
      simp only [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real (h.orthogonal t ht)]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    _ ≤ Real.exp (2 * S * t) * a ^ 2 := energy
    _ = (|a| * Real.exp (S * t)) ^ 2 := by
      rw [mul_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add, mul_comm]
      congr 2
      ring

/-- Testing the exact even equation cancels its own advection. Testing the
odd-minus-linear equation keeps the mixed return. -/
theorem ParityTrajectory.energyBounds (h : ParityTrajectory forms D lambda T a f p q u oddSup)
    (hnu : 0 ≤ nu) : EnergyBounds nu S D lambda T a p q u oddSup where
  even_initial := h.even_initial
  odd_initial := h.odd_initial.trans (congrArg (fun v : H => a • v) h.linear_initial.symm)
  orthogonal := h.orthogonal
  even_ac := norm_sq_ac h.even_ac
  return_ac := norm_sq_ac (h.odd_ac.fun_sub (h.linear_ac.const_smul a))
  odd_rms := fun _ ht => h.odd_rms_le hnu ht
  sup_nonneg := h.sup_nonneg
  sup_growth := h.sup_growth
  even_dissipative := by
    filter_upwards [h.equations] with t heq ht
    obtain ⟨P, Q, U, hP, hQ, _, hsup, _, dq, _⟩ := heq ht
    have hd : deriv (fun s => ‖q s‖ ^ 2) t / 2 =
        ⟪(Q : H), forms.linear Q⟫_ℝ + ⟪(Q : H), forms.advection P P⟫_ℝ := by
      rw [dq.norm_sq.deriv, ← hQ, inner_add_right, inner_add_right,
        forms.self_advection_cancel Q Q, add_zero]
      ring
    refine ⟨forms.gradientNorm Q, ?_⟩
    rw [hd, ← hQ, ← hP]
    refine add_le_add (forms.strain_bound Q) ((le_abs_self _).trans ((forms.self_tensor P Q).trans ?_))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsup (norm_nonneg (P : H)))
        (Real.sqrt_nonneg _)) (forms.gradient_nonneg Q)
  return_dissipative := by
    filter_upwards [h.equations] with t heq ht
    obtain ⟨P, Q, U, hP, hQ, hU, hsup, dp, _, du⟩ := heq ht
    let R := P - a • U
    have hR : (R : H) = p t - a • u t := by simp [R, hP, hU]
    have dr : HasDerivAt (fun s => p s - a • u s)
        (forms.linear R + (forms.advection P Q + forms.advection Q P)) t := by
      refine (dp.fun_sub (du.fun_const_smul a)).congr_deriv ?_
      simp only [R, map_sub, map_smul]
      abel
    have hd : deriv (fun s => ‖p s - a • u s‖ ^ 2) t / 2 =
        ⟪(R : H), forms.linear R⟫_ℝ + ⟪(R : H), forms.advection P Q + forms.advection Q P⟫_ℝ := by
      rw [dr.norm_sq.deriv, ← hR, inner_add_right]
      ring
    refine ⟨forms.gradientNorm R, ?_⟩
    rw [hd, ← hR, ← hQ]
    refine add_le_add (forms.strain_bound R)
      ((le_abs_self _).trans ((forms.mixed_tensor P Q R).trans ?_))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by norm_num : (0 : ℝ) ≤ 2))
          (norm_nonneg (Q : H)))
        (Real.sqrt_nonneg _)) (forms.gradient_nonneg R)

end

end Navier.Stokes3Analytic.FiniteAmplitude
