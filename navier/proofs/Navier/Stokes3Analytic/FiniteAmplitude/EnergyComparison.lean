import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Finite-time real energy comparison for an orthogonal parity decomposition. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The time integral of the square of the Wiener growth weight, for `lambda > 0`. -/
def timeIntegral (lambda t : ℝ) : ℝ := (Real.exp (2 * lambda * t) - 1) / (2 * lambda)

/-- The RMS error bound for the normalized odd perturbation. -/
def oddError (nu S D lambda a t : ℝ) : ℝ :=
  D ^ 2 * a ^ 2 / (3 * Real.sqrt 2 * nu) * Real.exp (S * t) * timeIntegral lambda t

@[simp] theorem timeIntegral_zero (lambda : ℝ) : timeIntegral lambda 0 = 0 := by
  simp [timeIntegral]

theorem hasDerivAt_timeIntegral {lambda : ℝ} (hlambda : lambda ≠ 0) (t : ℝ) :
    HasDerivAt (timeIntegral lambda) (Real.exp (2 * lambda * t)) t := by
  have h : HasDerivAt (fun s => 2 * lambda * s) (2 * lambda) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * lambda)
  have hden : 2 * lambda ≠ 0 := mul_ne_zero (by norm_num) hlambda
  exact ((h.exp.sub_const 1).div_const (2 * lambda)).congr_deriv (mul_div_cancel_right₀ _ hden)

theorem integral_exp_weight {lambda : ℝ} (hlambda : lambda ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (2 * lambda * s)) = timeIntegral lambda t := by
  have hc : Continuous (fun s => Real.exp (2 * lambda * s)) := by fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_timeIntegral hlambda s) (hc.intervalIntegrable 0 t)

theorem integral_return_weight {lambda : ℝ} (hlambda : lambda ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (2 * lambda * s) * timeIntegral lambda s) =
      timeIntegral lambda t ^ 2 / 2 := by
  have hc : Continuous (fun s => Real.exp (2 * lambda * s) * timeIntegral lambda s) := by
    unfold timeIntegral
    fun_prop
  have hd (s : ℝ) : HasDerivAt (fun x => timeIntegral lambda x ^ 2 / 2)
      (Real.exp (2 * lambda * s) * timeIntegral lambda s) s := by
    refine (((hasDerivAt_timeIntegral hlambda s).fun_pow 2).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)

theorem timeIntegral_nonneg {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 ≤ t) :
    0 ≤ timeIntegral lambda t := by
  unfold timeIntegral
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) (by positivity)

theorem oddError_nonneg {nu S D lambda a t : ℝ} (hnu : 0 < nu)
    (hlambda : 0 < lambda) (ht : 0 ≤ t) : 0 ≤ oddError nu S D lambda a t := by
  have := timeIntegral_nonneg hlambda ht
  unfold oddError
  positivity

theorem oddError_le_of_abs_le {nu S D lambda a b t : ℝ} (hnu : 0 < nu)
    (hlambda : 0 < lambda) (ht : 0 ≤ t) (hab : |a| ≤ |b|) :
    oddError nu S D lambda a t ≤ oddError nu S D lambda b t := by
  have hab' : a ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) (abs_nonneg b)).2 hab
  unfold oddError
  gcongr
  exact timeIntegral_nonneg hlambda ht

private theorem exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem exp_sq (b t : ℝ) : Real.exp (b * t) ^ 2 = Real.exp (2 * b * t) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Integrating-factor comparison for an absolutely continuous scalar energy. -/
theorem energy_le_of_deriv_le {K T t : ℝ} {E F : ℝ → ℝ}
    (hE : AbsolutelyContinuousOnInterval E 0 T) (hF : Continuous F)
    (rate : ∀ᵐ s, s ∈ Icc 0 T → deriv E s ≤ K * E s + F s)
    (ht : t ∈ Icc 0 T) :
    E t ≤ Real.exp (K * t) * (E 0 + ∫ s in (0 : ℝ)..t, Real.exp (-K * s) * F s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let w (s : ℝ) := Real.exp (-K * s)
  have smooth : ContDiff ℝ 1 w := by
    dsimp [w]
    fun_prop
  have diff (s : ℝ) : HasDerivAt w (w s * -K) s := by
    simpa only [w, mul_one] using ((hasDerivAt_id' s).const_mul (-K)).exp
  have ac : AbsolutelyContinuousOnInterval (fun s => w s * E s) 0 t :=
    smooth.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (hE.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl ht.2))
  have bound : ∀ᵐ s, s ∈ Icc 0 t →
      deriv (fun x => w x * E x) s ≤ w s * F s := by
    filter_upwards [hE.ae_differentiableAt, rate] with s hderiv hrate hs
    have hmem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hde := hderiv (by rwa [uIcc_of_le hT])
    rw [((diff s).fun_mul hde.hasDerivAt).deriv]
    have hb := mul_le_mul_of_nonneg_left (hrate hmem) (Real.exp_pos (-K * s)).le
    change w s * deriv E s ≤ w s * (K * E s + F s) at hb
    nlinarith only [hb]
  have cmp := intervalIntegral.integral_mono_ae_restrict ht.1 ac.intervalIntegrable_deriv
    ((smooth.continuous.mul hF).intervalIntegrable 0 t)
    ((ae_restrict_iff' measurableSet_Icc).2 bound)
  rw [ac.integral_deriv_eq_sub] at cmp
  change w t * E t - w 0 * E 0 ≤ (∫ s in (0 : ℝ)..t, w s * F s) at cmp
  have w0 : w 0 = 1 := by simp [w]
  have wt : Real.exp (K * t) * w t = 1 := by
    dsimp only [w]
    rw [neg_mul, mul_comm, exp_neg_mul_exp]
  calc
    E t = Real.exp (K * t) * (w t * E t) := by rw [← mul_assoc, wt, one_mul]
    _ ≤ Real.exp (K * t) * (E 0 + ∫ s in (0 : ℝ)..t, w s * F s) :=
      mul_le_mul_of_nonneg_left (by linarith [show w 0 * E 0 = E 0 by simp [w0]])
        (Real.exp_pos _).le

private theorem absorb_viscosity {nu g F : ℝ} (hnu : 0 < nu) :
    -nu * g ^ 2 + F * g ≤ F ^ 2 / (4 * nu) := by
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [sq_nonneg (2 * nu * g - F)]

private theorem deriv_le_of_dissipative {nu S E rate g F : ℝ} (hnu : 0 < nu)
    (h : rate / 2 ≤ S * E - nu * g ^ 2 + F * g) :
    rate ≤ 2 * S * E + F ^ 2 / (2 * nu) := by
  linarith only [h, absorb_viscosity (g := g) (F := F) hnu,
    show F ^ 2 / (2 * nu) = 2 * (F ^ 2 / (4 * nu)) by ring]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Energy inputs for real odd/even trajectories `p,q` and the linear trajectory `u`.
The norms are spatial RMS, with the same averaging measure in the two energy
inequalities. The scalar `oddSup` majorizes the spatial supremum norm of `p`.
The energy rates hold almost everywhere and the energies are absolutely
continuous on the closed time interval. -/
structure EnergyBounds (nu S D lambda T a : ℝ) (p q u : ℝ → H)
    (oddSup : ℝ → ℝ) : Prop where
  even_initial : q 0 = 0
  odd_initial : p 0 = a • u 0
  orthogonal : ∀ t ∈ Icc 0 T, ⟪p t, q t⟫_ℝ = 0
  even_ac : AbsolutelyContinuousOnInterval (fun t => ‖q t‖ ^ 2) 0 T
  return_ac : AbsolutelyContinuousOnInterval (fun t => ‖p t - a • u t‖ ^ 2) 0 T
  odd_rms : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ |a| * Real.exp (S * t)
  sup_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ oddSup t
  sup_growth : ∀ t ∈ Icc 0 T, oddSup t ≤ D * |a| * Real.exp (lambda * t)
  even_dissipative : ∀ᵐ t, t ∈ Icc 0 T → ∃ g : ℝ,
    deriv (fun s => ‖q s‖ ^ 2) t / 2 ≤
      S * ‖q t‖ ^ 2 - nu * g ^ 2 + (oddSup t * ‖p t‖ / Real.sqrt 3) * g
  return_dissipative : ∀ᵐ t, t ∈ Icc 0 T → ∃ g : ℝ,
    deriv (fun s => ‖p s - a • u s‖ ^ 2) t / 2 ≤
      S * ‖p t - a • u t‖ ^ 2 - nu * g ^ 2 + (2 * oddSup t * ‖q t‖ / Real.sqrt 3) * g

variable {nu S D lambda T a t : ℝ} {p q u : ℝ → H} {oddSup : ℝ → ℝ}

/-- The even component is generated at second order in the amplitude. -/
theorem EnergyBounds.evenSq_le (h : EnergyBounds nu S D lambda T a p q u oddSup)
    (hnu : 0 < nu) (hlambda : 0 < lambda) (ht : t ∈ Icc 0 T) :
    ‖q t‖ ^ 2 ≤ D ^ 2 * a ^ 4 / (6 * nu) * Real.exp (2 * S * t) * timeIntegral lambda t := by
  let c := D ^ 2 * a ^ 4 / (6 * nu)
  let F (s : ℝ) := c * Real.exp (2 * S * s) * Real.exp (2 * lambda * s)
  have continuousF : Continuous F := by
    dsimp [F]
    fun_prop
  have rate : ∀ᵐ s, s ∈ Icc 0 T →
      deriv (fun x => ‖q x‖ ^ 2) s ≤ 2 * S * ‖q s‖ ^ 2 + F s := by
    filter_upwards [h.even_dissipative] with s hds hs
    obtain ⟨g, hg⟩ := hds hs
    refine (deriv_le_of_dissipative hnu hg).trans (add_le_add le_rfl ?_)
    have hsup := pow_le_pow_left₀ (h.sup_nonneg s hs) (h.sup_growth s hs) 2
    have hp := pow_le_pow_left₀ (norm_nonneg _) (h.odd_rms s hs) 2
    calc
      (oddSup s * ‖p s‖ / Real.sqrt 3) ^ 2 / (2 * nu) =
          (oddSup s ^ 2 * ‖p s‖ ^ 2) / (6 * nu) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ ((D * |a| * Real.exp (lambda * s)) ^ 2 * (|a| * Real.exp (S * s)) ^ 2) /
          (6 * nu) :=
        div_le_div_of_nonneg_right (mul_le_mul hsup hp (by positivity) (by positivity))
          (by positivity)
      _ = F s := by
        dsimp only [F]
        simp only [mul_pow, sq_abs, exp_sq]
        dsimp [c]
        ring
  have bound := energy_le_of_deriv_le h.even_ac continuousF rate ht
  have integrand (s : ℝ) : Real.exp (-(2 * S) * s) * F s = c * Real.exp (2 * lambda * s) := by
    dsimp only [F]
    rw [neg_mul]
    calc
      _ = (Real.exp (-(2 * S * s)) * Real.exp (2 * S * s)) * (c * Real.exp (2 * lambda * s)) := by ring
      _ = _ := by rw [exp_neg_mul_exp, one_mul]
  simp only [integrand, h.even_initial, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, intervalIntegral.integral_const_mul, integral_exp_weight hlambda.ne'] at bound
  calc
    ‖q t‖ ^ 2 ≤ Real.exp (2 * S * t) * (c * timeIntegral lambda t) := bound
    _ = _ := by dsimp [c]; ring

/-- The even component returns to the odd component at third order. -/
theorem EnergyBounds.returnSq_le (h : EnergyBounds nu S D lambda T a p q u oddSup)
    (hnu : 0 < nu) (hlambda : 0 < lambda) (ht : t ∈ Icc 0 T) :
    ‖p t - a • u t‖ ^ 2 ≤
      D ^ 4 * a ^ 6 / (18 * nu ^ 2) * Real.exp (2 * S * t) * timeIntegral lambda t ^ 2 := by
  let c := D ^ 4 * a ^ 6 / (9 * nu ^ 2)
  let F (s : ℝ) := c * Real.exp (2 * S * s) * (Real.exp (2 * lambda * s) * timeIntegral lambda s)
  have continuousF : Continuous F := by
    dsimp [F, timeIntegral]
    fun_prop
  have rate : ∀ᵐ s, s ∈ Icc 0 T →
      deriv (fun x => ‖p x - a • u x‖ ^ 2) s ≤ 2 * S * ‖p s - a • u s‖ ^ 2 + F s := by
    filter_upwards [h.return_dissipative] with s hds hs
    obtain ⟨g, hg⟩ := hds hs
    refine (deriv_le_of_dissipative hnu hg).trans (add_le_add le_rfl ?_)
    have hsup := pow_le_pow_left₀ (h.sup_nonneg s hs) (h.sup_growth s hs) 2
    have hq := h.evenSq_le hnu hlambda hs
    calc
      (2 * oddSup s * ‖q s‖ / Real.sqrt 3) ^ 2 / (2 * nu) =
          2 * (oddSup s ^ 2 * ‖q s‖ ^ 2) / (3 * nu) := by
        simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ 2 * ((D * |a| * Real.exp (lambda * s)) ^ 2 *
          (D ^ 2 * a ^ 4 / (6 * nu) * Real.exp (2 * S * s) * timeIntegral lambda s)) /
          (3 * nu) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hsup hq (by positivity) (by positivity)) (by norm_num))
          (by positivity)
      _ = F s := by
        dsimp only [F]
        simp only [mul_pow, sq_abs, exp_sq]
        dsimp [c]
        ring
  have bound := energy_le_of_deriv_le h.return_ac continuousF rate ht
  have integrand (s : ℝ) : Real.exp (-(2 * S) * s) * F s =
      c * (Real.exp (2 * lambda * s) * timeIntegral lambda s) := by
    dsimp only [F]
    rw [neg_mul]
    calc
      _ = (Real.exp (-(2 * S * s)) * Real.exp (2 * S * s)) *
          (c * (Real.exp (2 * lambda * s) * timeIntegral lambda s)) := by ring
      _ = _ := by rw [exp_neg_mul_exp, one_mul]
  simp only [integrand, h.odd_initial, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, intervalIntegral.integral_const_mul, integral_return_weight hlambda.ne'] at bound
  calc
    ‖p t - a • u t‖ ^ 2 ≤ Real.exp (2 * S * t) * (c * (timeIntegral lambda t ^ 2 / 2)) := bound
    _ = _ := by dsimp [c]; ring

/-- The RMS error is quadratic after dividing by the signed nonzero amplitude. -/
theorem EnergyBounds.oddError_le (h : EnergyBounds nu S D lambda T a p q u oddSup)
    (hnu : 0 < nu) (hlambda : 0 < lambda) (ha : a ≠ 0) (ht : t ∈ Icc 0 T) :
    ‖a⁻¹ • p t - u t‖ ≤ oddError nu S D lambda a t := by
  have hen := oddError_nonneg (S := S) (D := D) (a := a) hnu hlambda ht.1
  have hsq : (|a| * oddError nu S D lambda a t) ^ 2 =
      D ^ 4 * a ^ 6 / (18 * nu ^ 2) * Real.exp (2 * S * t) * timeIntegral lambda t ^ 2 := by
    unfold oddError
    simp only [mul_pow, div_pow, sq_abs, exp_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnorm : ‖p t - a • u t‖ ≤ |a| * oddError nu S D lambda a t :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) hen)).1 (by
      rw [hsq]
      exact h.returnSq_le hnu hlambda ht)
  have herr : a⁻¹ • p t - u t = a⁻¹ • (p t - a • u t) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul]
  calc
    ‖a⁻¹ • p t - u t‖ = |a|⁻¹ * ‖p t - a • u t‖ := by
      rw [herr, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |a|⁻¹ * (|a| * oddError nu S D lambda a t) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]

/-- The physical energy gain for a unit-RMS direction perturbed by amplitude `a`. -/
def normalizedGain (a : ℝ) (w : H) : ℝ := ‖w‖ ^ 2 / a ^ 2

theorem normalizedGain_eq_norm (a : ℝ) (w : H) :
    normalizedGain a w = ‖a⁻¹ • w‖ ^ 2 := by
  rw [normalizedGain, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs,
    div_eq_mul_inv, mul_comm]

/-- A one-sided linear endpoint enclosure and a nonnegative RMS margin give a
physical gain lower bound. The even energy is retained in the total norm. -/
theorem EnergyBounds.gain_lower (h : EnergyBounds nu S D lambda T a p q u oddSup)
    (hnu : 0 < nu) (hlambda : 0 < lambda) (ha : a ≠ 0) (ht : t ∈ Icc 0 T)
    {L : ℝ} (hL : L ≤ ‖u t‖ ^ 2) (hmargin : 0 ≤ Real.sqrt L - oddError nu S D lambda a t) :
    (Real.sqrt L - oddError nu S D lambda a t) ^ 2 ≤ normalizedGain a (p t + q t) := by
  have hlin : Real.sqrt L ≤ ‖u t‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hL
  have hrev := norm_sub_norm_le (u t) (a⁻¹ • p t)
  rw [norm_sub_rev] at hrev
  have hlower : Real.sqrt L - oddError nu S D lambda a t ≤ ‖a⁻¹ • p t‖ := by
    linarith only [hlin, hrev, h.oddError_le hnu hlambda ha ht]
  calc
    _ ≤ ‖a⁻¹ • p t‖ ^ 2 := (sq_le_sq₀ hmargin (norm_nonneg _)).2 hlower
    _ = normalizedGain a (p t) := (normalizedGain_eq_norm _ _).symm
    _ ≤ normalizedGain a (p t + q t) := by
      unfold normalizedGain
      simp only [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real (h.orthogonal t ht)]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_self_nonneg _)) (mul_self_nonneg _)

/-- A scalar bound obtained independently at the observation time suffices to
prove a strict gain threshold from the trajectory hypotheses. -/
theorem gain_gt_of_error_cap (h : EnergyBounds nu S D lambda T a p q u oddSup)
    (hnu : 0 < nu) (hlambda : 0 < lambda) (ha : a ≠ 0) (ht : t ∈ Icc 0 T)
    {L ε threshold : ℝ} (hL : L ≤ ‖u t‖ ^ 2) (hε : oddError nu S D lambda a t ≤ ε)
    (hthreshold : 0 ≤ threshold) (hmargin : Real.sqrt threshold < Real.sqrt L - ε) :
    threshold < normalizedGain a (p t + q t) := by
  have hm : Real.sqrt threshold < Real.sqrt L - oddError nu S D lambda a t :=
    hmargin.trans_le (sub_le_sub_left hε _)
  have hs : 0 ≤ Real.sqrt L - oddError nu S D lambda a t := (Real.sqrt_nonneg _).trans hm.le
  have hh := h.gain_lower hnu hlambda ha ht hL hs
  rw [← Real.sq_sqrt hthreshold]
  exact (pow_lt_pow_left₀ hm (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).trans_le hh

end

end Navier.Stokes3Analytic.FiniteAmplitude
