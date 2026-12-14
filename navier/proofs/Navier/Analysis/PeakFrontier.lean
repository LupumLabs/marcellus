import Navier.Analysis.ReducedCurvature
import Navier.Analysis.TrialSeparation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Third variation from one reduced solve

Freeze the exact motion at the evaluation time as a trial at all nearby
times. Its residual vanishes at the base point, so the squared defect bound
has derivative zero there. This differentiates the optimum energy without
taking a second derivative of the eigenvector. A gap at just the base point
suffices.
-/

namespace Navier.Analysis.PeakFrontier

open Filter Topology ReducedCurvature
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t Δ : ℝ}

private theorem flat_defect {e b : ℝ → ℝ} (hb : HasDerivAt b 0 t) (zero : b t = 0)
    (sandwich : ∀ᶠ s in 𝓝 t, 0 ≤ e s ∧ e s ≤ b s) : HasDerivAt e 0 t := by
  have he : e t = 0 := le_antisymm (sandwich.self_of_nhds.2.trans_eq zero)
    sandwich.self_of_nhds.1
  apply HasDerivAt.of_isLittleO
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [sandwich, hb.isLittleO.bound hc] with s hs h
  simp only [zero, he, sub_zero, smul_zero, Real.norm_eq_abs] at h ⊢
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans ((le_abs_self _).trans h)

/-- Envelope derivative for a possibly singular symmetric solve. Only a
quadratic residual enclosure at the fixed base trial is needed. -/
theorem energy_derivative {q y : ℝ → E} {dq dy z : E} {opt : ℝ → ℝ}
    (rhs : HasDerivAt q dq t) (act : HasDerivAt y dy t) (exactAt : q t = y t)
    (enclose : ∀ᶠ s in 𝓝 t, trialEnergy (q s) z (y s) ≤ opt s ∧
      opt s ≤ trialEnergy (q s) z (y s) + ‖q s - y s‖ ^ 2 / Δ) :
    HasDerivAt opt (2 * ⟪dq, z⟫_ℝ - ⟪z, dy⟫_ℝ) t := by
  let trial (s : ℝ) := trialEnergy (q s) z (y s)
  have bound : HasDerivAt (fun s => ‖q s - y s‖ ^ 2 / Δ) 0 t :=
    ((rhs.sub act).norm_sq.div_const Δ).congr_deriv (by simp [exactAt])
  have flat : HasDerivAt (fun s => opt s - trial s) 0 t := by
    apply flat_defect bound (by simp [exactAt])
    filter_upwards [enclose] with s hs
    exact ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩
  have dz := hasDerivAt_const (𝕜 := ℝ) t z
  have d : HasDerivAt trial (2 * ⟪dq, z⟫_ℝ - ⟪z, dy⟫_ℝ) t :=
    (((rhs.inner ℝ dz).const_mul 2).sub (dz.inner ℝ act)).congr_deriv (by simp)
  simpa only [Pi.add_def, sub_add_cancel, zero_add] using flat.add d

variable {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ : ℝ → ℝ}

/-- Transfer the base gap through a fixed hyperplane, with room for both
the operator and eigenvalue to move. -/
private theorem gap_near (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (pos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ x, ⟪v s, x⟫_ℝ = 0 →
      (Δ / 2) * ‖x‖ ^ 2 ≤ ⟪x, shift (μ s) (M s) x⟫_ℝ := by
  have near : ∀ᶠ s in 𝓝 t, ‖M s - M t‖ < Δ / 4 :=
    (h.self_of_nhds.op.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [pos]))
  have high : ∀ᶠ s in 𝓝 t, μ t - Δ / 4 < μ s :=
    (eigenvalue_deriv h).continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h, near, high] with s hs hn hh
  have cap (x : E) (hx : ⟪v t, x⟫_ℝ = 0) :
      ⟪x, M s x⟫_ℝ ≤ (μ t - 3 * Δ / 4) * ‖x‖ ^ 2 := by
    have b := (real_inner_le_norm x ((M s - M t) x)).trans (mul_le_mul_of_nonneg_left
      ((M s - M t).le_of_opNorm_le hn.le x) (norm_nonneg _))
    rw [sub_apply, inner_sub_right] at b
    have g := gap x hx
    rw [shift_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at g
    linarith only [g, b]
  rw [show Δ / 2 = (μ t - Δ / 4) - (μ t - 3 * Δ / 4) by ring]
  exact trial_coercive hs.sym cap hs.unit hs.eigen (by linarith) hh.le

private theorem motion_derivative (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (pos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ) :
    HasDerivAt (fun s => ⟪forcing (deriv M s) (v s), deriv v s⟫_ℝ)
      (2 * ⟪deriv v t, deriv (deriv M) t (v t)⟫_ℝ +
       3 * (⟪deriv v t, deriv M t (deriv v t)⟫_ℝ - deriv μ t * ‖deriv v t‖ ^ 2)) t := by
  have dv := h.self_of_nhds.vec.hasDerivAt
  have dμ := (eigenvalue_deriv h).differentiableAt.hasDerivAt
  have dD := dd.hasDerivAt.clm_apply dv
  have dq := dD.sub ((dv.inner ℝ dD).smul dv)
  have dz := hasDerivAt_const (𝕜 := ℝ) t (deriv v t)
  have dy := (dμ.smul dz).sub (h.self_of_nhds.op.hasDerivAt.clm_apply dz)
  refine (energy_derivative (Δ := Δ / 2) (z := deriv v t) dq dy (motion_solve h).symm
    ?_).congr_deriv ?_
  · filter_upwards [h.eventually_nhds, gap_near h pos gap] with s hs gs
    exact motion_bounds hs (by positivity) gs (deriv v t)
  · simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, map_zero, smul_zero, inner_zero_right,
      tangent h, real_inner_self_eq_norm_sq, (eigenvalue_deriv h).deriv,
      real_inner_comm (deriv v t) (deriv M t (deriv v t)),
      real_inner_comm (deriv v t) (deriv (deriv M) t (v t))]
    ring

/-- Third variation of a separated eigenvalue. There is no second solve
or assumption on the derivative of the eigenvector velocity. -/
theorem eigenvalue_third (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv M) s)
    (ddd : DifferentiableAt ℝ (deriv (deriv M)) t) (pos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ) :
    HasDerivAt (deriv (deriv μ))
      (⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ +
       6 * (⟪deriv v t, deriv (deriv M) t (v t)⟫_ℝ +
         ⟪deriv v t, deriv M t (deriv v t)⟫_ℝ - deriv μ t * ‖deriv v t‖ ^ 2)) t := by
  have dv := h.self_of_nhds.vec.hasDerivAt
  have fixed := dv.inner ℝ (ddd.hasDerivAt.clm_apply dv)
  have move := motion_derivative h dd.self_of_nhds pos gap
  refine ((fixed.add (move.const_mul 2)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.eventually_nhds, dd] with s hs hds using (eigenvalue_second hs hds).deriv
  · rw [inner_add_right, ← second_sym h dd.self_of_nhds (v t),
      real_inner_comm (deriv v t) (deriv (deriv M) t (v t))]
    ring

/-- The third derivative of log gain, in terms of scalar eigenvalue data. -/
theorem log_third {j : ℝ} (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv M) s)
    (d₃ : HasDerivAt (deriv (deriv μ)) j t) (pos : 0 < μ t) :
    HasDerivAt (deriv (deriv (fun s => Real.log (μ s) / 2)))
      ((j / μ t - 3 * (deriv (deriv μ) t / μ t) * (deriv μ t / μ t) +
        2 * (deriv μ t / μ t) ^ 3) / 2) t := by
  have d := (eigenvalue_deriv h).differentiableAt.hasDerivAt
  have d₂ := (eigenvalue_second h dd.self_of_nhds).differentiableAt.hasDerivAt
  have dlog := ((d₃.fun_div d pos.ne').sub ((d₂.fun_div d pos.ne').pow 2)).div_const 2
  refine (dlog.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.eventually_nhds, dd, d.continuousAt.eventually (lt_mem_nhds pos)]
      with s hs hds hp using (log_second hs hds hp).deriv
  · norm_num
    field_simp
    ring


/-- The velocity of a normalized eigenvector lies within residual over gap
of the tangential component of any trial. This yields a norm estimate even
when a large null component is present in the trial. -/
theorem motion_speed (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (pos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ)
    (z : E) :
    ‖deriv v t‖ ≤ ‖z‖ + ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ / Δ := by
  let y := z - ⟪v t, z⟫_ℝ • v t
  have unit := h.self_of_nhds.unit
  have hy : ⟪v t, y⟫_ℝ = 0 := by simp [y, inner_sub_right, real_inner_smul_right, unit]
  have small : ‖y‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    unfold y
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, unit,
      mul_one, sq_abs, real_inner_smul_right, real_inner_comm (v t) z]
    linarith only [sq_nonneg ⟪v t, z⟫_ℝ]
  have null : shift (μ t) (M t) (v t) = 0 := by
    rw [shift_apply, h.self_of_nhds.eigen, sub_self]
  have lower := gap (deriv v t - y) (by rw [inner_sub_right, tangent h, hy, sub_zero])
  have le := lower.trans (real_inner_le_norm _ _)
  have act : shift (μ t) (M t) y = shift (μ t) (M t) z := by simp [y, null]
  rw [map_sub, act, motion_solve h] at le
  refine (norm_le_norm_sub_add _ y).trans ((add_le_add ?_ small).trans_eq (add_comm ..))
  rw [le_div_iff₀ pos]
  rcases (norm_nonneg (deriv v t - y)).eq_or_lt with zero | positive
  · rw [← zero, zero_mul]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ positive
  linarith only [le]

/-- Differentiate the inverse slope law for a moving peak. No continuity
of the third derivative is required. -/
theorem peak_acceleration {T f : ℝ → ℝ} {δ j : ℝ}
    (curve : deriv (deriv f) (T δ) ≠ 0)
    (third : HasDerivAt (deriv (deriv f)) j (T δ))
    (speed : ∀ᶠ r in 𝓝 δ, HasDerivAt T (-deriv (deriv f) (T r))⁻¹ r) :
    HasDerivAt (deriv T) (j * (deriv T δ) ^ 3) δ := by
  have d := speed.self_of_nhds
  have acc := ((third.comp δ d).neg).inv (neg_ne_zero.mpr curve)
  refine (acc.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [speed] with r hr using hr.deriv
  · rw [d.deriv]
    change - -(j * (-deriv (deriv f) (T δ))⁻¹) / (-deriv (deriv f) (T δ)) ^ 2 = _
    ring

end
end Navier.Analysis.PeakFrontier

/-- info: 'Navier.Analysis.PeakFrontier.energy_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.energy_derivative

/-- info: 'Navier.Analysis.PeakFrontier.eigenvalue_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.eigenvalue_third

/-- info: 'Navier.Analysis.PeakFrontier.log_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.log_third

/-- info: 'Navier.Analysis.PeakFrontier.motion_speed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.motion_speed

/-- info: 'Navier.Analysis.PeakFrontier.peak_acceleration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.peak_acceleration
