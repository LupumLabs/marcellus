import Navier.Analysis.ShearRelative
import Navier.Analysis.ShearResidualTesting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Forced growth from the initial energy inequality

Compare the primitive of the signed energy rate with a squared scalar
barrier. At first contact the integrated rate cannot have spent the
initial slack. This uses no restarts and no derivative of the weak norm.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {κ T s a : ℝ} {r p y g : ℝ → ℝ}

private theorem first_contact (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hi : IntervalIntegrable r volume 0 T)
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ p t)
    (energy : ∀ᵐ t ∂volume.restrict (Icc 0 T), y t ^ 2 ≤ a^2 + ∫ u in (0 : ℝ)..t, r u)
    (rate : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t ≤ 2 * κ * y t ^ 2 + 2 * p t * y t)
    (ac : AbsolutelyContinuousOnInterval g 0 T)
    (dg : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt g (κ * g t + p t) t)
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ g t) (init : a < g 0) (hs : s ∈ Icc 0 T) :
    a^2 + (∫ u in (0 : ℝ)..s, r u) < g s * g s := by
  let F := fun t => a^2 + ∫ u in (0 : ℝ)..t, r u
  let G := fun t => g t * g t
  have hT := hs.1.trans hs.2
  have cf : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
  have cg : AbsolutelyContinuousOnInterval G 0 T := ac.fun_mul ac
  have closed := isClosed_Icc.isClosed_le (show ContinuousOn G (Icc 0 T) by
    rw [← uIcc_of_le hT]; exact cg.continuousOn) cf
  by_contra! hit
  obtain ⟨t, ⟨ht, ge⟩, first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ h => h.1)).exists_isLeast ⟨s, hs, hit⟩
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have le : (∫ u in (0 : ℝ)..t, r u) ≤ G t - G 0 := by
    rw [← (cg.mono sub).integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict ht.1 (hi.mono_set sub)
      (cg.mono sub).intervalIntegrable_deriv
    have mono : ae (volume.restrict (Icc 0 t)) ≤ ae (volume.restrict (Icc 0 T)) :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
    filter_upwards [mono energy, mono rate, mono hp, mono dg, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne t)] with u he hr hpu hd hu ne
    have huT := Icc_subset_Icc_right ht.2 hu
    have before : F u < G u := lt_of_not_ge fun h => ne (le_antisymm hu.2 (first ⟨huT, h⟩))
    have sqle : y u ^ 2 ≤ g u ^ 2 := (he.trans before.le).trans_eq (sq _).symm
    have bound := le_of_sq_le_sq sqle (pos u huT)
    change r u ≤ deriv (g * g) u
    rw [(hd.mul hd).deriv]
    linarith only [hr, mul_le_mul_of_nonneg_left sqle hk, mul_le_mul_of_nonneg_left bound hpu]
  have strict : a^2 < G 0 := by rw [sq]; exact mul_self_lt_mul_self ha init
  unfold F at ge
  linarith only [strict, le, ge]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ℝ → H}

/-- An integrable forcing profile suffices, even when the initial gap vanishes. -/
theorem weak_forced_convolution (hk : 0 ≤ κ)
    (weak : ∀ x : H, ContinuousOn (fun t => ⟪x, e t⟫_ℝ) (Icc 0 T))
    (hi : IntervalIntegrable r volume 0 T) (pi : IntervalIntegrable p volume 0 T)
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ p t)
    (energy : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖e t‖^2 ≤ ‖e 0‖^2 + ∫ u in (0 : ℝ)..t, r u)
    (rate : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t ≤ 2 * κ * ‖e t‖^2 + 2 * p t * ‖e t‖)
    (hs : s ∈ Icc 0 T) :
    ‖e s‖ ≤ exp (κ * s) * ‖e 0‖ + ∫ u in (0 : ℝ)..s, exp (κ * (s - u)) * p u := by
  rcases (hs.1.trans hs.2).eq_or_lt with hz | hT
  · simp [le_antisymm (hs.2.trans_eq hz.symm) hs.1]
  let q := fun u => exp (-(κ * u)) * p u
  let g := fun (b t : ℝ) => exp (κ * t) * (b + ∫ u in (0 : ℝ)..t, q u)
  have qi : IntervalIntegrable q volume 0 T := pi.continuousOn_mul (by fun_prop)
  have rewrite : exp (κ * s) * ‖e 0‖ + (∫ u in (0 : ℝ)..s, exp (κ * (s - u)) * p u) =
      g ‖e 0‖ s := by
    unfold g q
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    dsimp
    rw [mul_sub, sub_eq_add_neg, exp_add, mul_assoc]
  rw [rewrite]
  have cont : Continuous (fun b => g b s) := by unfold g; fun_prop
  apply ContinuousWithinAt.closure_le (s := Ioi ‖e 0‖) (by simp [closure_Ioi])
    continuousWithinAt_const cont.continuousWithinAt
  intro b hb
  have lt : ‖e 0‖ < b := hb
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ g b t := by
    apply mul_nonneg (exp_pos _).le
    apply add_nonneg ((norm_nonneg _).trans lt.le)
    apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) hp] with u hu
    exact mul_nonneg (exp_pos _).le hu
  have ac : AbsolutelyContinuousOnInterval (g b) 0 T := by
    have c : AbsolutelyContinuousOnInterval (fun _ => b) 0 T :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    exact (ContDiffOn.absolutelyContinuousOnInterval (f := fun u => exp (κ * u))
      (by fun_prop)).fun_mul (c.add (qi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc))
  have dg : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (g b) (κ * g b t + p t) t := by
    rw [← uIcc_of_le hT.le]
    filter_upwards [ae_restrict_of_ae qi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_uIcc] with t hd ht
    have d := ((hasDerivAt_id' t).const_mul κ).exp.mul ((hd ht 0 left_mem_uIcc).const_add b)
    apply d.congr_deriv
    have cancel : exp (κ * t) * exp (-(κ * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    dsimp only [g, q]
    linear_combination p t * cancel
  have cf := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hT.le] at cf
  have trace := weak_energy_le hT weak (continuousOn_const.add cf) energy hs
  have strict := first_contact (y := fun t => ‖e t‖) hk (norm_nonneg (e 0)) hi hp
    energy rate ac dg pos (by simpa [g] using lt) hs
  exact le_of_sq_le_sq (trace.trans (strict.le.trans_eq (sq _).symm)) (pos s hs)

variable {D : ℝ}

theorem constant_convolution (hk : 0 < κ) (D s : ℝ) :
    (∫ u in (0 : ℝ)..s, exp (κ * (s - u)) * D) = D * (exp (κ * s) - 1) / κ := by
  have d (u : ℝ) : HasDerivAt (fun t => -exp (κ * (s - t)) * D / κ)
      (exp (κ * (s - u)) * D) u := by
    apply (((((hasDerivAt_id' u).const_sub s).const_mul κ).exp.neg.mul_const D).div_const κ).congr_deriv
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
    (by apply Continuous.intervalIntegrable; fun_prop), sub_self, mul_zero, exp_zero, sub_zero]
  ring

theorem weak_forced_growth (hk : 0 < κ) (hD : 0 ≤ D)
    (weak : ∀ x : H, ContinuousOn (fun t => ⟪x, e t⟫_ℝ) (Icc 0 T))
    (hi : IntervalIntegrable r volume 0 T)
    (energy : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖e t‖^2 ≤ ‖e 0‖^2 + ∫ u in (0 : ℝ)..t, r u)
    (rate : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t ≤ 2 * κ * ‖e t‖^2 + 2 * D * ‖e t‖)
    (hs : s ∈ Icc 0 T) :
    ‖e s‖ ≤ exp (κ * s) * ‖e 0‖ + D * (exp (κ * s) - 1) / κ := by
  rw [← constant_convolution hk]
  exact weak_forced_convolution hk.le weak hi intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ => hD) energy rate hs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P : EnergyForms V H} {v W ψ A : ℝ → H} {u w : ℝ → V} {R : ℝ → V →ₗ[ℝ] ℝ}

/-- The competitor, reference and cross balances give a single signed rate. -/
theorem EnergyTests.convolution (tests : EnergyTests P v W u w R T) (hk : 0 ≤ κ)
    (pi : IntervalIntegrable p volume 0 T)
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ p t)
    (growth : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V,
      P.L x x + P.B x (w t) x ≤ κ * ‖P.lift x‖^2)
    (force : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V, |R t x| ≤ p t * ‖P.lift x‖)
    (hs : s ∈ Icc 0 T) :
    ‖v s - W s‖ ≤ exp (κ * s) * ‖v 0 - W 0‖ +
      ∫ t in (0 : ℝ)..s, exp (κ * (s - t)) * p t := by
  have hi := (tests.competitor.add tests.reference).sub tests.cross
  refine weak_forced_convolution (e := fun t => v t - W t) hk tests.weak hi pi hp ?_ ?_ hs
  · filter_upwards [tests.balances, ae_restrict_mem measurableSet_Icc] with t hb ht
    have sub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc_right ht.2
    have a := tests.competitor.mono_set sub
    have b := tests.reference.mono_set sub
    rw [norm_sub_sq_real, norm_sub_sq_real, intervalIntegral.integral_sub (a.add b)
      (tests.cross.mono_set sub), intervalIntegral.integral_add a b]
    linarith only [hb.1, hb.2.1, hb.2.2]
  · filter_upwards [tests.traces, growth, force] with t rep g f
    have quad := g (u t - w t)
    have err := (abs_le.mp (f (u t - w t))).1
    rw [map_sub P.lift, rep.1, rep.2] at quad err
    linarith only [quad, err, P.cancellation (u t) (w t) (R t)]

theorem EnergyTests.forced_growth (tests : EnergyTests P v W u w R T) (hk : 0 < κ) (hD : 0 ≤ D)
    (growth : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V,
      P.L x x + P.B x (w t) x ≤ κ * ‖P.lift x‖^2)
    (force : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V, |R t x| ≤ D * ‖P.lift x‖)
    (hs : s ∈ Icc 0 T) :
    ‖v s - W s‖ ≤ exp (κ * s) * ‖v 0 - W 0‖ + D * (exp (κ * s) - 1) / κ := by
  rw [← constant_convolution hk]
  exact tests.convolution hk.le intervalIntegrable_const (Filter.Eventually.of_forall fun _ => hD)
    growth force hs

/-- Supply the relative estimate for the signed residual endpoint test. -/
theorem EnergyTests.residual_compare {caps : ResidualCaps} {σ Z : ℝ → ℝ} {B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {ε μ F y : ℝ} {h k : H} (tests : EnergyTests P v W u w R T)
    (test : ResidualTesting v W ψ A B T σ Z)
    (hT : 0 ≤ T) (hk : 0 < κ) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (growth : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V,
      P.L x x + P.B x (w t) x ≤ κ * ‖P.lift x‖^2)
    (force : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V, |R t x| ≤ D * ‖P.lift x‖)
    (budget : ResidualBudget σ Z (fun t => exp (κ * t))
      (fun t => D * (exp (κ * t) - 1) / κ) T ε caps)
    (initial : v 0 = ε • k) (seed : W 0 = ε • h) (radial : ψ 0 = μ • h)
    (reading : ⟪ψ T, v T⟫_ℝ = y) (center : testedCenter W ψ A B T = F) :
    |y - F - ⟪μ • h, ε • k - ε • h⟫_ℝ| ≤
      caps.quadratic * ε^2 * ‖k - h‖^2 + caps.directional * ε^3 * ‖k - h‖ + caps.constant * ε^5 := by
  refine test.compare hT he budget ?_ initial seed radial reading center
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have bound := tests.forced_growth hk hD growth force ht
  rwa [initial, seed, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he, ← mul_assoc,
    mul_comm _ ε] at bound

/-- For negative growth an initial-time inequality alone cannot force
exponential decay. The affine trace crosses zero and then grows again. -/
theorem negative_growth_obstruction :
    ∃ e : ℝ → ℝ, Continuous e ∧ e 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖^2 ≤ ‖e 0‖^2 + ∫ u in (0 : ℝ)..t, -2 * ‖e u‖^2) ∧
      exp (-1) * ‖e 0‖ < ‖e 1‖ := by
  let e := fun t : ℝ => 1 - 3 / 2 * t
  have init : e 0 = 1 := by simp [e]
  refine ⟨e, by unfold e; fun_prop, init, ?_, ?_⟩
  · intro t ht
    have d (u : ℝ) : HasDerivAt (fun x => -2 * x + 3 * x^2 - 3 / 2 * x^3)
        (-2 * ‖e u‖^2) u := by
      have dx := hasDerivAt_id' u
      apply (((dx.const_mul (-2)).add ((dx.pow 2).const_mul 3)).sub
        ((dx.pow 3).const_mul (3 / 2))).congr_deriv
      rw [Real.norm_eq_abs, sq_abs]
      unfold e
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
      (by apply Continuous.intervalIntegrable; unfold e; fun_prop), init, norm_one,
      Real.norm_eq_abs, sq_abs]
    unfold e
    linarith only [ht.1, mul_le_mul_of_nonneg_left ht.2 ht.1,
      mul_le_mul_of_nonneg_left ht.2 (sq_nonneg t)]
  · rw [init, norm_one, mul_one, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num [e])]
    norm_num [e]
    linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.weak_forced_convolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.weak_forced_convolution

/-- info: 'Navier.Shear.Nonlinear.constant_convolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.constant_convolution

/-- info: 'Navier.Shear.Nonlinear.weak_forced_growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.weak_forced_growth

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.convolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.convolution

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.forced_growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.forced_growth

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.residual_compare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.residual_compare

/-- info: 'Navier.Shear.Nonlinear.negative_growth_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.negative_growth_obstruction
