import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Energy comparison at weakly continuous traces

The net production rate can have either sign and need only be integrable.
Its primitive bounds the energy. Integrating a continuous majorant of the
rate once more allows classical differentiation without differentiating
the energy or imposing any continuity on the dissipation.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {T s K A : ℝ} {r : ℝ → ℝ}

private theorem primitive_le (hK : 0 ≤ K) (hT : 0 ≤ T) (hi : IntervalIntegrable r volume 0 T)
    (rate : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t ≤ K * (A + ∫ u in (0 : ℝ)..t, r u))
    (hs : s ∈ Icc 0 T) : A + (∫ u in (0 : ℝ)..s, r u) ≤ exp (K * s) * A := by
  let F := fun t => A + ∫ u in (0 : ℝ)..t, r u
  let g := fun t => K * F t
  let G := fun t => A + ∫ u in (0 : ℝ)..t, g u
  have cg : ContinuousOn g (Icc 0 T) := by
    have c := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at c
    exact continuousOn_const.mul (continuousOn_const.add c)
  have gi := cg.intervalIntegrable_of_Icc (μ := volume) hT
  have sub {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have cmp (t : ℝ) (ht : t ∈ Icc 0 T) : F t ≤ G t := by
    apply add_le_add_right
    exact intervalIntegral.integral_mono_ae_restrict ht.1 (hi.mono_set (sub ht))
      (gi.mono_set (sub ht))
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) rate)
  have cG : ContinuousOn G (Icc 0 T) := by
    have c := intervalIntegral.continuousOn_primitive_interval' gi left_mem_uIcc
    rw [uIcc_of_le hT] at c
    exact continuousOn_const.add c
  have d (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt (fun u => G u * exp (-(K * u)))
        ((g t - K * G t) * exp (-(K * t))) t := by
    have dg := intervalIntegral.integral_hasDerivAt_right (gi.mono_set (sub (interior_subset ht)))
      ((cg.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t ht)
      (cg.continuousAt (mem_interior_iff_mem_nhds.mp ht))
    have dw := ((hasDerivAt_id' t).const_mul K).neg.exp
    exact ((dg.const_add A).mul dw).congr_deriv (by dsimp [G]; ring)
  have anti : AntitoneOn (fun u => G u * exp (-(K * u))) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (cG.mul (by fun_prop))
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (fun u => G u * exp (-(K * u))) t ≤ 0
    rw [(d t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (cmp t (interior_subset ht)) hK)) (exp_pos _).le
  have h := anti (left_mem_Icc.mpr hT) hs hs.1
  dsimp only at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
  exact (cmp s hs).trans (by simpa [G, mul_comm] using h)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ℝ → H}

/-- Test with the fixed vector at the exceptional time. Its affine
support recovers the exact squared norm there. -/
theorem weak_energy_le {F : ℝ → ℝ} (hT : 0 < T)
    (weak : ∀ x : H, ContinuousOn (fun t => ⟪x, e t⟫_ℝ) (Icc 0 T))
    (cont : ContinuousOn F (Icc 0 T))
    (ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖e t‖ ^ 2 ≤ F t)
    (hs : s ∈ Icc 0 T) : ‖e s‖ ^ 2 ≤ F s := by
  let f := fun t => 2 * ⟪e s, e t⟫_ℝ - ‖e s‖ ^ 2
  have cf : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.mul (weak (e s))).sub continuousOn_const
  have agree : (fun t => min (f t) (F t)) =ᵐ[volume.restrict (Icc 0 T)] f := by
    filter_upwards [ae] with t ht
    apply min_eq_left
    have nonneg := sq_nonneg ‖e s - e t‖
    rw [norm_sub_sq_real] at nonneg
    unfold f
    linarith
  have le := min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume hT.ne agree (by fun_prop) cf hs)
  dsimp only [f] at le
  rw [real_inner_self_eq_norm_sq] at le
  linarith

theorem weak_gronwall (hK : 0 ≤ K) (init : ‖e 0‖ ^ 2 ≤ A)
    (weak : ∀ x : H, ContinuousOn (fun t => ⟪x, e t⟫_ℝ) (Icc 0 T))
    (hi : IntervalIntegrable r volume 0 T)
    (energy : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖e t‖ ^ 2 ≤ A + ∫ u in (0 : ℝ)..t, r u)
    (rate : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t ≤ K * ‖e t‖ ^ 2)
    (hs : s ∈ Icc 0 T) : ‖e s‖ ^ 2 ≤ exp (K * s) * A := by
  rcases (hs.1.trans hs.2).eq_or_lt with hz | hT
  · have : s = 0 := le_antisymm (hs.2.trans_eq hz.symm) hs.1
    simpa [this] using init
  refine weak_energy_le (F := fun t => exp (K * t) * A) hT weak (by fun_prop) ?_ hs
  have bound (u : ℝ) (hu : u ∈ Icc 0 T) := primitive_le (A := A) (s := u) hK hT.le hi (by
    filter_upwards [rate, energy] with t hr he
    exact hr.trans (mul_le_mul_of_nonneg_left he hK)) hu
  filter_upwards [energy, ae_restrict_mem measurableSet_Icc] with t he ht
  exact he.trans (bound t ht)

/-- Without the trace condition, zero initial energy and a vanishing
rate permit an arbitrary exceptional terminal value. -/
theorem exceptional_trace (y : ℝ) :
    ∃ e : ℝ → ℝ, e 0 = 0 ∧ e 1 = y ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ‖e t‖ ^ 2 ≤ 0 := by
  refine ⟨fun t => if t = 1 then y else 0, by simp, by simp, ?_⟩
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with t ht
  simp [ht]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.weak_gronwall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.weak_gronwall

/-- info: 'Navier.Shear.Nonlinear.exceptional_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.exceptional_trace
