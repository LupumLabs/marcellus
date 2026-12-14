import Navier.Analysis.ShearWeakTest
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional regular tests

In the finite energy space the time primitives of the orthonormal
coordinates give a single elementary test with the prescribed derivative
almost everywhere. Joint continuity gives domination on every energy ball.
-/

namespace Navier.Shear.Nonlinear.MovingTest

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {P : EnergyForms H H} {T : ℝ} {a : MovingTest H H}

private theorem eval_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    (F : X → H →ₗ[ℝ] ℝ) {v : X → H} (hv : ContinuousOn v S)
    (hF : ∀ x, ContinuousOn (fun z => F z x) S) :
    ContinuousOn (fun z => F z (v z)) S := by
  let e := stdOrthonormalBasis ℝ H
  have eq (z : X) : F z (v z) = ∑ i, ⟪e i, v z⟫_ℝ * F z (e i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      (congrArg (F z) (e.sum_repr' (v z))).symm
  simp_rw [eq]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_const.inner hv).mul (hF (e i))

private theorem uniform_bound (P : EnergyForms H H)
    (hc : ContinuousOn a.trace (Icc 0 T))
    (hd : ∀ x, ContinuousOn (fun s => a.dt s x) (Icc 0 T)) (M : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : H, ‖x‖ ≤ M →
      |a.dt t x| + |P.drift x (a.trace t)| ≤ C := by
  letI := FiniteDimensional.proper_real H
  let S := Icc 0 T ×ˢ Metric.closedBall (0 : H) M
  have ht : MapsTo Prod.fst S (Icc 0 T) := fun _ hz => hz.1
  have hx : ContinuousOn (fun z : ℝ × H => z.2) S := continuous_snd.continuousOn
  have deriv : ContinuousOn (fun z : ℝ × H => a.dt z.1 z.2) S :=
    eval_continuousOn (fun z : ℝ × H => a.dt z.1) hx fun x =>
      (hd x).comp (f := Prod.fst) continuous_fst.continuousOn ht
  have drift : ContinuousOn (fun z : ℝ × H => P.drift z.2 (a.trace z.1)) S := by
    refine eval_continuousOn (fun z : ℝ × H => P.drift z.2)
      (hc.comp (f := Prod.fst) continuous_fst.continuousOn ht) ?_
    intro x
    simp only [EnergyForms.drift, LinearMap.add_apply]
    apply ContinuousOn.add
    · exact (P.L.flip x).continuous_of_finiteDimensional.comp_continuousOn hx
    · refine eval_continuousOn (fun z : ℝ × H => (P.B z.2).flip x) hx ?_
      intro y
      exact ((P.B.flip y).flip x).continuous_of_finiteDimensional.comp_continuousOn hx
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall (0 : H) M)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (deriv.abs.add drift.abs)
  refine ⟨C, fun t ht x hM => ?_⟩
  exact (le_abs_self _).trans (hC (t, x) ⟨ht, by simpa [Metric.mem_closedBall] using hM⟩)

omit [FiniteDimensional ℝ H] in
private theorem partial_test (hi : P.lift = LinearMap.id) (hT : 0 ≤ T)
    (hd : ∀ x, ContinuousOn (fun s => a.dt s x) (Icc 0 T))
    (he : ∀ x t, t ∈ Icc 0 T → ⟪x, a.trace t⟫_ℝ =
      ⟪x, a.trace 0⟫_ℝ + ∫ s in (0 : ℝ)..t, a.dt s x)
    {ι : Type*} (e : ι → H) (J : Finset ι) :
    ∃ b : MovingTest H H, Elementary P T b ∧
      (∀ t ∈ Icc 0 T, b.trace t = ∑ i ∈ J, ⟪e i, a.trace t⟫_ℝ • e i) ∧
      (∀ t ∈ Icc 0 T, b.form t = b.trace t) ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x : H, b.dt s x =
        ∑ i ∈ J, ⟪e i, x⟫_ℝ * a.dt s (e i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨mode P (fun _ => 0) 0, .mode _ _ (by simp [AbsolutelyContinuousOnInterval,
      tendsto_const_nhds]), ?_, ?_, ?_⟩
    · simp [mode]
    · simp [mode]
    · simp [mode]
  | @insert i J hn ih =>
    obtain ⟨b, hb, hbt, hbf, hbd⟩ := ih
    let f := fun t => ⟪e i, a.trace 0⟫_ℝ + ∫ s in (0 : ℝ)..t, a.dt s (e i)
    have hif := (hd (e i)).intervalIntegrable_of_Icc (μ := volume) hT
    have haf : AbsolutelyContinuousOnInterval f 0 T := by
      have hconst : AbsolutelyContinuousOnInterval (fun _ => ⟪e i, a.trace 0⟫_ℝ) 0 T := by
        simp [AbsolutelyContinuousOnInterval, tendsto_const_nhds]
      exact hconst.fun_add (hif.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine ⟨plus (mode P f (e i)) b, .plus (.mode _ _ haf) hb, ?_, ?_, ?_⟩
    · intro t ht
      simp [plus, mode, hi, hn, hbt t ht, f, he (e i) t ht]
    · intro t ht
      simp [plus, mode, hi, hbf t ht]
    · filter_upwards [hbd, ae_restrict_of_ae hif.ae_hasDerivAt_integral,
        ae_restrict_mem measurableSet_Icc] with s hs hder ht
      have hmem : s ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
      have ds : deriv f s = a.dt s (e i) := ((hder hmem 0 left_mem_uIcc).const_add _).deriv
      intro x
      simp [plus, mode, hi, hs x, hn, ds, mul_comm]

/-- In finite dimension, scalar integrated equations with continuous
rates supply the regularity and density hypotheses of weak testing. -/
theorem Regular.of_finite (hi : P.lift = LinearMap.id) (hT : 0 ≤ T)
    (hf : a.form = a.trace) (hc : ContinuousOn a.trace (Icc 0 T))
    (hd : ∀ x, ContinuousOn (fun s => a.dt s x) (Icc 0 T))
    (he : ∀ x t, t ∈ Icc 0 T → ⟪x, a.trace t⟫_ℝ =
      ⟪x, a.trace 0⟫_ℝ + ∫ s in (0 : ℝ)..t, a.dt s x) : Regular P a T := by
  refine ⟨hc, by simp [hi, hf], ?_, ?_, ?_⟩
  · rw [hf]
    have hL := eval_continuousOn (fun s => P.L (a.trace s)) hc
      (fun x => (P.L.flip x).continuous_of_finiteDimensional.comp_continuousOn hc)
    exact hL.intervalIntegrable_of_Icc hT
  · intro x
    refine ⟨(hd x).intervalIntegrable_of_Icc hT, ?_⟩
    rw [hi]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using he x t ht
  let e := stdOrthonormalBasis ℝ H
  obtain ⟨b, hb, hbt, hbf, hbd⟩ := partial_test hi hT hd he e Finset.univ
  have traceEq (t : ℝ) (ht : t ∈ Icc 0 T) : b.trace t = a.trace t :=
    (hbt t ht).trans (e.sum_repr' _)
  have derivEq : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, b.dt s x = a.dt s x := by
    filter_upwards [hbd] with s hs
    intro x
    rw [hs x]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (a.dt s) (e.sum_repr' x)
  refine ⟨fun _ => b, fun _ => hb, ?_, ?_, ?_⟩
  · intro t ht
    rw [← traceEq t ht]
    exact tendsto_const_nhds
  · filter_upwards [derivEq, ae_restrict_mem measurableSet_Icc] with s hs ht
    intro x
    rw [hs x, hbf s ht, traceEq s ht, hf]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · intro M
    obtain ⟨C, bound⟩ := uniform_bound P hc hd M
    refine ⟨fun _ => C, intervalIntegrable_const, ?_⟩
    filter_upwards [derivEq, ae_restrict_mem measurableSet_Icc] with s hs ht
    intro _ x hx
    rw [hi] at hx
    rw [hs x, hbf s ht, traceEq s ht]
    exact (bound s ht x hx).trans (le_add_of_nonneg_right (abs_nonneg _))

end
end Navier.Shear.Nonlinear.MovingTest

/-- info: 'Navier.Shear.Nonlinear.MovingTest.Regular.of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MovingTest.Regular.of_finite
