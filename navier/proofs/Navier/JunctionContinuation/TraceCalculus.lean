import Navier.JunctionContinuation.Square
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Scalar tools for absolutely continuous, switched traces. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.JunctionContinuation

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

theorem ae_on_subinterval {a b T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) (ha : 0 ≤ a) (hb : b ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), P t :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) h

theorem ac_on_subinterval {f : ℝ → ℝ} {a b T : ℝ}
    (h : AbsolutelyContinuousOnInterval f 0 T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    AbsolutelyContinuousOnInterval f a b := by
  apply h.mono
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

theorem exists_of_ae_on_interval {a b : ℝ} {P : ℝ → Prop}
    (hab : a < b) (h : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ t ∈ Ioo a b, P t := by
  haveI : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact ((Measure.measure_Ioo_pos volume).2 hab).ne'
  exact (h.and (ae_restrict_mem measurableSet_Ioo)).exists.imp fun _ ht => ⟨ht.2, ht.1⟩

/-- On a level set, the exceptional points with a nonzero derivative are
isolated on the right, hence countable. -/
theorem level_deriv_zero_ae (f : ℝ → ℝ) (x : ℝ) :
    ∀ᵐ t ∂volume, f t = x → deriv f t = 0 := by
  let level : Set ℝ := {t | f t = x}
  let isolated : Set ℝ := {t ∈ level | 𝓝[level ∩ Ioi t] t = ⊥}
  have outside : ∀ᵐ t ∂volume, t ∉ isolated :=
    (countable_setOf_isolated_right_within (s := level)).ae_notMem _
  filter_upwards [outside] with t hnot ht
  by_contra hd
  have hdiff : DifferentiableAt ℝ f t := differentiableAt_of_deriv_ne_zero hd
  have hne : ∀ᶠ u in 𝓝[level ∩ Ioi t] t, f u ≠ x :=
    (hdiff.hasDerivAt.eventually_ne hd).filter_mono
      (nhdsWithin_mono _ fun _ hu => ne_of_gt hu.2)
  have belongs : ∀ᶠ u in 𝓝[level ∩ Ioi t] t, u ∈ level ∩ Ioi t := self_mem_nhdsWithin
  have heq : ∀ᶠ u in 𝓝[level ∩ Ioi t] t, f u = x :=
    belongs.mono fun _ hu => hu.1
  have hbot : 𝓝[level ∩ Ioi t] t = ⊥ := by
    have hfalse : ∀ᶠ _ in 𝓝[level ∩ Ioi t] t, False :=
      (hne.and heq).mono fun _ hu => hu.1 hu.2
    exact Filter.eventually_false_iff_eq_bot.mp hfalse
  exact hnot ⟨ht, hbot⟩

theorem ac_strict_add {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (positive : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < deriv f t) :
    f a < f b := by
  have nonneg : 0 ≤ ∫ t in a..b, deriv f t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab.le
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact positive.mono fun _ ht => ht.le
  have hnz : (∫ t in a..b, deriv f t) ≠ 0 := by
    intro eq
    rw [restrict_Ioo_eq_restrict_Ioc] at positive
    have eqAE := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (positive.mono fun _ ht => ht.le) hf.intervalIntegrable_deriv).1 eq
    have impossible : ∀ᵐ t ∂volume.restrict (Ioc a b), False := by
      filter_upwards [positive, eqAE] with t hp he
      exact hp.ne' he
    rw [← restrict_Ioo_eq_restrict_Ioc] at impossible
    obtain ⟨_, _, h⟩ := exists_of_ae_on_interval hab impossible
    exact h
  have hpos := lt_of_le_of_ne nonneg (Ne.symm hnz)
  rwa [hf.integral_deriv_eq_sub, sub_pos] at hpos

theorem ac_directed {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (side : Bool) :
    AbsolutelyContinuousOnInterval (fun t => directed side (f t)) a b := by
  cases side
  · change AbsolutelyContinuousOnInterval (-f) a b
    exact hf.neg
  · simpa [directed] using hf

theorem hasDerivAt_directed {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (side : Bool) :
    HasDerivAt (fun u => directed side (f u)) (directed side d) t := by
  cases side
  · change HasDerivAt (-f) (-d) t
    exact h.neg
  · simpa [directed] using h

theorem continuousOn_directed {f : ℝ → ℝ} {D : Set ℝ}
    (hf : ContinuousOn f D) (side : Bool) : ContinuousOn (fun t => directed side (f t)) D := by
  cases side
  · simpa [directed] using hf.neg
  · simpa [directed] using hf

theorem directed_evolve_pos {flow : AffineFlow} {side : Bool} {t : ℝ}
    (rate : 0 < directed side (flow.rate 0)) (ht : 0 < t) :
    0 < directed side (flow.evolve 0 t) := by
  have monotone := AffineFlow.strictMono_error_of_rate_pos
    (start := 0) (target := 0) rate
  simpa [AffineFlow.error, directed] using monotone ht

theorem affine_evolve_of_ae {f : ℝ → ℝ} {T : ℝ} {flow : AffineFlow} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (ode : ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt f (flow.rate (f t)) t) :
    ∀ t ∈ Icc 0 T, f t = flow.evolve (f 0) t := by
  have continuous : ContinuousOn f (Icc 0 T) := by
    simpa [uIcc_of_le hT] using hf.continuousOn
  let velocity := fun r => flow.rate (f r)
  have velocityContinuous : ContinuousOn velocity (Icc 0 T) := by
    unfold velocity AffineFlow.rate
    exact continuousOn_const.add (continuousOn_const.mul continuous)
  have equal : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ r in 0..t, velocity r := by
    intro t ht
    have derivative := (ac_on_subinterval hf le_rfl ht.1 ht.2).integral_deriv_eq_sub
    have integralEq : (∫ r in 0..t, deriv f r) = ∫ r in 0..t, velocity r := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_on_subinterval ode le_rfl ht.2).mono fun _ hr => hr.deriv
    rw [← integralEq, derivative]
    ring
  apply flow.eq_evolve_of_derivative_on hT continuous
  intro t ht
  have neighborhood : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have continuousAt := velocityContinuous.continuousAt neighborhood
  have derivative :=
    (intervalIntegral.integral_hasDerivAt_right
      ((velocityContinuous.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (velocityContinuous.mono Ioo_subset_Icc_self) t ht)
      continuousAt).const_add (f 0)
  apply derivative.congr_of_eventuallyEq
  exact mem_of_superset neighborhood equal

theorem ac_evolve (flow : AffineFlow) (start a b : ℝ) :
    AbsolutelyContinuousOnInterval (flow.evolve start) a b := by
  have smooth : ContDiff ℝ 1 (flow.evolve start) := by
    by_cases constant : flow.slope = 0
    · rw [show flow.evolve start = (fun t => start + flow.rate start * t) from
        funext (flow.evolve_of_zero_slope constant start)]
      fun_prop
    · rw [show flow.evolve start = (fun t =>
          start + flow.rate start * ((Real.exp (flow.slope * t) - 1) / flow.slope)) from
        funext fun t => by simp [AffineFlow.evolve, constant]]
      fun_prop
  exact smooth.contDiffOn.absolutelyContinuousOnInterval

end Navier.JunctionContinuation
