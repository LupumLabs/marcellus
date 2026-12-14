import Navier.CyclicTail.RelaxationGramian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Signed exposure evolution

The generators share one drift. Ordered products depend only on elapsed time
and signed exposure, even when individual amplitudes leave the certified
interval. Applying the endpoint estimate after this compression pays the
condition factor only once.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open ContinuousLinearMap
open MeasureTheory Set

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- Evolution with elapsed time T and signed exposure A = ∫ a. -/
def exposureFlow (T A : ℝ) : Op :=
  Real.exp (-T) • NormedSpace.exp ((-A / 6) • drift)

theorem exposureFlow_zero (T : ℝ) : exposureFlow T 0 = Real.exp (-T) • (1 : Op) := by
  simp [exposureFlow]

private theorem exp_add_real {x y : Op} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])

theorem exposureFlow_add (T A S B : ℝ) :
    exposureFlow T A * exposureFlow S B = exposureFlow (T + S) (A + B) := by
  have comm := ((Commute.refl drift).smul_left (-A / 6)).smul_right (-B / 6)
  rw [exposureFlow, exposureFlow, exposureFlow, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Real.exp_add, ← exp_add_real comm, ← add_smul, neg_add, neg_add,
    add_div]

theorem exposureFlow_const (T a : ℝ) :
    NormedSpace.exp (T • (-atAmplitude a)) = exposureFlow T (T * a) := by
  have scalar : NormedSpace.exp ((-T) • (1 : Op)) = Real.exp (-T) • (1 : Op) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one, NormedSpace.algebraMap_exp_comm]
  have split : T • (-atAmplitude a) = (-T) • (1 : Op) + (-(T * a) / 6) • drift := by
    change T • (-((1 : Op) + (a / 6) • drift)) = _
    rw [smul_neg, ← neg_smul, smul_add, smul_smul, ← mul_div_assoc, neg_mul]
  rw [split, exp_add_real ((Commute.one_left _).smul_left (-T)), scalar,
    smul_mul_assoc, one_mul, exposureFlow]

/-- Stages are (duration, amplitude), listed from latest to earliest. No cap
on the amplitudes or even a sign restriction on individual durations is needed. -/
theorem switched_eq (stages : List (ℝ × ℝ)) :
    (stages.map fun s => NormedSpace.exp (s.1 • (-atAmplitude s.2))).prod =
      exposureFlow (stages.map Prod.fst).sum (stages.map fun s => s.1 * s.2).sum := by
  induction stages with
  | nil => simp [exposureFlow_zero]
  | cons s stages ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [ih, exposureFlow_const, exposureFlow_add]

/-- Equal positive and negative exposures cancel, without a Gram test. -/
theorem switched_balanced (stages : List (ℝ × ℝ))
    (h : (stages.map fun s => s.1 * s.2).sum = 0) :
    (stages.map fun s => NormedSpace.exp (s.1 • (-atAmplitude s.2))).prod =
      Real.exp (-(stages.map Prod.fst).sum) • (1 : Op) := by
  rw [switched_eq, h, exposureFlow_zero]

/-- Only the two endpoint bounds are used. The effective duration at a
certified endpoint is |A|/20. The scalar remainder can have either sign. -/
theorem exposureFlow_bound {C ρ : ℝ}
    (ends : ∀ t a : ℝ, 0 ≤ t → |a| = 20 →
      ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤ C * Real.exp (-(ρ * t)))
    (T A : ℝ) :
    ‖exposureFlow T A‖ ≤ C * Real.exp (-T + (1 - ρ) * |A| / 20) := by
  obtain ⟨a, ha, had⟩ : ∃ a : ℝ, |a| = 20 ∧ |A| / 20 * a = A := by
    rcases le_total 0 A with h | h
    · exact ⟨20, by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-20, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  have bound := ends (|A| / 20) a (by positivity) ha
  rw [exposureFlow_const, had] at bound
  have split : exposureFlow T A = Real.exp (-(T - |A| / 20)) • exposureFlow (|A| / 20) A := by
    rw [exposureFlow, exposureFlow, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [split, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem switched_bound {C ρ : ℝ}
    (ends : ∀ t a : ℝ, 0 ≤ t → |a| = 20 →
      ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤ C * Real.exp (-(ρ * t)))
    (stages : List (ℝ × ℝ)) :
    ‖(stages.map fun s => NormedSpace.exp (s.1 • (-atAmplitude s.2))).prod‖ ≤
      C * Real.exp (-(stages.map Prod.fst).sum +
        (1 - ρ) * |(stages.map fun s => s.1 * s.2).sum| / 20) := by
  rw [switched_eq]
  exact exposureFlow_bound ends _ _

section Paths

open Filter

private theorem ac_smooth {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : ℝ → E} {g : E → F} {T : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hg : ContDiff ℝ 1 g) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) 0 T := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hf.continuousOn)
    hg.locallyLipschitz.locallyLipschitzOn
  unfold AbsolutelyContinuousOnInterval at hf
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    (by simpa using hf.const_mul (K : ℝ))
  rw [eventually_inf_principal]
  filter_upwards with s hs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact hK.dist_le_mul _ (mem_image_of_mem _ (hs.1 i hi).1)
    _ (mem_image_of_mem _ (hs.1 i hi).2)

private theorem expSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
  contDiff_iff_contDiffAt.mpr fun y => (NormedSpace.exp_analytic (𝕂 := ℝ) y).contDiffAt

private theorem realSmooth : ContDiff ℝ 1 (fun p : ℝ => Real.exp (-p)) :=
  contDiff_id.neg.exp

private theorem scaledSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) : ContDiff ℝ 1 (fun p : ℝ => (-p / 6) • D) := by fun_prop

private theorem applySmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : E →L[ℝ] E) :
    ContDiff ℝ 1 (fun p : ℝ × E => NormedSpace.exp ((-p.1 / 6) • D) p.2) := by
  exact (expSmooth.comp ((scaledSmooth D).comp contDiff_fst)).clm_apply contDiff_snd

private theorem ac_smooth_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {s : ℝ → ℝ} {x : ℝ → E} (f : ℝ → E → E)
    (hs : AbsolutelyContinuousOnInterval s 0 T) (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hf : ContDiff ℝ 1 (fun p : ℝ × E => f p.1 p.2)) :
    AbsolutelyContinuousOnInterval (fun t => f (s t) (x t)) 0 T := by
  have cont : ContinuousOn (fun t => (s t, x t)) (uIcc 0 T) :=
    hs.continuousOn.prodMk hx.continuousOn
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn cont) hf.locallyLipschitz.locallyLipschitzOn
  unfold AbsolutelyContinuousOnInterval at hs hx
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    (by simpa using (hs.add hx).const_mul (K : ℝ))
  rw [eventually_inf_principal]
  filter_upwards with p hp
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (hK.dist_le_mul _ (mem_image_of_mem _ (hp.1 i hi).1)
    _ (mem_image_of_mem _ (hp.1 i hi).2)).trans ?_
  rw [Prod.dist_eq]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right dist_nonneg)
    (le_add_of_nonneg_left dist_nonneg)) K.coe_nonneg

private theorem ac_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) {T : ℝ} {s A : ℝ → ℝ} {x : ℝ → E}
    (hs : AbsolutelyContinuousOnInterval s 0 T)
    (hA : AbsolutelyContinuousOnInterval A 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval
      (fun t => Real.exp (-s t) • NormedSpace.exp ((-A t / 6) • D) (x t)) 0 T := by
  have hb := ac_smooth_pair (fun a y => NormedSpace.exp ((-a / 6) • D) y)
    hA hx (applySmooth D)
  exact (ac_smooth hs realSmooth).fun_smul hb

/-- The explicit solution for an arbitrary integrable open-loop input. -/
theorem integrable_solution {T : ℝ} {a : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 T)
    (y : Lattice) :
    let x (t : ℝ) := exposureFlow t (∫ s in (0 : ℝ)..t, a s) y
    x 0 = y ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt x (-atAmplitude (a t) (x t)) t := by
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, a s
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hs : AbsolutelyContinuousOnInterval (fun t => t) 0 T :=
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  have hy : AbsolutelyContinuousOnInterval (fun _ => y) 0 T :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨by simp [exposureFlow], ac_flow drift hs hA hy, ?_⟩
  filter_upwards [ha.ae_hasDerivAt_integral] with t ht hm
  have ds := (hasDerivAt_id' t).neg.exp
  have dA : HasDerivAt A (a t) t := ht hm 0 (by simp)
  have dg := ((hasDerivAt_exp_smul_const' drift _).scomp t
    (dA.neg.div_const 6)).clm_apply (hasDerivAt_const t y)
  refine (ds.smul dg).congr_deriv ?_
  simp only [A, Function.comp_apply, exposureFlow, atAmplitude, add_apply, id_apply,
    smul_apply, mul_apply_eq_comp, map_zero, map_smul, add_zero]
  module

private theorem transported_deriv {t T a : ℝ} {A : ℝ → ℝ} {x : ℝ → Lattice}
    {v : Lattice} (hA : HasDerivAt A a t) (hx : HasDerivAt x (-atAmplitude a (x t) + v) t) :
    HasDerivAt (fun s => exposureFlow (T - s) (A T - A s) (x s))
      (exposureFlow (T - t) (A T - A t) v) t := by
  have ds := ((hasDerivAt_id' t).const_sub T).neg.exp
  have dA := ((hA.const_sub (A T)).neg.div_const 6)
  have dg := ((hasDerivAt_exp_smul_const drift _).scomp t dA).clm_apply hx
  refine (ds.smul dg).congr_deriv ?_
  simp only [Function.comp_apply, exposureFlow, atAmplitude, add_apply, id_apply,
    smul_apply, mul_apply_eq_comp, map_add, map_neg, map_smul, neg_neg, mul_one]
  module

/-- A backward integrating factor makes the transported homogeneous state
constant. The realized amplitude can be measured along a feedback solution. -/
theorem integrable_eq {T : ℝ} {a : ℝ → ℝ} {x : ℝ → Lattice}
    (ha : IntervalIntegrable a volume 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (ode : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt x (-atAmplitude (a t) (x t)) t) :
    x T = exposureFlow T (∫ t in (0 : ℝ)..T, a t) (x 0) := by
  let A (s : ℝ) := ∫ t in (0 : ℝ)..s, a t
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ => A T) 0 T :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval (fun t => T - t) 0 T :=
    (contDiff_const.sub contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have ac := ac_flow drift hs (hc.fun_sub hA) hx
  have d : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt (fun s => exposureFlow (T - s) (A T - A s) (x s)) 0 t := by
    filter_upwards [ha.ae_hasDerivAt_integral, ode] with t ht hd hm
    have h := transported_deriv (A := A) (T := T) (v := 0) (ht hm 0 (by simp))
      (by simpa using hd hm : HasDerivAt x (-atAmplitude (a t) (x t) + 0) t)
    simpa only [map_zero] using h
  obtain ⟨_, h⟩ := ac.const_of_ae_hasDerivAt_zero d
  simpa [A, exposureFlow] using (h T (by simp)).trans (h 0 (by simp)).symm

theorem integrable_bound {C ρ T : ℝ} {a : ℝ → ℝ} {x : ℝ → Lattice}
    (ends : ∀ t a : ℝ, 0 ≤ t → |a| = 20 →
      ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤ C * Real.exp (-(ρ * t)))
    (ha : IntervalIntegrable a volume 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (ode : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt x (-atAmplitude (a t) (x t)) t) :
    ‖x T‖ ≤ C * Real.exp (-T + (1 - ρ) * |∫ t in (0 : ℝ)..T, a t| / 20) * ‖x 0‖ := by
  rw [integrable_eq ha hx ode]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (exposureFlow_bound ends _ _)
    (norm_nonneg _))

private theorem norm_change {T : ℝ} {y v : ℝ → Lattice} {d : ℝ → ℝ}
    (hT : 0 ≤ T) (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hd : IntervalIntegrable d volume 0 T)
    (der : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt y (v t) t ∧ ‖v t‖ ≤ d t) :
    ‖y T - y 0‖ ≤ ∫ t in (0 : ℝ)..T, d t := by
  let u := y T - y 0
  let g : Lattice →L[ℝ] ℝ := ‖u‖⁻¹ • innerSL ℝ u
  have hg : ‖g‖ ≤ 1 := by
    rw [show g = ‖u‖⁻¹ • innerSL ℝ u from rfl, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹)]
    by_cases h : ‖u‖ = 0
    · simp [h]
    · exact (inv_mul_cancel₀ h).le
  have eq : g (y T) - g (y 0) = ‖y T - y 0‖ := by
    rw [← map_sub]
    change ‖u‖⁻¹ * innerSL ℝ u u = ‖u‖
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]
    by_cases h : ‖u‖ = 0
    · simp [h]
    · exact inv_mul_cancel_left₀ h _
  have ac := ac_smooth hy (g.contDiff (n := 1))
  rw [← eq, ← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_ae_restrict hT ac.intervalIntegrable_deriv hd
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  rw [uIcc_of_le hT] at der
  filter_upwards [der] with t ht hm
  obtain ⟨hv, hv'⟩ := ht hm
  change deriv (g ∘ y) t ≤ d t
  rw [(g.hasFDerivAt.comp_hasDerivAt t hv).deriv]
  exact (le_abs_self _).trans ((g.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hv'))

/-- A forcing error is propagated with the signed exposure remaining after
its injection. Even if the total exposure vanishes, these suffixes need not. -/
theorem forced_bound {C ρ T : ℝ} {a : ℝ → ℝ} {x f : ℝ → Lattice}
    (ends : ∀ t a : ℝ, 0 ≤ t → |a| = 20 →
      ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤ C * Real.exp (-(ρ * t)))
    (hT : 0 ≤ T) (ha : IntervalIntegrable a volume 0 T)
    (hf : IntervalIntegrable (fun t => ‖f t‖) volume 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (ode : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt x (-atAmplitude (a t) (x t) + f t) t) :
    let A (s : ℝ) := ∫ t in (0 : ℝ)..s, a t
    ‖x T - exposureFlow T (A T) (x 0)‖ ≤
      ∫ s in (0 : ℝ)..T, C * Real.exp (-(T - s) + (1 - ρ) * |A T - A s| / 20) * ‖f s‖ := by
  intro A
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ => A T) 0 T :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval (fun t => T - t) 0 T :=
    (contDiff_const.sub contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  let y := fun s => exposureFlow (T - s) (A T - A s) (x s)
  let v := fun s => exposureFlow (T - s) (A T - A s) (f s)
  let w := fun s => C * Real.exp (-(T - s) + (1 - ρ) * |A T - A s| / 20)
  have ac : AbsolutelyContinuousOnInterval y 0 T := ac_flow drift hs (hc.fun_sub hA) hx
  have hw : ContinuousOn w (uIcc 0 T) := by
    have ha' := hA.continuousOn
    unfold w
    fun_prop
  have der : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt y (v t) t ∧ ‖v t‖ ≤ w t * ‖f t‖ := by
    filter_upwards [ha.ae_hasDerivAt_integral, ode] with t ht hd hm
    refine ⟨transported_deriv (A := A) (T := T) (ht hm 0 (by simp)) (hd hm), ?_⟩
    exact (le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (exposureFlow_bound ends _ _) (norm_nonneg _))
  have bound := norm_change hT ac (hf.continuousOn_mul hw) der
  simpa [y, w, A, exposureFlow] using bound

end Paths
end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exposureFlow_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exposureFlow_zero

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exposureFlow_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exposureFlow_add

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exposureFlow_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exposureFlow_const

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.switched_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.switched_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.switched_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.switched_balanced

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exposureFlow_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exposureFlow_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.switched_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.switched_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.integrable_solution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.integrable_solution

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.integrable_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.integrable_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.integrable_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.integrable_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.forced_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.forced_bound
