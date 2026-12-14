import Navier.Analysis.ShearRelative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Testing by regular paths in the form domain

The primitive weak equation uses one fixed spatial vector at a time.
Scalar integration by parts gives the moving equation for finite sums,
and a dominated approximation passes to tests with a dual time derivative.
Only the competitor's energy inequality allows a defect.
-/

namespace Navier.Shear.Nonlinear

open Filter MeasureTheory Set Real
open scoped InnerProductSpace Interval Topology

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A moving trace, its form-domain representative and its dual derivative. -/
structure MovingTest (V H : Type*) [AddCommGroup V] [Module ℝ V] where
  trace : ℝ → H
  form : ℝ → V
  dt : ℝ → V →ₗ[ℝ] ℝ

def EnergyForms.adjoint (P : EnergyForms V H) (w p : V) : V →ₗ[ℝ] ℝ where
  toFun x := -(P.L x p + P.B w x p + P.B x w p)
  map_add' x y := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' c x := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

namespace MovingTest

variable (P : EnergyForms V H)

def rate (a : MovingTest V H) (s : ℝ) (x : V) : ℝ :=
  a.dt s x + P.drift x (a.form s)

def mode (f : ℝ → ℝ) (x : V) : MovingTest V H where
  trace s := f s • P.lift x
  form s := f s • x
  dt s := deriv f s • (innerₗ H (P.lift x)).comp P.lift

def plus (a b : MovingTest V H) : MovingTest V H :=
  ⟨a.trace + b.trace, a.form + b.form, a.dt + b.dt⟩

/-- Finite sums of fixed spatial vectors with absolutely continuous coefficients. -/
inductive Elementary (T : ℝ) : MovingTest V H → Prop
  | mode (f : ℝ → ℝ) (x : V) (hf : AbsolutelyContinuousOnInterval f 0 T) :
      Elementary T (mode P f x)
  | plus {a b} : Elementary T a → Elementary T b → Elementary T (plus a b)

/-- Approximation only in the pairings entering the equation. The envelope
is uniform on each energy ball apart from an integrable dissipation term.
Neither this condition nor regularity mentions a competing solution. -/
def Approximable (a : MovingTest V H) (T : ℝ) : Prop :=
  ∃ b : ℕ → MovingTest V H, (∀ n, Elementary P T (b n)) ∧
    (∀ t ∈ Icc 0 T, Tendsto (fun n => (b n).trace t) atTop (𝓝 (a.trace t))) ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x : V,
      Tendsto (fun n => (b n).dt s x) atTop (𝓝 (a.dt s x)) ∧
      Tendsto (fun n => P.drift x ((b n).form s)) atTop (𝓝 (P.drift x (a.form s)))) ∧
    ∀ M : ℝ, ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ (n : ℕ) (x : V), ‖P.lift x‖ ≤ M →
        |(b n).dt s x| + |P.drift x ((b n).form s)| ≤ g s + |P.L x x|

/-- Scalar time primitives at fixed spatial tests suffice. In particular
the time derivative is not required to take values in the energy space. -/
structure Regular (a : MovingTest V H) (T : ℝ) : Prop where
  continuous : ContinuousOn a.trace (Icc 0 T)
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), P.lift (a.form s) = a.trace s
  energy : IntervalIntegrable (fun s => P.L (a.form s) (a.form s)) volume 0 T
  fixed : ∀ x : V, IntervalIntegrable (fun s => a.dt s x) volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ⟪P.lift x, a.trace t⟫_ℝ = ⟪P.lift x, a.trace 0⟫_ℝ + ∫ s in (0 : ℝ)..t, a.dt s x
  approx : Approximable P a T

end MovingTest

/-- The weak equation prior to imposing any energy inequality. -/
structure WeakEquation (P : EnergyForms V H) (v : ℝ → H) (u : ℝ → V) (T : ℝ) : Prop where
  weak : ∀ x : H, ContinuousOn (fun s => ⟪x, v s⟫_ℝ) (Icc 0 T)
  bounded : ∃ M : ℝ, ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), P.lift (u s) = v s
  energy : IntervalIntegrable (fun s => P.L (u s) (u s)) volume 0 T
  fixed : ∀ x : V, IntervalIntegrable (fun s => P.drift (u s) x) volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ⟪P.lift x, v t⟫_ℝ = ⟪P.lift x, v 0⟫_ℝ + ∫ s in (0 : ℝ)..t, P.drift (u s) x

structure WeakCompetitor (P : EnergyForms V H) (v : ℝ → H) (u : ℝ → V) (T : ℝ) : Prop
    extends WeakEquation P v u T where
  inequality : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ‖v t‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, 2 * P.L (u s) (u s)

/-- The two moving tests before imposing any quantitative form bounds. -/
structure TestedPair (P : EnergyForms V H) (W ψ : ℝ → H) (T : ℝ) where
  w : ℝ → V
  p : ℝ → V
  forward : MovingTest.Regular P ⟨W, w, fun s => P.drift (w s)⟩ T
  backward : MovingTest.Regular P ⟨ψ, p, fun s => P.adjoint (w s) (p s)⟩ T

/-- Both regular equations and all three form bounds are independent
of the competitor. The stress bound is one-sided and only diagonal. -/
structure RegularPair (P : EnergyForms V H) (W ψ : ℝ → H) (T : ℝ) where
  w : ℝ → V
  p : ℝ → V
  forward : MovingTest.Regular P ⟨W, w, fun s => P.drift (w s)⟩ T
  backward : MovingTest.Regular P ⟨ψ, p, fun s => P.adjoint (w s) (p s)⟩ T
  linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2
  strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w s) x ≤ ‖P.lift x‖ ^ 2 / 2000
  stress : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x x (p s) ≤ 18.2 * ‖P.lift x‖ ^ 2

variable {P : EnergyForms V H} {v W ψ : ℝ → H} {u : ℝ → V} {T t Q : ℝ}
  {a : MovingTest V H}

private theorem slab_sub (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T := by
  rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  exact Icc_subset_Icc_right ht.2

namespace WeakEquation

def Tested (P : EnergyForms V H) (v : ℝ → H) (u : ℝ → V) (T : ℝ) (a : MovingTest V H) : Prop :=
  IntervalIntegrable (fun s => a.rate P s (u s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, ⟪a.trace t, v t⟫_ℝ = ⟪a.trace 0, v 0⟫_ℝ +
      ∫ s in (0 : ℝ)..t, a.rate P s (u s)

private theorem mode (h : WeakEquation P v u T) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T) (x : V) :
    Tested P v u T (MovingTest.mode P f x) := by
  let g := fun t => ⟪P.lift x, v 0⟫_ℝ + ∫ s in (0 : ℝ)..t, P.drift (u s) x
  obtain ⟨hi, he⟩ := h.fixed x
  have hg : AbsolutelyContinuousOnInterval g 0 T := by
    have hc : AbsolutelyContinuousOnInterval (fun _ => ⟪P.lift x, v 0⟫_ℝ) 0 T := by
      simp [AbsolutelyContinuousOnInterval, tendsto_const_nhds]
    exact hc.fun_add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪P.lift x, v t⟫_ℝ = g t := by
    rcases hT.eq_or_lt with hz | hp
    · have : t = 0 := le_antisymm (ht.2.trans_eq hz.symm) ht.1
      simp [g, this]
    have cg := hg.continuousOn
    rw [uIcc_of_le hT] at cg
    exact Measure.eqOn_Icc_of_ae_eq volume hp.ne he (h.weak _) cg ht
  have rate : (fun s => deriv f s * g s + f s * deriv g s) =ᵐ[volume.restrict (Ι (0 : ℝ) T)]
      fun s => (MovingTest.mode P f x).rate P s (u s) := by
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h.traces] with s hs hd hu
    have hder : deriv g s = P.drift (u s) x := by
      have hx : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self hs
      exact ((hd hx 0 left_mem_uIcc).const_add _).deriv
    rw [hder, ← eq s (Ioc_subset_Icc_self hs)]
    simp [MovingTest.rate, MovingTest.mode, hu]
  have int := (hf.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn).add
    (hg.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn)
  refine ⟨int.congr_ae rate, fun t ht => ?_⟩
  have sub : Ι (0 : ℝ) t ⊆ Ι (0 : ℝ) T := by
    rw [uIoc_of_le ht.1, uIoc_of_le hT]
    exact Ioc_subset_Ioc_right ht.2
  rw [← intervalIntegral.integral_congr_ae_restrict
    (ae_mono (Measure.restrict_mono sub le_rfl) rate),
    (hf.mono (slab_sub ht)).integral_deriv_mul_eq_sub (hg.mono (slab_sub ht))]
  simp only [MovingTest.mode, real_inner_smul_left, eq t ht, eq 0 (left_mem_Icc.mpr hT)]
  ring

theorem elementary (h : WeakEquation P v u T) (hT : 0 ≤ T) (ha : MovingTest.Elementary P T a) :
    Tested P v u T a := by
  induction ha with
  | mode f x hf => exact h.mode hT hf x
  | @plus a b _ _ ia ib =>
    have eq (s : ℝ) : (a.plus b).rate P s (u s) = a.rate P s (u s) + b.rate P s (u s) := by
      simp only [MovingTest.rate, MovingTest.plus, Pi.add_apply, LinearMap.add_apply, map_add]
      ring
    simp only [Tested, eq]
    refine ⟨ia.1.add ib.1, fun t ht => ?_⟩
    rw [intervalIntegral.integral_add (ia.1.mono_set (slab_sub ht))
      (ib.1.mono_set (slab_sub ht))]
    simp only [MovingTest.plus, Pi.add_apply, inner_add_left, ia.2 t ht, ib.2 t ht]
    ring

/-- Density step from finite spatial sums to the full regular test.
The primitive equation has been upgraded from almost every endpoint to
every endpoint before taking this limit. -/
theorem moving (h : WeakEquation P v u T) (hT : 0 ≤ T) (ha : MovingTest.Approximable P a T) :
    Tested P v u T a := by
  obtain ⟨b, hb, hc, hd, hm⟩ := ha
  obtain ⟨M, hM⟩ := h.bounded
  obtain ⟨g, ig, hg⟩ := hm M
  let F := fun n s => (b n).rate P s (u s)
  let G := fun s => g s + |P.L (u s) (u s)|
  have iG : IntervalIntegrable G volume 0 T := ig.add h.energy.abs
  have test (n : ℕ) := h.elementary hT (hb n)
  have conv : ∀ᵐ s ∂volume.restrict (Ι (0 : ℝ) T),
      Tendsto (fun n => F n s) atTop (𝓝 (a.rate P s (u s))) := by
    rw [uIoc_of_le hT]
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hd] with s hs
    exact (hs (u s)).1.add (hs (u s)).2
  have bound : ∀ᵐ s ∂volume.restrict (Ι (0 : ℝ) T), ∀ n, ‖F n s‖ ≤ G s := by
    rw [uIoc_of_le hT]
    apply ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    filter_upwards [hg, h.traces, ae_restrict_mem measurableSet_Icc] with s hs hu ht
    intro n
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (hs n (u s) (hu ▸ hM s ht))
  have meas (n : ℕ) := (test n).1.aestronglyMeasurable_restrict_uIoc
  constructor
  · refine iG.mono_fun' (aestronglyMeasurable_of_tendsto_ae atTop meas conv) ?_
    filter_upwards [conv, bound] with s hs hb'
    exact le_of_tendsto (hs.norm) (Eventually.of_forall hb')
  intro t ht
  have sub : Ι (0 : ℝ) t ⊆ Ι (0 : ℝ) T := by
    rw [uIoc_of_le ht.1, uIoc_of_le hT]
    exact Ioc_subset_Ioc_right ht.2
  have lim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, F n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, a.rate P s (u s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun n => (meas n).mono_measure (Measure.restrict_mono sub le_rfl))
      (Eventually.of_forall fun n => ?_) (iG.mono_set (slab_sub ht)) ?_
    · rw [← ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) bound] with s hs using hs n
    · rw [← ae_restrict_iff' measurableSet_uIoc]
      exact ae_mono (Measure.restrict_mono sub le_rfl) conv
  have l := (hc t ht).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v t))
  have r := ((hc 0 (left_mem_Icc.mpr hT)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v 0))).add lim
  exact tendsto_nhds_unique (l.congr' (Eventually.of_forall fun n => (test n).2 t ht)) r

end WeakEquation

theorem EnergyForms.drift_self (P : EnergyForms V H) (x : V) : P.drift x x = P.L x x := by
  simp only [EnergyForms.drift, LinearMap.add_apply]
  linarith only [P.skew x x x]

namespace TestedPair

variable (pair : TestedPair P W ψ T)

theorem equation : WeakEquation P W pair.w T where
  weak _ := continuousOn_const.inner pair.forward.continuous
  bounded := isCompact_Icc.exists_bound_of_continuousOn pair.forward.continuous
  traces := pair.forward.traces
  energy := pair.forward.energy
  fixed := pair.forward.fixed

/-- Testing the reference against itself gives energy equality on the
closed slab, including the terminal trace. -/
theorem energy_eq (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    ‖W t‖ ^ 2 = ‖W 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, 2 * P.L (pair.w s) (pair.w s) := by
  have e := (pair.equation.moving hT pair.forward.approx).2 t ht
  simpa only [MovingTest.rate, real_inner_self_eq_norm_sq, EnergyForms.drift_self, two_mul] using e

theorem competitor (hT : 0 ≤ T) : WeakCompetitor P W pair.w T where
  toWeakEquation := pair.equation
  inequality := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (pair.energy_eq hT ht).le

end TestedPair

namespace RegularPair

variable (pair : RegularPair P W ψ T)

def tested : TestedPair P W ψ T := ⟨pair.w, pair.p, pair.forward, pair.backward⟩

theorem equation : WeakEquation P W pair.w T := pair.tested.equation

theorem energy_eq (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    ‖W t‖ ^ 2 = ‖W 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, 2 * P.L (pair.w s) (pair.w s) :=
  pair.tested.energy_eq hT ht

theorem competitor (hT : 0 ≤ T) : WeakCompetitor P W pair.w T := pair.tested.competitor hT

end RegularPair

namespace WeakCompetitor

variable (h : WeakCompetitor P v u T)
include h

/-- The cross term comes from the moving test, not an inequality on the
difference. In particular the weak solution need not test against itself. -/
theorem tested_energy (pair : TestedPair P W ψ T) (hT : 0 ≤ T) :
    EnergyTests P v W u pair.w 0 T := by
  have cross := h.toWeakEquation.moving hT pair.forward.approx
  simp only [WeakEquation.Tested, MovingTest.rate] at cross
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [inner_sub_right]
    exact (h.weak x).sub (pair.equation.weak x)
  · exact h.traces.and pair.forward.traces
  · simp only [EnergyForms.drift_self]
    exact h.energy.const_mul 2
  · simp only [Pi.zero_apply, add_zero, EnergyForms.drift_self]
    exact pair.equation.energy.const_mul 2
  · simp only [Pi.zero_apply, add_zero, add_comm (P.drift (u _) _)]
    exact cross.1.const_mul 2
  · filter_upwards [h.inequality, ae_restrict_mem measurableSet_Icc] with t hi ht
    simp only [Pi.zero_apply, add_zero, EnergyForms.drift_self]
    refine ⟨hi, pair.energy_eq hT ht, ?_⟩
    rw [real_inner_comm, real_inner_comm (W 0), cross.2 t ht, mul_add,
      ← intervalIntegral.integral_const_mul]
    simp only [add_comm (P.drift (u _) _)]

theorem tested_relative (pair : TestedPair P W ψ T) {K : ℝ} (hT : T ≤ 1) (hK : 0 ≤ K)
    (rate : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, 2 * (P.L x x + P.B x (pair.w s) x) ≤
      K * ‖P.lift x‖ ^ 2) (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ^ 2 ≤ exp (K * t) * ‖v 0 - W 0‖ ^ 2 := by
  have r := (h.tested_energy pair (ht.1.trans ht.2)).compare hT hK le_rfl
    (by simpa using rate) ht
  simpa using r

variable (pair : RegularPair P W ψ T)
include pair

theorem energy_tests (hT : 0 ≤ T) : EnergyTests P v W u pair.w 0 T :=
  h.tested_energy pair.tested hT

theorem relative (hT : T ∈ Icc (0 : ℝ) 0.7) (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ^ 2 ≤ exp (10.001 * t) * ‖v 0 - W 0‖ ^ 2 := by
  refine h.tested_relative pair.tested (hT.2.trans (by norm_num)) (by norm_num) ?_ ht
  filter_upwards [pair.strain] with s hs
  intro x
  change 2 * (P.L x x + P.B x (pair.w s) x) ≤ _
  linarith only [pair.linear x, hs x]

end WeakCompetitor

/-- Both ordered mixed terms are removed by the full adjoint. -/
theorem EnergyForms.adjoint_cancel (P : EnergyForms V H) (x w p : V) :
    P.adjoint w p x + P.drift x p - (P.adjoint w p w + P.drift w p) =
      P.B (x - w) (x - w) p := by
  simp only [adjoint, drift, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_sub,
    LinearMap.sub_apply]
  ring

namespace WeakCompetitor

variable (h : WeakCompetitor P v u T)
include h

/-- The tested quadratic stress is integrable by subtraction. No
pointwise lower estimate for the signed stress enters the argument. -/
theorem tested_stress (pair : TestedPair P W ψ T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => P.B (u s - pair.w s) (u s - pair.w s) (pair.p s)) volume 0 T ∧
    ⟪ψ T, v T - W T⟫_ℝ = ⟪ψ 0, v 0 - W 0⟫_ℝ +
      ∫ s in (0 : ℝ)..T, P.B (u s - pair.w s) (u s - pair.w s) (pair.p s) := by
  have ve := h.toWeakEquation.moving hT pair.backward.approx
  have we := pair.equation.moving hT pair.backward.approx
  have endmem := right_mem_Icc.mpr hT
  simp only [WeakEquation.Tested, MovingTest.rate] at ve we
  simp only [← P.adjoint_cancel]
  refine ⟨ve.1.sub we.1, ?_⟩
  rw [inner_sub_right, inner_sub_right, ve.2 T endmem, we.2 T endmem,
    intervalIntegral.integral_sub ve.1 we.1]
  ring

theorem tested_endpoint_le (pair : TestedPair P W ψ T) {K G : ℝ} (hT : 0 ≤ T) (hG : 0 ≤ G)
    (stress : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x x (pair.p s) ≤ G * ‖P.lift x‖ ^ 2)
    (relative : ∀ t ∈ Icc 0 T, ‖v t - W t‖ ^ 2 ≤ exp (K * t) * ‖v 0 - W 0‖ ^ 2)
    (hQ : (∫ s in (0 : ℝ)..T, G * exp (K * s)) ≤ Q) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + Q * ‖v 0 - W 0‖ ^ 2 := by
  obtain ⟨hi, he⟩ := h.tested_stress pair hT
  rw [he]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ (sq_nonneg _))
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_ae_restrict hT hi (Continuous.intervalIntegrable
    (by fun_prop) _ _)
  filter_upwards [stress, h.traces, pair.forward.traces, ae_restrict_mem measurableSet_Icc]
    with s hs hu hw ht
  have est := hs (u s - pair.w s)
  rw [map_sub P.lift, hu, hw] at est
  rw [mul_assoc]
  exact est.trans (mul_le_mul_of_nonneg_left (relative s ht) hG)

variable (pair : RegularPair P W ψ T)
include pair

theorem stress_identity (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => P.B (u s - pair.w s) (u s - pair.w s) (pair.p s)) volume 0 T ∧
    ⟪ψ T, v T - W T⟫_ℝ = ⟪ψ 0, v 0 - W 0⟫_ℝ +
      ∫ s in (0 : ℝ)..T, P.B (u s - pair.w s) (u s - pair.w s) (pair.p s) :=
  h.tested_stress pair.tested hT

theorem endpoint_le (hT : T ∈ Icc (0 : ℝ) 0.7)
    (hQ : (∫ s in (0 : ℝ)..T, 18.2 * exp (10.001 * s)) ≤ Q) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + Q * ‖v 0 - W 0‖ ^ 2 :=
  h.tested_endpoint_le pair.tested hT.1 (by norm_num) pair.stress
    (fun _ => h.relative pair hT) hQ

end WeakCompetitor
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.WeakEquation.moving' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakEquation.moving

/-- info: 'Navier.Shear.Nonlinear.RegularPair.competitor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RegularPair.competitor

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.energy_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.energy_tests

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.relative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.relative

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.stress_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.stress_identity

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.endpoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.endpoint_le
