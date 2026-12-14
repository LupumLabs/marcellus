import Navier.JunctionContinuation.TraceCalculus
import Navier.ZeroNormalFace.Calibration
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Semicontinuity.Basic

/-! Physical-time traces on the local extension of an exact zero-normal face. -/

open Filter MeasureTheory Set

namespace Navier.ZeroNormalFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.JunctionContinuation (ac_evolve ac_on_subinterval ac_strict_add ae_on_subinterval)

inductive Mode where
  | a
  | b
  deriving DecidableEq

def mix (weight a b : ℝ) : ℝ := weight * a + (1 - weight) * b

@[simp] theorem mix_one (a b : ℝ) : mix 1 a b = a := by simp [mix]

@[simp] theorem mix_zero (a b : ℝ) : mix 0 a b = b := by simp [mix]

theorem mix_le_max {weight a b : ℝ} (h : weight ∈ Icc (0 : ℝ) 1) :
    mix weight a b ≤ max a b := by
  calc
    _ ≤ weight * max a b + (1 - weight) * max a b :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h.1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr h.2))
    _ = _ := by ring

theorem mix_pos {weight a b : ℝ} (h : weight ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < mix weight a b := by
  rcases h.2.eq_or_lt with eq | lt
  · simpa [eq] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h.1 ha.le) (mul_pos (sub_pos.mpr lt) hb)

/-- Both normal laws have zero intercept in the face coordinate. -/
structure Field where
  axial : Mode → AffineFlow
  lateral : Mode → AffineFlow
  normalSlope : Mode → ℝ

/-- The one measurable weight selects the full velocity. A pure weight chooses one of
the two actual traces. Values at the endpoints of the time interval do not affect the ODE. -/
structure Trace (field : Field) where
  stop : ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  weight : ℝ → ℝ
  stop_nonneg : 0 ≤ stop
  acX : AbsolutelyContinuousOnInterval x 0 stop
  acY : AbsolutelyContinuousOnInterval y 0 stop
  acZ : AbsolutelyContinuousOnInterval z 0 stop
  measurableWeight : Measurable weight
  dynamics : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), weight t ∈ Icc 0 1 ∧
    HasDerivAt x (mix (weight t) ((field.axial .a).rate (x t)) ((field.axial .b).rate (x t))) t ∧
    HasDerivAt y (mix (weight t) ((field.lateral .a).rate (y t))
      ((field.lateral .b).rate (y t))) t ∧
    HasDerivAt z (mix (weight t) (field.normalSlope .a) (field.normalSlope .b) * z t) t

/-- Elapsed deadline and hold limits are measured from the admitted launch at time zero.
The lateral sides are physical guards with priority over finish on an exact tie. -/
structure Problem where
  x0 : ℝ
  y0 : ℝ
  xf : ℝ
  sideLo : ℝ
  sideHi : ℝ
  gateLo : ℝ
  gateHi : ℝ
  deadline : ℝ
  hold : ℝ

namespace Trace

variable {field : Field}

/-- Almost everywhere, the shared weight selects one actual label. The A-label region
is measurable since it is the preimage of the singleton containing 1. -/
def Named (path : Trace field) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), path.weight t = 1 ∨ path.weight t = 0

theorem measurable_A_region (path : Trace field) : MeasurableSet {t | path.weight t = 1} :=
  path.measurableWeight (measurableSet_singleton 1)

theorem continuousX (path : Trace field) : ContinuousOn path.x (Icc 0 path.stop) := by
  simpa only [uIcc_of_le path.stop_nonneg] using path.acX.continuousOn

theorem continuousY (path : Trace field) : ContinuousOn path.y (Icc 0 path.stop) := by
  simpa only [uIcc_of_le path.stop_nonneg] using path.acY.continuousOn

/-- An exact launch on the face stays there for every measurable weight. -/
theorem on_face (path : Trace field) (launch : path.z 0 = 0) :
    ∀ t ∈ Icc 0 path.stop, path.z t = 0 := by
  let upper := max (field.normalSlope .a) (field.normalSlope .b)
  let damping := fun t : ℝ ↦ Real.exp (-2 * upper * t)
  let energy := fun t ↦ damping t * path.z t ^ 2
  have differentiableDamping : ContDiff ℝ 1 damping := by unfold damping; fun_prop
  have acDamping := differentiableDamping.contDiffOn.absolutelyContinuousOnInterval
    (a := 0) (b := path.stop)
  have ac : AbsolutelyContinuousOnInterval energy 0 path.stop := by
    simpa only [energy, pow_two] using acDamping.fun_mul (path.acZ.fun_mul path.acZ)
  have derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), deriv energy t ≤ 0 := by
    filter_upwards [path.dynamics] with t ht
    let coefficient := mix (path.weight t) (field.normalSlope .a) (field.normalSlope .b)
    have dampingDeriv : HasDerivAt damping (damping t * (-2 * upper)) t := by
      simpa [damping, Function.comp_def] using
        (Real.hasDerivAt_exp (-2 * upper * t)).comp t
          ((hasDerivAt_id t).const_mul (-2 * upper))
    have energyDeriv : HasDerivAt energy
        (2 * damping t * path.z t ^ 2 * (coefficient - upper)) t := by
      refine (dampingDeriv.fun_mul (ht.2.2.2.fun_pow 2)).congr_deriv ?_
      norm_num [coefficient]
      ring
    rw [energyDeriv.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _))
      (sub_nonpos.mpr (mix_le_max ht.1))
  intro t ht
  have comparison := endpoint_le_of_ae_deriv_nonpos ht.1
    (ac_on_subinterval ac le_rfl ht.1 ht.2)
    (ae_on_subinterval derivative le_rfl ht.2)
  simp only [energy, launch, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at comparison
  by_contra hne
  exact (not_lt_of_ge comparison) (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne))

/-- In a slab with positive axial rates, all eligible continuations make strict axial progress. -/
theorem strictMono_x (path : Trace field) {lo hi : ℝ}
    (inSlab : ∀ t ∈ Icc 0 path.stop, path.x t ∈ Icc lo hi)
    (forward : ∀ (mode : Mode) (x : ℝ), x ∈ Icc lo hi → 0 < (field.axial mode).rate x) :
    StrictMonoOn path.x (Icc 0 path.stop) := by
  have derivPos : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), 0 < deriv path.x t := by
    filter_upwards [path.dynamics, ae_restrict_mem measurableSet_Ioo] with t ht inside
    have hs := inSlab t (Ioo_subset_Icc_self inside)
    rw [ht.2.1.deriv]
    exact mix_pos ht.1 (forward .a _ hs) (forward .b _ hs)
  intro a ha b hb hab
  exact ac_strict_add hab (ac_on_subinterval path.acX ha.1 hab.le hb.2)
    (ae_on_subinterval derivPos ha.1 hb.2)

private theorem stays_nonnegative {f : ℝ → ℝ} {stop : ℝ}
    (ac : AbsolutelyContinuousOnInterval f 0 stop) (initial : 0 ≤ f 0)
    (derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), f t < 0 → 0 < deriv f t) :
    ∀ t ∈ Icc 0 stop, 0 ≤ f t := by
  intro b hb
  by_contra! negative
  let before := {t ∈ Icc (0 : ℝ) b | 0 ≤ f t}
  have continuous : ContinuousOn f (Icc 0 b) := by
    rw [← uIcc_of_le hb.1]
    exact (ac_on_subinterval ac le_rfl hb.1 hb.2).continuousOn
  have compact : IsCompact before :=
    continuous.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨a, latest⟩ := compact.exists_isGreatest
    ⟨0, ⟨⟨le_rfl, hb.1⟩, initial⟩⟩
  have ha : a ∈ Icc 0 b := latest.1.1
  have hab : a < b := lt_of_le_of_ne ha.2 (fun eq ↦ negative.not_ge (eq ▸ latest.1.2))
  have increasing : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < deriv f t := by
    filter_upwards [ae_on_subinterval derivative ha.1 hb.2, ae_restrict_mem measurableSet_Ioo]
      with t ht htInside
    apply ht
    by_contra! hne
    exact htInside.1.not_ge (latest.2 ⟨⟨ha.1.trans htInside.1.le, htInside.2.le⟩, hne⟩)
  have rise := ac_strict_add hab (ac_on_subinterval ac ha.1 hab.le hb.2) increasing
  exact negative.not_ge (latest.1.2.trans rise.le)

/-- Positive initial axial rates prevent a return below the launch coordinate, even
when the held patch extends upstream of the launch. -/
theorem axial_no_backtracking (path : Trace field) {x0 : ℝ} (start : path.x 0 = x0)
    (startForward : ∀ i : Mode, 0 < (field.axial i).rate x0) :
    ∀ t ∈ Icc 0 path.stop, x0 ≤ path.x t := by
  let slopeA := (field.axial .a).slope
  let slopeB := (field.axial .b).slope
  let upper := max slopeA slopeB
  let damping := fun t : ℝ ↦ Real.exp (-upper * t)
  let distance := fun t ↦ path.x t - x0
  let weightedDistance := fun t ↦ damping t * distance t
  have diffDamping : ContDiff ℝ 1 damping := by unfold damping; fun_prop
  have fixed : ContDiff ℝ 1 (fun _ : ℝ ↦ x0) := contDiff_const
  have acDistance : AbsolutelyContinuousOnInterval distance 0 path.stop :=
    path.acX.fun_sub fixed.contDiffOn.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval weightedDistance 0 path.stop :=
    diffDamping.contDiffOn.absolutelyContinuousOnInterval.fun_mul acDistance
  have derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop),
      weightedDistance t < 0 → 0 < deriv weightedDistance t := by
    filter_upwards [path.dynamics] with t ht negative
    let slope := mix (path.weight t) slopeA slopeB
    let rate := mix (path.weight t) ((field.axial .a).rate x0) ((field.axial .b).rate x0)
    have dampingDeriv : HasDerivAt damping (damping t * (-upper)) t := by
      simpa [damping, Function.comp_def] using
        (Real.hasDerivAt_exp (-upper * t)).comp t ((hasDerivAt_id t).const_mul (-upper))
    have distanceDeriv : HasDerivAt distance (rate + slope * distance t) t := by
      refine (ht.2.1.sub_const x0).congr_deriv ?_
      simp only [distance, slope, slopeA, slopeB, rate, mix, AffineFlow.rate]
      ring
    have weightedDeriv : HasDerivAt weightedDistance
        (damping t * (rate + (slope - upper) * distance t)) t := by
      refine (dampingDeriv.fun_mul distanceDeriv).congr_deriv ?_
      ring
    have positiveDamping : 0 < damping t := Real.exp_pos _
    have distanceNeg : distance t < 0 := by
      apply lt_of_not_ge
      intro h
      exact negative.not_ge (mul_nonneg positiveDamping.le h)
    have ratePos : 0 < rate := mix_pos ht.1 (startForward .a) (startForward .b)
    have slopeLe : slope ≤ upper := mix_le_max ht.1
    rw [weightedDeriv.deriv]
    exact mul_pos positiveDamping
      (add_pos_of_pos_of_nonneg ratePos (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr slopeLe) distanceNeg.le))
  have stays := stays_nonnegative ac (by simp [weightedDistance, distance, start])
    derivative
  intro t ht
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos (-upper * t))).mp (stays t ht))

/-- A guarded first finish has an exact on-face launch and avoids both higher-priority
guards through the closed finish time. -/
structure FirstFinish (path : Trace field) (problem : Problem) : Prop where
  startX : path.x 0 = problem.x0
  startY : path.y 0 = problem.y0
  startZ : path.z 0 = 0
  finishX : path.x path.stop = problem.xf
  earlier : ∀ t ∈ Ico 0 path.stop, path.x t < problem.xf
  clearance : ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo problem.sideLo problem.sideHi
  hold : path.stop ≤ problem.hold

theorem FirstFinish.pos {path : Trace field} {problem : Problem}
    (finish : path.FirstFinish problem) (width : problem.x0 < problem.xf) : 0 < path.stop := by
  rcases path.stop_nonneg.eq_or_lt with zero | pos
  · have endX := finish.finishX
    rw [← zero, finish.startX] at endX
    exact absurd endX width.ne
  · exact pos

theorem FirstFinish.inSlab {path : Trace field} {problem : Problem}
    (finish : path.FirstFinish problem)
    (startForward : ∀ i : Mode, 0 < (field.axial i).rate problem.x0) :
    ∀ t ∈ Icc 0 path.stop, path.x t ∈ Icc problem.x0 problem.xf := by
  intro t ht
  refine ⟨path.axial_no_backtracking finish.startX startForward t ht, ?_⟩
  rcases ht.2.lt_or_eq with earlier | final
  · exact (finish.earlier t ⟨ht.1, earlier⟩).le
  · exact (final ▸ finish.finishX).le

theorem firstFinish_of_axial_rates_pos (path : Trace field) (problem : Problem)
    (startX : path.x 0 = problem.x0) (startY : path.y 0 = problem.y0)
    (startZ : path.z 0 = 0) (finishX : path.x path.stop = problem.xf)
    (inSlab : ∀ t ∈ Icc 0 path.stop, path.x t ∈ Icc problem.x0 problem.xf)
    (forward : ∀ (mode : Mode) (x : ℝ), x ∈ Icc problem.x0 problem.xf →
      0 < (field.axial mode).rate x)
    (clearance : ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo problem.sideLo problem.sideHi)
    (hold : path.stop ≤ problem.hold) : path.FirstFinish problem where
  startX := startX
  startY := startY
  startZ := startZ
  finishX := finishX
  earlier := fun _ ht ↦ finishX ▸
    path.strictMono_x inSlab forward ⟨ht.1, ht.2.le⟩ ⟨path.stop_nonneg, le_rfl⟩ ht.2
  clearance := clearance
  hold := hold

/-- Both the deadline and lateral gate are inclusive for a first finish. -/
structure Hits (path : Trace field) (problem : Problem) : Prop where
  first : path.FirstFinish problem
  byDeadline : path.stop ≤ problem.deadline
  inGate : path.y path.stop ∈ Icc problem.gateLo problem.gateHi

noncomputable def constantMode (field : Field) (mode : Mode) (x0 y0 z0 stop : ℝ)
    (hstop : 0 ≤ stop) : Trace field where
  stop := stop
  x := (field.axial mode).evolve x0
  y := (field.lateral mode).evolve y0
  z := (⟨0, field.normalSlope mode⟩ : AffineFlow).evolve z0
  weight := fun _ ↦ if mode = .a then 1 else 0
  stop_nonneg := hstop
  acX := ac_evolve _ _ _ _
  acY := ac_evolve _ _ _ _
  acZ := ac_evolve _ _ _ _
  measurableWeight := measurable_const
  dynamics := Filter.Eventually.of_forall fun t ↦ by
    have hx := (field.axial mode).hasDerivAt_evolve_rate x0 t
    have hy := (field.lateral mode).hasDerivAt_evolve_rate y0 t
    have hz := (⟨0, field.normalSlope mode⟩ : AffineFlow).hasDerivAt_evolve_rate z0 t
    cases mode
    · simpa [AffineFlow.rate] using
        And.intro (show (1 : ℝ) ∈ Icc 0 1 from by simp) (And.intro hx (And.intro hy hz))
    · simpa [AffineFlow.rate] using
        And.intro (show (0 : ℝ) ∈ Icc 0 1 from by simp) (And.intro hx (And.intro hy hz))

theorem constantMode_named (field : Field) (mode : Mode) (x0 y0 z0 stop : ℝ)
    (hstop : 0 ≤ stop) : (constantMode field mode x0 y0 z0 stop hstop).Named :=
  Filter.Eventually.of_forall fun _ ↦ by cases mode <;> simp [constantMode]

end Trace

end Navier.ZeroNormalFace
