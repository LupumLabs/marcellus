import Navier.SwappedFace.Global
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Continued first contact in a common-profile layer on the routed stationary face.
The formula for the velocity is local to the two-cell tube. -/

open Filter Set
open scoped Topology ContDiff

namespace Navier.SwappedFace.SmoothedFinish

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.JunctionContinuation (ac_evolve)
open Navier.ZeroNormalFace (Trace mix mix_le_max mix_pos)

noncomputable section

/-- The profile is the upper-cell weight. The existing relaxed trace uses the
lower-cell weight, so its weight is the complement of the center profile. -/
def blendedFlow (p : ℝ) : AffineFlow :=
  ⟨mix p routedJets.upperAxial.intercept routedJets.lowerAxial.intercept,
    mix p routedJets.upperAxial.slope routedJets.lowerAxial.slope⟩

theorem blendedFlow_rate (p q : ℝ) :
    (blendedFlow p).rate q = mix p (routedJets.upperAxial.rate q) (routedJets.lowerAxial.rate q) := by
  simp only [blendedFlow, AffineFlow.rate, mix]
  ring

private theorem mix_complement (p a b : ℝ) : mix (1 - p) a b = mix p b a := by
  unfold mix
  ring

theorem blendedFlow_complement_rate (p q : ℝ) :
    (blendedFlow (1 - p)).rate q =
      mix p (routedJets.lowerAxial.rate q) (routedJets.upperAxial.rate q) := by
  rw [blendedFlow_rate, mix_complement]

@[simp] theorem blendedFlow_half : blendedFlow (1 / 2) = routedJets.mean := by
  simp only [blendedFlow, Jets.mean, mix]
  congr 1 <;> ring

theorem blendedFlow_pos {p : ℝ} (hp : p ∈ Icc 0 1) :
    0 < (blendedFlow p).intercept ∧ 0 < (blendedFlow p).slope :=
  ⟨mix_pos hp routed_ordered.interceptPos (routed_ordered.interceptPos.trans
      routed_ordered.interceptLt),
    mix_pos hp routed_ordered.slopePos (routed_ordered.slopePos.trans routed_ordered.slopeLt)⟩

private theorem complement_mem {p : ℝ} (hp : p ∈ Icc 0 1) : 1 - p ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩

/-- Uniform positive axial-speed bound on the forward slab. -/
theorem rate_lower {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : 0 ≤ q) :
    routedJets.upperAxial.intercept ≤ (blendedFlow p).rate q := by
  have gap := Jets.upper_rate_lt_lower routed_ordered hq
  calc
    _ ≤ routedJets.upperAxial.rate q :=
      le_add_of_nonneg_right (mul_nonneg routed_ordered.slopePos.le hq)
    _ = mix p (routedJets.upperAxial.rate q) (routedJets.upperAxial.rate q) := by unfold mix; ring
    _ ≤ mix p (routedJets.upperAxial.rate q) (routedJets.lowerAxial.rate q) := by
      unfold mix
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left gap.le (sub_nonneg.mpr hp.2))
    _ = _ := (blendedFlow_rate p q).symm

/-- The same normal affine law is used in both incident cells. -/
def normalFlow : AffineFlow :=
  ⟨0, routedJets.field.normalSlope .a⟩

theorem normalFlow_rate (z : ℝ) (mode : Navier.ZeroNormalFace.Mode) :
    normalFlow.rate z = RoutedGlobal.field.normalSlope mode * z := by
  rw [RoutedGlobal.field_eq]
  simp [normalFlow, Jets.field, AffineFlow.rate]

/-- Velocity in the tube where the declared profile blends both tangential
components with the same weight. The coordinates are centered on the shared face. -/
def localVelocity (profile : ℝ → ℝ) (thickness x y z : ℝ) : ℝ × ℝ × ℝ :=
  let p := profile (z / thickness)
  ((blendedFlow p).rate x, (blendedFlow (1 - p)).rate y, normalFlow.rate z)

theorem localVelocity_of_zero {profile : ℝ → ℝ} {thickness x y z : ℝ}
    (h : profile (z / thickness) = 0) :
    localVelocity profile thickness x y z =
      ((RoutedGlobal.field.axial .a).rate x, (RoutedGlobal.field.lateral .a).rate y,
        RoutedGlobal.field.normalSlope .a * z) := by
  rw [localVelocity, h, normalFlow_rate z .a]
  rw [RoutedGlobal.field_eq]
  simp [blendedFlow_rate, Jets.field]

theorem localVelocity_of_one {profile : ℝ → ℝ} {thickness x y z : ℝ}
    (h : profile (z / thickness) = 1) :
    localVelocity profile thickness x y z =
      ((RoutedGlobal.field.axial .b).rate x, (RoutedGlobal.field.lateral .b).rate y,
        RoutedGlobal.field.normalSlope .b * z) := by
  rw [localVelocity, h, normalFlow_rate z .b]
  rw [RoutedGlobal.field_eq]
  simp [blendedFlow_rate, Jets.field]

theorem localVelocity_contDiff {profile : ℝ → ℝ} (smooth : ContDiff ℝ ∞ profile)
    (thickness : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ localVelocity profile thickness q.1 q.2.1 q.2.2) := by
  simp only [localVelocity, normalFlow, AffineFlow.rate, blendedFlow, mix]
  fun_prop

/-- On the tube the complementary tangential slopes cancel the normal slope
pointwise. The profile is constant in each horizontal partial derivative. -/
theorem localVelocity_divergence (profile : ℝ → ℝ) (thickness x y z : ℝ) :
    deriv (fun u ↦ (localVelocity profile thickness u y z).1) x +
      deriv (fun u ↦ (localVelocity profile thickness x u z).2.1) y +
      deriv (fun u ↦ (localVelocity profile thickness x y u).2.2) z = 0 := by
  let p := profile (z / thickness)
  have dx : HasDerivAt (fun u ↦ (localVelocity profile thickness u y z).1)
      (blendedFlow p).slope x := (hasDerivAt_const_mul _).const_add _
  have dy : HasDerivAt (fun u ↦ (localVelocity profile thickness x u z).2.1)
      (blendedFlow (1 - p)).slope y := (hasDerivAt_const_mul _).const_add _
  have dz : HasDerivAt (fun u ↦ (localVelocity profile thickness x y u).2.2)
      normalFlow.slope z := (hasDerivAt_const_mul _).const_add _
  rw [dx.deriv, dy.deriv, dz.deriv]
  simp only [blendedFlow, normalFlow, Jets.field, mix]
  ring

/-- Pointwise physical-time ODE in the common-profile tube. -/
def SolvesAt (profile : ℝ → ℝ) (thickness : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : Prop :=
  let velocity := localVelocity profile thickness (x t) (y t) (z t)
  HasDerivAt x velocity.1 t ∧ HasDerivAt y velocity.2.1 t ∧ HasDerivAt z velocity.2.2 t

def axial (p t : ℝ) : ℝ := (blendedFlow p).evolve 0 t

def lateral (p t : ℝ) : ℝ := (blendedFlow (1 - p)).evolve 0 t

@[simp] theorem axial_zero (p : ℝ) : axial p 0 = 0 := AffineFlow.evolve_zero _ _

@[simp] theorem lateral_zero (p : ℝ) : lateral p 0 = 0 := AffineFlow.evolve_zero _ _

/-- For each positive thickness the profile enters the on-plane ODE only through
its center value. The solution satisfies the actual layer ODE pointwise. -/
theorem solvesAt_center (profile : ℝ → ℝ) (thickness t : ℝ) :
    SolvesAt profile thickness (axial (profile 0)) (lateral (profile 0)) (fun _ ↦ 0) t := by
  unfold SolvesAt axial lateral
  refine ⟨?_, ?_, ?_⟩
  · simpa only [localVelocity, zero_div] using
      (blendedFlow (profile 0)).hasDerivAt_evolve_rate 0 t
  · simpa only [localVelocity, zero_div] using
      (blendedFlow (1 - profile 0)).hasDerivAt_evolve_rate 0 t
  · simpa [localVelocity, normalFlow, AffineFlow.rate] using hasDerivAt_const t (0 : ℝ)

/-- Every local classical solution from the centered launch agrees with the
explicit trajectory for as long as the common-profile ODE holds. -/
theorem eq_center_of_solves {profile : ℝ → ℝ} {thickness stop : ℝ} {x y z : ℝ → ℝ}
    (stopNonneg : 0 ≤ stop) (startX : x 0 = 0) (startY : y 0 = 0) (startZ : z 0 = 0)
    (contX : ContinuousOn x (Icc 0 stop)) (contY : ContinuousOn y (Icc 0 stop))
    (contZ : ContinuousOn z (Icc 0 stop))
    (ode : ∀ t ∈ Ioo 0 stop, SolvesAt profile thickness x y z t) :
    EqOn x (axial (profile 0)) (Icc 0 stop) ∧
      EqOn y (lateral (profile 0)) (Icc 0 stop) ∧ EqOn z (fun _ ↦ 0) (Icc 0 stop) := by
  have plane : EqOn z (fun _ ↦ 0) (Icc 0 stop) := by
    have exactZ := normalFlow.eq_evolve_of_derivative_on stopNonneg contZ
      (fun t ht ↦ (ode t ht).2.2)
    intro t ht
    simpa [startZ, normalFlow, AffineFlow.evolve, AffineFlow.rate] using exactZ ht
  refine ⟨?_, ?_, plane⟩
  · have exactX := (blendedFlow (profile 0)).eq_evolve_of_derivative_on stopNonneg contX
      (fun t ht ↦ by simpa only [localVelocity, plane (Ioo_subset_Icc_self ht), zero_div]
        using (ode t ht).1)
    change EqOn x ((blendedFlow (profile 0)).evolve 0) (Icc 0 stop)
    rwa [startX] at exactX
  · have exactY := (blendedFlow (1 - profile 0)).eq_evolve_of_derivative_on stopNonneg contY
      (fun t ht ↦ by simpa only [localVelocity, plane (Ioo_subset_Icc_self ht), zero_div]
        using (ode t ht).2.1)
    change EqOn y ((blendedFlow (1 - profile 0)).evolve 0) (Icc 0 stop)
    rwa [startY] at exactY

/-- Elapsed time indexed by the axial coordinate on the continued trajectory. -/
def clockAt (p x : ℝ) : ℝ := affineClock (blendedFlow p) x

theorem clockAt_eq {p : ℝ} (hp : p ∈ Icc 0 1) (x : ℝ) :
    clockAt p x =
      Real.log (1 + (blendedFlow p).slope * x / (blendedFlow p).intercept) / (blendedFlow p).slope := by
  rw [clockAt, affineClock, if_neg (blendedFlow_pos hp).2.ne']

theorem lateral_eq {p : ℝ} (hp : p ∈ Icc 0 1) (t : ℝ) :
    lateral p t = (blendedFlow (1 - p)).intercept *
      ((Real.exp ((blendedFlow (1 - p)).slope * t) - 1) / (blendedFlow (1 - p)).slope) := by
  simp [lateral, AffineFlow.evolve, AffineFlow.rate,
    if_neg (blendedFlow_pos (complement_mem hp)).2.ne']

theorem axial_clockAt {p x : ℝ} (hp : p ∈ Icc 0 1) (hx : 0 ≤ x) :
    axial p (clockAt p x) = x := by
  rcases hx.eq_or_lt with zero | pos
  · rw [← zero, clockAt_eq hp]
    simp
  · exact evolve_affineClock (blendedFlow_pos hp).1 (blendedFlow_pos hp).2 pos

def finishTime (p : ℝ) : ℝ := clockAt p routedProblem.xf

def finishLateral (p : ℝ) : ℝ := lateral p (finishTime p)

private theorem finish_pos : 0 < routedProblem.xf := by norm_num [routedProblem, Jets.problem]

theorem finishTime_pos {p : ℝ} (hp : p ∈ Icc 0 1) : 0 < finishTime p :=
  affineClock_pos (blendedFlow_pos hp).1 (blendedFlow_pos hp).2 finish_pos

theorem axial_at_finish {p : ℝ} (hp : p ∈ Icc 0 1) :
    axial p (finishTime p) = routedProblem.xf :=
  axial_clockAt hp finish_pos.le

theorem axial_firstContact {p : ℝ} (hp : p ∈ Icc 0 1) :
    (blendedFlow p).FirstContact 0 routedProblem.xf true (finishTime p) := by
  have duration := finishTime_pos hp
  refine ⟨duration.le, (AffineFlow.error_eq_zero_iff _ _ _ _ _).2 (axial_at_finish hp),
    fun h ↦ (duration.ne' h).elim, ?_⟩
  intro t ht
  change axial p t - routedProblem.xf < 0
  rw [← axial_at_finish hp]
  exact sub_neg.mpr ((evolve_strictMono (blendedFlow_pos hp).1) ht.2)

/-- The continued classical trajectory also has the exact relaxed trace
representation, with no hold imposed before the continued contact. -/
def continuedTrace (p : ℝ) (hp : p ∈ Icc 0 1) : Trace RoutedGlobal.field where
  stop := finishTime p
  x := axial p
  y := lateral p
  z := fun _ ↦ 0
  weight := fun _ ↦ 1 - p
  stop_nonneg := (finishTime_pos hp).le
  acX := ac_evolve _ _ _ _
  acY := ac_evolve _ _ _ _
  acZ := (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  measurableWeight := measurable_const
  dynamics := Filter.Eventually.of_forall fun t ↦ by
    rw [RoutedGlobal.field_eq]
    refine ⟨complement_mem hp, ?_, ?_, by simpa using hasDerivAt_const t (0 : ℝ)⟩
    · unfold axial
      simpa only [blendedFlow_rate, Jets.field, mix_complement] using
        (blendedFlow p).hasDerivAt_evolve_rate 0 t
    · unfold lateral
      simpa only [blendedFlow_rate, Jets.field] using
        (blendedFlow (1 - p)).hasDerivAt_evolve_rate 0 t

theorem axial_slab {p t : ℝ} (hp : p ∈ Icc 0 1) (ht : t ∈ Icc 0 (finishTime p)) :
    axial p t ∈ Icc 0 routedProblem.xf := by
  have step := (evolve_strictMono (blendedFlow_pos hp).1).monotone
  exact ⟨axial_zero p ▸ step ht.1, axial_at_finish hp ▸ step ht.2⟩

private theorem routed_wedge (path : Trace RoutedGlobal.field)
    (startX : path.x 0 = 0) (startY : path.y 0 = 0)
    (slab : ∀ t ∈ Icc 0 path.stop, path.x t ≤ 1 / 8) :
    ∀ t ∈ Icc 0 path.stop, 0 ≤ path.y t ∧ path.y t ≤ 2 * path.x t := by
  revert path
  rw [RoutedGlobal.field_eq]
  exact Jets.lateral_wedge routed_ordered (by norm_num [routedJets])

/-- The entire continued trajectory lies on the core rectangle through first
contact, so any cutoff equal to one on its neighborhood gives this same ODE. -/
theorem core_clearance {p t : ℝ} (hp : p ∈ Icc 0 1) (ht : t ∈ Icc 0 (finishTime p)) :
    axial p t ∈ Icc 0 routedProblem.xf ∧ lateral p t ∈ Icc 0 routedProblem.gateHi := by
  have wedge := routed_wedge (continuedTrace p hp) (axial_zero p) (lateral_zero p)
    (fun _ h ↦ (axial_slab hp h).2) t ht
  exact ⟨axial_slab hp ht, wedge.1,
    wedge.2.trans (mul_le_mul_of_nonneg_left (axial_slab hp ht).2 (by norm_num))⟩

/-- For a timely contact the continued trace also satisfies the existing guarded
first-finish predicate with the original hold. -/
theorem continuedTrace_firstFinish {p : ℝ} (hp : p ∈ Icc 0 1)
    (hold : finishTime p ≤ routedProblem.hold) : (continuedTrace p hp).FirstFinish routedProblem where
  startX := axial_zero p
  startY := lateral_zero p
  startZ := rfl
  finishX := axial_at_finish hp
  earlier := fun t ht ↦ sub_neg.mp ((axial_firstContact hp).before_target t ht)
  clearance := RoutedGlobal.lateral_clearance (continuedTrace p hp) (axial_zero p) (lateral_zero p)
    (fun _ ht ↦ (axial_slab hp ht).2)
  hold := hold

private theorem mix_strictAnti {a b : ℝ} (order : a < b) :
    StrictAnti (fun p ↦ mix p a b) := by
  intro p q hpq
  apply sub_pos.mp
  calc
    0 < (q - p) * (b - a) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr order)
    _ = mix p a b - mix q a b := by unfold mix; ring

/-- The existing exact affine solutions are ordered at every positive time.
Both the initial rate and exponential growth factor are ordered. -/
private theorem axial_strictAnti {p q t : ℝ} (hp : p ∈ Icc 0 1) (pq : p < q) (ht : 0 < t) :
    axial q t < axial p t := by
  let gap := fun s ↦ axial p s - axial q s
  have intercepts : (blendedFlow q).intercept < (blendedFlow p).intercept :=
    mix_strictAnti routed_ordered.interceptLt pq
  have slopes : (blendedFlow q).slope < (blendedFlow p).slope :=
    mix_strictAnti routed_ordered.slopeLt pq
  have cont : Continuous gap :=
    ((blendedFlow p).continuous_evolve 0).sub ((blendedFlow q).continuous_evolve 0)
  have derivative (s : ℝ) : HasDerivAt gap
      ((blendedFlow p).intercept * Real.exp ((blendedFlow p).slope * s) -
        (blendedFlow q).intercept * Real.exp ((blendedFlow q).slope * s)) s := by
    simpa only [gap, axial, Pi.sub_def, AffineFlow.rate, mul_zero, add_zero] using
      ((blendedFlow p).hasDerivAt_evolve 0 s).sub ((blendedFlow q).hasDerivAt_evolve 0 s)
  have increasing := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) cont.continuousOn
    (fun s inside ↦ by
      rw [interior_Ici] at inside
      rw [(derivative s).deriv]
      have exponential := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right slopes.le inside.le)
      exact sub_pos.mpr ((mul_lt_mul_of_pos_right intercepts (Real.exp_pos _)).trans_le
        (mul_le_mul_of_nonneg_left exponential (blendedFlow_pos hp).1.le)))
  have positive := increasing (show 0 ∈ Ici (0 : ℝ) by simp) ht.le ht
  simpa only [gap, axial_zero, sub_zero, sub_pos] using positive

/-- Increasing the upper-cell weight strictly delays the first axial finish. -/
theorem finishTime_strictMono : StrictMonoOn finishTime (Icc 0 1) := by
  intro p hp q hq pq
  have before : axial q (finishTime p) < axial q (finishTime q) := by
    rw [axial_at_finish hq, ← axial_at_finish hp]
    exact axial_strictAnti hp pq (finishTime_pos hp)
  exact (evolve_strictMono (blendedFlow_pos hq).1).lt_iff_lt.mp before

/-- Increasing the upper-cell weight increases lateral progress at a fixed
positive time and also allows more time before first axial contact. -/
theorem finishLateral_strictMono : StrictMonoOn finishLateral (Icc 0 1) := by
  intro p hp q hq pq
  have rateOrder : 1 - q < 1 - p := sub_lt_sub_left pq 1
  calc
    finishLateral p = axial (1 - p) (finishTime p) := rfl
    _ < axial (1 - q) (finishTime p) :=
      axial_strictAnti (complement_mem hq) rateOrder (finishTime_pos hp)
    _ < axial (1 - q) (finishTime q) :=
      (evolve_strictMono (blendedFlow_pos (complement_mem hq)).1)
        (finishTime_strictMono hp hq pq)
    _ = finishLateral q := rfl

private theorem rate_upper {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 routedProblem.gateHi) :
    (blendedFlow p).rate q ≤ routedJets.lowerAxial.rate routedProblem.gateHi := by
  rw [blendedFlow_rate]
  calc
    _ ≤ routedJets.lowerAxial.rate q := by
      simpa only [max_eq_right (Jets.upper_rate_lt_lower routed_ordered hq.1).le] using
        (mix_le_max hp (a := routedJets.upperAxial.rate q) (b := routedJets.lowerAxial.rate q))
    _ ≤ _ := by
      unfold AffineFlow.rate
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hq.2 (routed_ordered.slopePos.trans routed_ordered.slopeLt).le)

/-- The finish stays strictly below the upper gate. The exact rate gap also
makes the core rectangle bound strict at its upper lateral edge. -/
theorem finishLateral_lt_gateHi {p : ℝ} (hp : p ∈ Icc 0 1) :
    finishLateral p < routedProblem.gateHi := by
  have rateGap : routedJets.lowerAxial.rate routedProblem.gateHi <
      2 * routedJets.upperAxial.intercept := by
    norm_num [routedProblem, Jets.problem, routedJets, AffineFlow.rate]
  let height := fun s ↦ 2 * axial p s - lateral p s
  have cont : Continuous height :=
    (continuous_const.mul ((blendedFlow p).continuous_evolve 0)).sub
      ((blendedFlow (1 - p)).continuous_evolve 0)
  have derivative (s : ℝ) : HasDerivAt height
      (2 * (blendedFlow p).rate (axial p s) -
        (blendedFlow (1 - p)).rate (lateral p s)) s :=
    (((blendedFlow p).hasDerivAt_evolve_rate 0 s).const_mul 2).sub
      ((blendedFlow (1 - p)).hasDerivAt_evolve_rate 0 s)
  have rises := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (finishTime p)) cont.continuousOn
    (fun s inside ↦ by
      rw [interior_Icc] at inside
      rw [(derivative s).deriv]
      have clearance := core_clearance hp (Ioo_subset_Icc_self inside)
      have upper := rate_upper (complement_mem hp) clearance.2
      have lower := mul_le_mul_of_nonneg_left (rate_lower hp clearance.1.1) (by norm_num : 0 ≤ (2 : ℝ))
      exact sub_pos.mpr (upper.trans_lt (rateGap.trans_le lower)))
  have positive := rises ⟨le_rfl, (finishTime_pos hp).le⟩ ⟨(finishTime_pos hp).le, le_rfl⟩
    (finishTime_pos hp)
  change finishLateral p < 2 * routedProblem.xf
  simpa only [height, axial_zero, lateral_zero, mul_zero, sub_zero, axial_at_finish hp,
    sub_pos, finishLateral] using positive

@[simp] theorem finishTime_half : finishTime (1 / 2) = routedProblem.deadline := by
  rw [finishTime, clockAt, blendedFlow_half]
  rfl

@[simp] theorem finishLateral_half : finishLateral (1 / 2) = routedProblem.gateLo := by
  have complement : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have contact := axial_at_finish (p := 1 / 2) (by norm_num)
  change finishLateral (1 / 2) = routedProblem.xf
  simpa only [axial, finishLateral, lateral, complement] using contact

inductive Label where
  | deadline | low | hit | high
  deriving DecidableEq

/-- Score a continued finish. A strictly earlier deadline takes priority.
The deadline and both endpoints of the lateral gate are inclusive. -/
def classify (deadline gateLo gateHi time y : ℝ) : Label :=
  if deadline < time then .deadline
  else if y < gateLo then .low
  else if gateHi < y then .high
  else .hit

theorem classify_eq_hit_iff {deadline gateLo gateHi time y : ℝ} :
    classify deadline gateLo gateHi time y = .hit ↔ time ≤ deadline ∧ y ∈ Icc gateLo gateHi := by
  unfold classify
  split_ifs <;> simp_all [not_lt, not_le]

def referenceLabel (p : ℝ) : Label :=
  classify routedProblem.deadline routedProblem.gateLo routedProblem.gateHi
    (finishTime p) (finishLateral p)

theorem referenceLabel_of_lt_half {p : ℝ} (hp : p ∈ Icc 0 1) (h : p < 1 / 2) :
    referenceLabel p = .low := by
  have clock := finishTime_strictMono hp (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) h
  have gate := finishLateral_strictMono hp (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) h
  rw [finishTime_half] at clock
  rw [finishLateral_half] at gate
  simp [referenceLabel, classify, clock.not_gt, gate]

@[simp] theorem referenceLabel_half : referenceLabel (1 / 2) = .hit := by
  apply classify_eq_hit_iff.mpr
  have gate : routedProblem.gateLo ≤ routedProblem.gateHi := by norm_num [routedProblem, Jets.problem]
  rw [finishTime_half, finishLateral_half]
  exact ⟨le_rfl, le_rfl, gate⟩

theorem referenceLabel_of_half_lt {p : ℝ} (hp : p ∈ Icc 0 1) (h : 1 / 2 < p) :
    referenceLabel p = .deadline := by
  have clock := finishTime_strictMono (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) hp h
  rw [finishTime_half] at clock
  simp [referenceLabel, classify, clock]

theorem continuedTrace_hits_iff_referenceLabel {p : ℝ} (hp : p ∈ Icc 0 1) :
    (continuedTrace p hp).Hits routedProblem ↔ referenceLabel p = .hit := by
  rw [referenceLabel, classify_eq_hit_iff]
  constructor
  · exact fun h ↦ ⟨h.byDeadline, h.inGate⟩
  · rintro ⟨clock, gate⟩
    exact ⟨continuedTrace_firstFinish hp clock, clock, gate⟩

def strictDeadline : ℝ := (finishTime (1 / 2) + finishTime (3 / 4)) / 2

def strictGateLo : ℝ := (finishLateral (1 / 4) + routedProblem.gateLo) / 2

def strictLabel (p : ℝ) : Label :=
  classify strictDeadline strictGateLo routedProblem.gateHi (finishTime p) (finishLateral p)

/-- At the fixed strict control, the three decisions all have positive
margins in the comparisons used to score their finishes. -/
theorem strict_control :
    (strictLabel (1 / 4) = .low ∧
      finishTime (1 / 4) < strictDeadline ∧ finishLateral (1 / 4) < strictGateLo) ∧
    (strictLabel (1 / 2) = .hit ∧ finishTime (1 / 2) < strictDeadline ∧
      strictGateLo < finishLateral (1 / 2) ∧ finishLateral (1 / 2) < routedProblem.gateHi) ∧
    (strictLabel (3 / 4) = .deadline ∧ strictDeadline < finishTime (3 / 4)) := by
  have quarter : (1 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
  have half : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have threeQuarters : (3 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
  have clock₁ := finishTime_strictMono quarter half (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have clock₂ := finishTime_strictMono half threeQuarters (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have lateral₁ := finishLateral_strictMono quarter half (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  rw [finishLateral_half] at lateral₁
  have earlyQuarter : finishTime (1 / 4) < strictDeadline := by unfold strictDeadline; linarith
  have earlyHalf : finishTime (1 / 2) < strictDeadline := by unfold strictDeadline; linarith
  have late : strictDeadline < finishTime (3 / 4) := by unfold strictDeadline; linarith
  have low : finishLateral (1 / 4) < strictGateLo := by unfold strictGateLo; linarith
  have above : strictGateLo < finishLateral (1 / 2) := by
    rw [finishLateral_half]
    unfold strictGateLo
    linarith
  have below := finishLateral_lt_gateHi half
  refine ⟨⟨?_, earlyQuarter, low⟩, ⟨?_, earlyHalf, above, below⟩, ⟨?_, late⟩⟩
  · rw [strictLabel, classify, if_neg earlyQuarter.not_gt, if_pos low]
  · exact classify_eq_hit_iff.mpr ⟨earlyHalf.le, above.le, below.le⟩
  · simp [strictLabel, classify, late]

/-- The continued (lateral, normal, elapsed time) path on the common axial
interval. Each clock value comes from inverting the same axial flow. -/
def axialPath (p x : ℝ) : ℝ × ℝ × ℝ :=
  (lateral p (clockAt p x), 0, clockAt p x)

theorem clockAt_mem_Icc {p x : ℝ} (hp : p ∈ Icc 0 1) (hx : x ∈ Icc 0 routedProblem.xf) :
    clockAt p x ∈ Icc 0 (finishTime p) := by
  have increasing := evolve_strictMono (blendedFlow_pos hp).1
  constructor
  · apply increasing.le_iff_le.mp
    change axial p 0 ≤ axial p (clockAt p x)
    rw [axial_zero, axial_clockAt hp hx.1]
    exact hx.1
  · apply increasing.le_iff_le.mp
    change axial p (clockAt p x) ≤ axial p (finishTime p)
    rw [axial_clockAt hp hx.1, axial_at_finish hp]
    exact hx.2

private theorem continuous_intercept : Continuous (fun p ↦ (blendedFlow p).intercept) := by
  simp only [blendedFlow, mix]
  fun_prop

private theorem continuous_slope : Continuous (fun p ↦ (blendedFlow p).slope) := by
  simp only [blendedFlow, mix]
  fun_prop

private theorem continuousOn_clock :
    ContinuousOn (fun q : ℝ × ℝ ↦ clockAt q.1 q.2)
      (Icc 0 1 ×ˢ Icc 0 routedProblem.xf) := by
  let slab : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 routedProblem.xf
  have intercept : Continuous (fun q : ℝ × ℝ ↦ (blendedFlow q.1).intercept) :=
    continuous_intercept.comp continuous_fst
  have slope : Continuous (fun q : ℝ × ℝ ↦ (blendedFlow q.1).slope) :=
    continuous_slope.comp continuous_fst
  have argument : ContinuousOn
      (fun q : ℝ × ℝ ↦ 1 + (blendedFlow q.1).slope * q.2 / (blendedFlow q.1).intercept)
      slab := continuousOn_const.add
    ((slope.mul continuous_snd).continuousOn.div intercept.continuousOn
      (fun _ hq ↦ (blendedFlow_pos hq.1).1.ne'))
  have log := argument.log (fun q hq ↦ (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg (blendedFlow_pos hq.1).2.le hq.2.1)
      (blendedFlow_pos hq.1).1.le)).ne')
  exact (log.div slope.continuousOn (fun _ hq ↦ (blendedFlow_pos hq.1).2.ne')).congr
    (fun q hq ↦ clockAt_eq hq.1 q.2)

private theorem continuousOn_axialPath :
    ContinuousOn (fun q : ℝ × ℝ ↦ axialPath q.1 q.2)
      (Icc 0 1 ×ˢ Icc 0 routedProblem.xf) := by
  let slab : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 routedProblem.xf
  have complement : Continuous (fun q : ℝ × ℝ ↦ (1 : ℝ) - q.1) :=
    continuous_const.sub continuous_fst
  have intercept := (continuous_intercept.comp complement).continuousOn (s := slab)
  have slope := (continuous_slope.comp complement).continuousOn (s := slab)
  have exponential := Real.continuous_exp.comp_continuousOn (slope.mul continuousOn_clock)
  have continuedLateral : ContinuousOn (fun q : ℝ × ℝ ↦ lateral q.1 (clockAt q.1 q.2))
      (Icc 0 1 ×ˢ Icc 0 routedProblem.xf) :=
    (intercept.mul ((exponential.sub continuousOn_const).div slope
      (fun _ hq ↦ (blendedFlow_pos (complement_mem hq.1)).2.ne'))).congr
        (fun q hq ↦ lateral_eq hq.1 (clockAt q.1 q.2))
  exact continuedLateral.prodMk (continuousOn_const.prodMk continuousOn_clock)

/-- Convergent center weights imply uniform convergence of the full continued
path through the same axial finish, with the common positive rate bound. -/
theorem axialPath_tendstoUniformlyOn {ι : Type*} {filter : Filter ι} {weights : ι → ℝ}
    {p : ℝ} (hp : p ∈ Icc 0 1) (converges : Tendsto weights filter (𝓝[Icc 0 1] p)) :
    TendstoUniformlyOn (fun i ↦ axialPath (weights i)) (axialPath p) filter
      (Icc 0 routedProblem.xf) := by
  have compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 routedProblem.xf) := isCompact_Icc.prod isCompact_Icc
  have uniform := compact.uniformContinuousOn_of_continuous continuousOn_axialPath
  have lead : TendstoUniformlyOn axialPath (axialPath p) (𝓝[Icc 0 1] p)
      (Icc 0 routedProblem.xf) := uniform.tendstoUniformlyOn hp
  intro u hu
  exact converges.eventually (lead u hu)

theorem nearHalf_referenceLabels {thickness : ℝ} (thin : thickness ∈ Ioo 0 (1 / 4)) :
    referenceLabel (1 / 2 - thickness) = .low ∧
      referenceLabel (1 / 2) = .hit ∧ referenceLabel (1 / 2 + thickness) = .deadline := by
  have below : (1 : ℝ) / 2 - thickness ∈ Icc 0 1 := ⟨by linarith [thin.2], by linarith [thin.1]⟩
  have above : (1 : ℝ) / 2 + thickness ∈ Icc 0 1 := ⟨by linarith [thin.1], by linarith [thin.2]⟩
  exact ⟨referenceLabel_of_lt_half below (by linarith [thin.1]), referenceLabel_half,
    referenceLabel_of_half_lt above (by linarith [thin.1])⟩

/-- The two one-sided profile families have the very same continued path
limit, despite their distinct reference labels at each small thickness. -/
theorem nearHalf_axialPath :
    TendstoUniformlyOn (fun e : ℝ ↦ axialPath (1 / 2 - e)) (axialPath (1 / 2))
      (𝓝[>] (0 : ℝ)) (Icc 0 routedProblem.xf) ∧
    TendstoUniformlyOn (fun e : ℝ ↦ axialPath (1 / 2 + e)) (axialPath (1 / 2))
      (𝓝[>] (0 : ℝ)) (Icc 0 routedProblem.xf) := by
  have half : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have thin : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  constructor
  · apply axialPath_tendstoUniformlyOn half
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun e : ℝ ↦ (1 : ℝ) / 2 - e) := continuous_const.sub continuous_id
      simpa only [sub_zero] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · exact thin.mono fun _ he ↦ ⟨by linarith [he.2], by linarith [he.1]⟩
  · apply axialPath_tendstoUniformlyOn half
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun e : ℝ ↦ (1 : ℝ) / 2 + e) := continuous_const.add continuous_id
      simpa only [add_zero] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · exact thin.mono fun _ he ↦ ⟨by linarith [he.1], by linarith [he.2]⟩

theorem nearHalf_finishPair :
    Tendsto (fun e : ℝ ↦ (finishTime (1 / 2 - e), finishLateral (1 / 2 - e)))
      (𝓝[>] (0 : ℝ)) (𝓝 (routedProblem.deadline, routedProblem.gateLo)) ∧
    Tendsto (fun e : ℝ ↦ (finishTime (1 / 2 + e), finishLateral (1 / 2 + e)))
      (𝓝[>] (0 : ℝ)) (𝓝 (routedProblem.deadline, routedProblem.gateLo)) := by
  have finishIn : routedProblem.xf ∈ Icc 0 routedProblem.xf := ⟨finish_pos.le, le_rfl⟩
  have below := nearHalf_axialPath.1.tendsto_at finishIn
  have above := nearHalf_axialPath.2.tendsto_at finishIn
  rw [← finishTime_half, ← finishLateral_half]
  exact ⟨below.snd_nhds.snd_nhds.prodMk_nhds below.fst_nhds,
    above.snd_nhds.snd_nhds.prodMk_nhds above.fst_nhds⟩

end
end Navier.SwappedFace.SmoothedFinish
