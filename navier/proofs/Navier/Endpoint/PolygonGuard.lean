import Navier.Semantics.PolygonTransport
import Navier.Endpoint.AffineGuard
import Navier.Endpoint.Trace

/-! Polygon slabs for one fixed stored-rate Ring. The family relation and exact
nodes are premises; this mathematical bound carries no source or installation custody. -/

namespace Navier.Endpoint

open Navier.Semantics Set
open scoped NNReal

noncomputable section

def Ring.polygonResidual (ring : Ring) (first last : State ring)
    (duration parameter : ℝ) : State ring :=
  PolygonTransport.residual (duration • ring.generator) first last parameter

def Ring.polygonCharge (ring : Ring) (first last : State ring) (duration : ℝ) : ℝ :=
  (AmountComparison.amount (ring.polygonResidual first last duration 0) +
    AmountComparison.amount (ring.polygonResidual first last duration 1)) / 2

def Ring.polygonPath (ring : Ring) (first last : State ring) (duration time : ℝ) : State ring :=
  PolygonTransport.path first last (time / duration)

theorem Ring.polygonCharge_nonnegative (ring : Ring) (first last : State ring) (duration : ℝ) :
    0 ≤ ring.polygonCharge first last duration := by
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by norm_num)

theorem Ring.polygonResidual_first (ring : Ring) (first last : State ring) (duration : ℝ) :
    ring.polygonResidual first last duration 0 = last - first - duration • ring.generator first := by
  simp [polygonResidual, PolygonTransport.residual, PolygonTransport.path_zero]

theorem Ring.polygonResidual_last (ring : Ring) (first last : State ring) (duration : ℝ) :
    ring.polygonResidual first last duration 1 = last - first - duration • ring.generator last := by
  simp [polygonResidual, PolygonTransport.residual, PolygonTransport.path_one]

theorem Ring.polygonPath_continuous (ring : Ring) (first last : State ring) (duration : ℝ) :
    Continuous (ring.polygonPath first last duration) := by
  exact (PolygonTransport.path_continuous first last).comp (continuous_id.div_const duration)

theorem Ring.polygonPath_start (ring : Ring) (first last : State ring) (duration : ℝ) :
    ring.polygonPath first last duration 0 = first := by
  simp [polygonPath, PolygonTransport.path_zero]

theorem Ring.polygonPath_finish (ring : Ring) (first last : State ring)
    {duration : ℝ} (positive : 0 < duration) :
    ring.polygonPath first last duration duration = last := by
  simp [polygonPath, ne_of_gt positive, PolygonTransport.path_one]

theorem Ring.polygon_trajectory_error (ring : Ring) (first last initial : State ring)
    (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited) :
    ∀ parameter ∈ Icc 0 1,
      distance (PolygonTransport.path first last parameter)
        (ring.endpoint (duration * parameter) initial) ≤
      (inherited : ℝ) + PolygonTransport.budget
        (AmountComparison.amount (ring.polygonResidual first last duration 0))
        (AmountComparison.amount (ring.polygonResidual first last duration 1)) parameter := by
  have referenceDerivative (parameter : ℝ) (i : Fin ring.cells) :
      HasDerivAt (fun value => ring.endpoint (duration * value) initial i)
        ((duration • ring.generator) (ring.endpoint (duration * parameter) initial) i) parameter := by
    simpa only [mul_one, smul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def, mul_comm] using
      (hasDerivAt_pi.mp (ring.endpoint_ode (duration * parameter) initial) i).comp parameter
        ((hasDerivAt_id parameter).const_mul duration)
  have bound := PolygonTransport.trajectory_error (duration • ring.generator)
    (PolygonTransport.metzler_smul ring.generator ring.generator_metzler positive.le)
    (PolygonTransport.mass_smul ring.generator ring.generator_mass duration)
    first last (reference := fun parameter => ring.endpoint (duration * parameter) initial)
    (initialError := inherited)
    (fun i => (continuous_iff_continuousAt.mpr fun parameter =>
      (referenceDerivative parameter i).continuousAt).continuousOn)
    (fun parameter _ i => (referenceDerivative parameter i).hasDerivWithinAt)
    (by simpa [ring.endpoint_zero, AmountComparison.amount, distance] using initialBound)
  simpa only [AmountComparison.amount, distance, polygonResidual, Pi.sub_apply] using bound

theorem Ring.polygon_trajectory_bound (ring : Ring) (first last initial : State ring)
    (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited) :
    ∀ parameter ∈ Icc 0 1,
      distance (PolygonTransport.path first last parameter)
        (ring.endpoint (duration * parameter) initial) ≤
      (inherited : ℝ) + ring.polygonCharge first last duration := by
  intro parameter within
  exact (ring.polygon_trajectory_error first last initial inherited positive initialBound
    parameter within).trans (add_le_add le_rfl (PolygonTransport.budget_le_terminal
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) within))

theorem Ring.polygon_physical_error (ring : Ring) (first last initial : State ring)
    (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited) :
    ∀ time ∈ Icc 0 duration,
      distance (ring.polygonPath first last duration time) (ring.endpoint time initial) ≤
      (inherited : ℝ) + PolygonTransport.budget
        (AmountComparison.amount (ring.polygonResidual first last duration 0))
        (AmountComparison.amount (ring.polygonResidual first last duration 1)) (time / duration) := by
  intro time within
  have parameter : time / duration ∈ Icc 0 1 :=
    ⟨div_nonneg within.1 positive.le, (div_le_one positive).mpr within.2⟩
  have bound := ring.polygon_trajectory_error first last initial inherited positive initialBound
    (time / duration) parameter
  have physical : duration * (time / duration) = time := by
    field_simp
  simpa only [polygonPath, physical] using bound

theorem Ring.polygon_physical_bound (ring : Ring) (first last initial : State ring)
    (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited) :
    ∀ time ∈ Icc 0 duration,
      distance (ring.polygonPath first last duration time) (ring.endpoint time initial) ≤
      (inherited : ℝ) + ring.polygonCharge first last duration := by
  intro time within
  have parameter : time / duration ∈ Icc 0 1 :=
    ⟨div_nonneg within.1 positive.le, (div_le_one positive).mpr within.2⟩
  have bound := ring.polygon_trajectory_bound first last initial inherited positive initialBound
    (time / duration) parameter
  have physical : duration * (time / duration) = time := by
    field_simp
  simpa only [polygonPath, physical] using bound

theorem Ring.polygon_endpoint_error (ring : Ring) (first last initial : State ring)
    (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited) :
    distance last (ring.endpoint duration initial) ≤
      (inherited : ℝ) + ring.polygonCharge first last duration := by
  simpa only [PolygonTransport.path_one, mul_one] using
    ring.polygon_trajectory_bound first last initial inherited positive initialBound 1
      ⟨by norm_num, le_rfl⟩

theorem Ring.polygon_family_bound (ring : Ring) (first last : State ring)
    (family : Set (State ring)) (inherited : ℝ≥0) {duration : ℝ} (positive : 0 < duration)
    (familyBound : ∀ initial ∈ family, distance first initial ≤ inherited) :
    ∀ initial ∈ family, ∀ time ∈ Icc 0 duration,
      distance (ring.polygonPath first last duration time) (ring.endpoint time initial) ≤
        (inherited : ℝ) + ring.polygonCharge first last duration := by
  intro initial member
  exact ring.polygon_physical_bound first last initial inherited positive (familyBound initial member)

theorem Ring.polygon_observation_upper (ring : Ring)
    (first last initial coefficients : State ring) (inherited cap : ℝ≥0)
    {duration : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap) :
    ∀ parameter ∈ Icc 0 1,
      affineObservation coefficients (ring.endpoint (duration * parameter) initial) ≤
      max (affineObservation coefficients first) (affineObservation coefficients last) +
        (cap : ℝ) * ((inherited : ℝ) + ring.polygonCharge first last duration) := by
  intro parameter within
  have tube := ring.polygon_trajectory_bound first last initial inherited positive initialBound
    parameter within
  have observed := (affineObservation_distance coefficients cap coefficientBound
    (PolygonTransport.path first last parameter)
    (ring.endpoint (duration * parameter) initial)).trans
    (mul_le_mul_of_nonneg_left tube cap.property)
  have lower := neg_le_abs (affineObservation coefficients (PolygonTransport.path first last parameter) -
    affineObservation coefficients (ring.endpoint (duration * parameter) initial))
  have maximum := affineObservation_path_le_max coefficients first (last - first) within
  change affineObservation coefficients (PolygonTransport.path first last parameter) ≤
    max (affineObservation coefficients first)
      (affineObservation coefficients (PolygonTransport.path first last 1)) at maximum
  rw [PolygonTransport.path_one] at maximum
  linarith

theorem Ring.polygon_observation_below (ring : Ring)
    (first last initial coefficients : State ring) (inherited cap : ℝ≥0)
    {duration threshold : ℝ} (positive : 0 < duration)
    (initialBound : distance first initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap)
    (separated : max (affineObservation coefficients first) (affineObservation coefficients last) +
      (cap : ℝ) * ((inherited : ℝ) + ring.polygonCharge first last duration) < threshold) :
    ∀ time ∈ Icc 0 duration, affineObservation coefficients (ring.endpoint time initial) < threshold := by
  intro time within
  have parameter : time / duration ∈ Icc 0 1 :=
    ⟨div_nonneg within.1 positive.le, (div_le_one positive).mpr within.2⟩
  have bound := (ring.polygon_observation_upper first last initial coefficients inherited cap positive
    initialBound coefficientBound (time / duration) parameter).trans_lt separated
  have physical : duration * (time / duration) = time := by
    field_simp
  simpa only [physical] using bound

theorem Ring.polygon_family_below (ring : Ring) (first last coefficients : State ring)
    (family : Set (State ring)) (inherited cap : ℝ≥0) {duration threshold : ℝ}
    (positive : 0 < duration)
    (familyBound : ∀ initial ∈ family, distance first initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap)
    (separated : max (affineObservation coefficients first) (affineObservation coefficients last) +
      (cap : ℝ) * ((inherited : ℝ) + ring.polygonCharge first last duration) < threshold) :
    ∀ initial ∈ family, ∀ time ∈ Icc 0 duration,
      affineObservation coefficients (ring.endpoint time initial) < threshold := by
  intro initial member
  exact ring.polygon_observation_below first last initial coefficients inherited cap positive
    (familyBound initial member) coefficientBound separated

/-- A zero-duration cut has one shared node and carries only the inherited radius. -/
theorem Ring.polygon_zero_duration (ring : Ring) (node initial : State ring) (inherited : ℝ≥0)
    (initialBound : distance node initial ≤ inherited) :
    ∀ parameter ∈ Icc 0 1,
      distance (PolygonTransport.path node node parameter) (ring.endpoint 0 initial) ≤ inherited := by
  intro parameter _
  simpa [PolygonTransport.path, AffineTransport.path, ring.endpoint_zero] using initialBound

theorem Ring.polygonCharge_zero_duration (ring : Ring) (node : State ring) :
    ring.polygonCharge node node 0 = 0 := by
  simp [polygonCharge, polygonResidual, PolygonTransport.residual, AmountComparison.amount]

/-- The endpoint-only Trace stores exact duration and the certified local charge.
Whole-slab continuity is supplied by polygonPath, not by Trace. -/
def Ring.polygonStep (ring : Ring) (first last : State ring) (duration : ℝ≥0)
    (positive : 0 < (duration : ℝ)) : Step first last where
  duration := duration
  radius := ⟨ring.polygonCharge first last duration,
    ring.polygonCharge_nonnegative first last duration⟩
  within := by
    change distance last (ring.endpoint duration first) ≤ ring.polygonCharge first last duration
    simpa only [NNReal.coe_zero, zero_add] using
      ring.polygon_endpoint_error first last first 0 positive (by simp [distance])

def Ring.polygonTwoPath (ring : Ring) (first middle last : State ring)
    (firstDuration lastDuration time : ℝ) : State ring :=
  if time ≤ firstDuration then ring.polygonPath first middle firstDuration time
  else ring.polygonPath middle last lastDuration (time - firstDuration)

theorem Ring.polygonTwoPath_continuous (ring : Ring) (first middle last : State ring)
    {firstDuration lastDuration : ℝ} (firstPositive : 0 < firstDuration) :
    Continuous (ring.polygonTwoPath first middle last firstDuration lastDuration) := by
  unfold polygonTwoPath
  refine (ring.polygonPath_continuous first middle firstDuration).if_le
    ((ring.polygonPath_continuous middle last lastDuration).comp
      (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
  intro time same
  change time = firstDuration at same
  subst time
  rw [ring.polygonPath_finish first middle firstPositive, sub_self, ring.polygonPath_start]

theorem Ring.polygonTwoPath_start (ring : Ring) (first middle last : State ring)
    {firstDuration lastDuration : ℝ} (firstNonnegative : 0 ≤ firstDuration) :
    ring.polygonTwoPath first middle last firstDuration lastDuration 0 = first := by
  rw [polygonTwoPath, if_pos firstNonnegative, ring.polygonPath_start]

theorem Ring.polygonTwoPath_finish (ring : Ring) (first middle last : State ring)
    {firstDuration lastDuration : ℝ} (lastPositive : 0 < lastDuration) :
    ring.polygonTwoPath first middle last firstDuration lastDuration
      (firstDuration + lastDuration) = last := by
  have beyond : ¬firstDuration + lastDuration ≤ firstDuration := by linarith
  have localTime : firstDuration + lastDuration - firstDuration = lastDuration := by ring
  rw [polygonTwoPath, if_neg beyond, localTime, ring.polygonPath_finish middle last lastPositive]

/-- Two continuous slabs share their middle node and use the exact sum of durations. -/
theorem Ring.polygon_two_slab_bound (ring : Ring) (first middle last initial : State ring)
    (inherited : ℝ≥0) {firstDuration lastDuration : ℝ}
    (firstPositive : 0 < firstDuration) (lastPositive : 0 < lastDuration)
    (initialBound : distance first initial ≤ inherited) :
    ∀ time ∈ Icc 0 (firstDuration + lastDuration),
      distance (ring.polygonTwoPath first middle last firstDuration lastDuration time)
        (ring.endpoint time initial) ≤
      (inherited : ℝ) + ring.polygonCharge first middle firstDuration +
        ring.polygonCharge middle last lastDuration := by
  let middleRadius : ℝ≥0 :=
    ⟨(inherited : ℝ) + ring.polygonCharge first middle firstDuration,
      add_nonneg inherited.property (ring.polygonCharge_nonnegative first middle firstDuration)⟩
  have middleBound : distance middle (ring.endpoint firstDuration initial) ≤ middleRadius :=
    ring.polygon_endpoint_error first middle initial inherited firstPositive initialBound
  intro time within
  by_cases firstSlab : time ≤ firstDuration
  · have bound := ring.polygon_physical_bound first middle initial inherited firstPositive
      initialBound time ⟨within.1, firstSlab⟩
    rw [polygonTwoPath, if_pos firstSlab]
    exact bound.trans (le_add_of_nonneg_right
      (ring.polygonCharge_nonnegative middle last lastDuration))
  · have lastTime : time - firstDuration ∈ Icc 0 lastDuration :=
      ⟨by linarith [(not_le.mp firstSlab).le], by linarith [within.2]⟩
    have bound := ring.polygon_physical_bound middle last (ring.endpoint firstDuration initial)
      middleRadius lastPositive middleBound (time - firstDuration) lastTime
    rw [← ring.endpoint_add] at bound
    have sumTime : firstDuration + (time - firstDuration) = time := by ring
    rw [sumTime] at bound
    rw [polygonTwoPath, if_neg firstSlab]
    exact bound

/-- Positive slabs share their endpoint with the next slab by construction.
The empty chain is a constant zero-duration cut with the same two endpoints. -/
inductive PolygonChain (ring : Ring) : State ring → State ring → Type where
  | nil (node : State ring) : PolygonChain ring node node
  | cons {first middle last : State ring} (duration : ℝ≥0)
      (positive : 0 < (duration : ℝ)) (rest : PolygonChain ring middle last) :
      PolygonChain ring first last

def PolygonChain.slabCharge (ring : Ring) (first last : State ring) (duration : ℝ≥0) : ℝ≥0 :=
  .mk (ring.polygonCharge first last duration) (ring.polygonCharge_nonnegative first last duration)

def PolygonChain.length {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → Nat
  | .nil _ => 0
  | .cons _ _ rest => rest.length + 1

def PolygonChain.elapsed {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → ℝ≥0
  | .nil _ => 0
  | .cons duration _ rest => duration + rest.elapsed

def PolygonChain.charge {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → ℝ≥0
  | .nil _ => 0
  | @cons _ first middle _ duration _ rest =>
      slabCharge ring first middle duration + rest.charge

def PolygonChain.path {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → ℝ → State ring
  | .nil node, _ => node
  | @cons _ first middle _ duration _ rest, time =>
      if time ≤ duration then ring.polygonPath first middle duration time
      else rest.path (time - duration)

/-- The prefix charge includes the local charge of the slab covering this time.
An exact join belongs to the slab on its left, so its terminal point is covered. -/
def PolygonChain.activeCharge {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → ℝ → ℝ≥0
  | .nil _, _ => 0
  | @cons _ first middle _ duration _ rest, time =>
      if time ≤ duration then slabCharge ring first middle duration
      else slabCharge ring first middle duration + rest.activeCharge (time - duration)

def PolygonChain.toTrace {ring : Ring} {first last : State ring} :
    PolygonChain ring first last → Trace ring first last
  | .nil node => .nil node
  | @cons _ first middle _ duration positive rest =>
      .cons (ring.polygonStep first middle duration positive) rest.toTrace

theorem PolygonChain.trace_elapsed {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : chain.toTrace.elapsed = chain.elapsed := by
  induction chain with
  | nil => rfl
  | cons duration positive rest ih => simp [toTrace, Trace.elapsed, elapsed, Ring.polygonStep, ih]

theorem PolygonChain.trace_charge {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : chain.toTrace.radius = chain.charge := by
  induction chain with
  | nil => rfl
  | cons duration positive rest ih =>
      simp [toTrace, Trace.radius, charge, slabCharge, Ring.polygonStep, ih]
      rfl

theorem PolygonChain.elapsed_positive_iff {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : 0 < (chain.elapsed : ℝ) ↔ 0 < chain.length := by
  cases chain with
  | nil => simp [elapsed, length]
  | cons duration positive rest =>
      have total : 0 < (duration : ℝ) + (rest.elapsed : ℝ) := by
        exact lt_of_lt_of_le positive (le_add_of_nonneg_right (NNReal.coe_nonneg rest.elapsed))
      simp [elapsed, length, total]

theorem PolygonChain.covered_split {ring : Ring} {first middle last : State ring}
    (duration : ℝ≥0) (positive : 0 < (duration : ℝ)) (rest : PolygonChain ring middle last)
    {time : ℝ} :
    time ∈ Icc 0 ((PolygonChain.cons duration positive rest : PolygonChain ring first last).elapsed : ℝ) ↔
      time ∈ Icc 0 (duration : ℝ) ∨
        ((duration : ℝ) < time ∧ time - duration ∈ Icc 0 (rest.elapsed : ℝ)) := by
  simp only [elapsed, NNReal.coe_add, mem_Icc]
  constructor
  · rintro ⟨nonnegative, beforeEnd⟩
    by_cases beforeJoin : time ≤ duration
    · exact Or.inl ⟨nonnegative, beforeJoin⟩
    · right
      exact ⟨not_le.mp beforeJoin, by constructor <;> linarith⟩
  · rintro (⟨nonnegative, beforeJoin⟩ | ⟨afterJoin, nonnegative, beforeEnd⟩)
    · exact ⟨nonnegative, by linarith [(NNReal.coe_nonneg rest.elapsed)]⟩
    · constructor <;> linarith [(NNReal.coe_nonneg duration)]

theorem PolygonChain.path_start {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : chain.path 0 = first := by
  cases chain with
  | nil => rfl
  | cons duration positive rest =>
      rw [path, if_pos (NNReal.coe_nonneg duration), ring.polygonPath_start]

theorem PolygonChain.path_join {ring : Ring} {first middle last : State ring}
    (duration : ℝ≥0) (positive : 0 < (duration : ℝ)) (rest : PolygonChain ring middle last) :
    (PolygonChain.cons duration positive rest : PolygonChain ring first last).path duration = middle := by
  rw [path, if_pos le_rfl, ring.polygonPath_finish first middle positive]

theorem PolygonChain.path_shift {ring : Ring} {first middle last : State ring}
    (duration : ℝ≥0) (positive : 0 < (duration : ℝ)) (rest : PolygonChain ring middle last)
    {time : ℝ} (nonnegative : 0 ≤ time) :
    (PolygonChain.cons duration positive rest : PolygonChain ring first last).path
      ((duration : ℝ) + time) = rest.path time := by
  by_cases zero : time = 0
  · rw [zero, add_zero, path_join, rest.path_start]
  · have timePositive : 0 < time := lt_of_le_of_ne nonnegative (Ne.symm zero)
    have afterJoin : ¬(duration : ℝ) + time ≤ duration :=
      not_le.mpr (lt_add_of_pos_right _ timePositive)
    have shift : (duration : ℝ) + time - duration = time := by ring
    rw [path, if_neg afterJoin, shift]

theorem PolygonChain.path_finish {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : chain.path chain.elapsed = last := by
  induction chain with
  | nil => rfl
  | cons duration positive rest ih =>
      rw [elapsed, NNReal.coe_add, path_shift duration positive rest (NNReal.coe_nonneg rest.elapsed), ih]

theorem PolygonChain.continuous_path {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) : Continuous chain.path := by
  induction chain with
  | nil => exact continuous_const
  | @cons first middle last duration positive rest ih =>
      change Continuous fun time => if time ≤ (duration : ℝ) then
        ring.polygonPath first middle duration time else rest.path (time - duration)
      refine (ring.polygonPath_continuous first middle duration).if_le
        (ih.comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
      intro time same
      change time = (duration : ℝ) at same
      rw [same, sub_self, ring.polygonPath_finish first middle positive, rest.path_start]

theorem PolygonChain.activeCharge_le_charge {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (time : ℝ) : chain.activeCharge time ≤ chain.charge := by
  induction chain generalizing time with
  | nil => exact le_rfl
  | cons duration positive rest ih =>
      rw [activeCharge, charge]
      split
      · exact le_add_of_nonneg_right zero_le
      · exact add_le_add le_rfl (ih _)

theorem PolygonChain.trajectory_bound {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (initial : State ring) (inherited : ℝ≥0)
    (initialBound : distance first initial ≤ inherited) :
    ∀ time ∈ Icc 0 (chain.elapsed : ℝ),
      distance (chain.path time) (ring.endpoint time initial) ≤
        ((inherited + chain.activeCharge time : ℝ≥0) : ℝ) := by
  induction chain generalizing initial inherited with
  | nil node =>
      intro time within
      have zero : time = 0 := le_antisymm within.2 within.1
      simpa [zero, path, activeCharge, ring.endpoint_zero] using initialBound
  | @cons first middle last duration positive rest ih =>
      have middleBound : distance middle (ring.endpoint duration initial) ≤
          ((inherited + slabCharge ring first middle duration : ℝ≥0) : ℝ) := by
        simpa only [NNReal.coe_add, slabCharge, NNReal.coe_mk] using
          ring.polygon_endpoint_error first middle initial inherited positive initialBound
      intro time within
      rcases (covered_split duration positive rest).mp within with beforeJoin | ⟨afterJoin, remaining⟩
      · rw [path, if_pos beforeJoin.2, activeCharge, if_pos beforeJoin.2]
        simpa only [NNReal.coe_add, slabCharge, NNReal.coe_mk] using
          ring.polygon_physical_bound first middle initial inherited positive initialBound time beforeJoin
      · have notBefore : ¬time ≤ (duration : ℝ) := not_le.mpr afterJoin
        have bound := ih (ring.endpoint duration initial)
          (inherited + slabCharge ring first middle duration) middleBound (time - duration) remaining
        rw [← ring.endpoint_add] at bound
        have sumTime : (duration : ℝ) + (time - duration) = time := by ring
        rw [sumTime] at bound
        rw [path, if_neg notBefore, activeCharge, if_neg notBefore]
        simpa only [add_assoc] using bound

theorem PolygonChain.uniform_bound {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (initial : State ring) (inherited : ℝ≥0)
    (initialBound : distance first initial ≤ inherited) :
    ∀ time ∈ Icc 0 (chain.elapsed : ℝ),
      distance (chain.path time) (ring.endpoint time initial) ≤
        ((inherited + chain.charge : ℝ≥0) : ℝ) := by
  intro time within
  exact (chain.trajectory_bound initial inherited initialBound time within).trans
    (by exact_mod_cast add_le_add (le_refl inherited) (chain.activeCharge_le_charge time))

theorem PolygonChain.endpoint_bound {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (initial : State ring) (inherited : ℝ≥0)
    (initialBound : distance first initial ≤ inherited) :
    distance last (ring.endpoint chain.elapsed initial) ≤ ((inherited + chain.charge : ℝ≥0) : ℝ) := by
  simpa only [chain.trace_elapsed, chain.trace_charge, NNReal.coe_add] using
    chain.toTrace.propagates initial inherited initialBound

/-- Each slab uses its own inherited prefix radius. The empty chain has no slab;
whole-interval guard theorems require a nonempty chain. -/
def PolygonChain.Guarded {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (coefficients : State ring)
    (cap inherited : ℝ≥0) (threshold : ℝ) : Prop :=
  match chain with
  | .nil _ => True
  | @cons _ first middle _ duration _ rest =>
      max (affineObservation coefficients first) (affineObservation coefficients middle) +
        (cap : ℝ) * ((inherited + slabCharge ring first middle duration : ℝ≥0) : ℝ) < threshold ∧
      rest.Guarded coefficients cap (inherited + slabCharge ring first middle duration) threshold

theorem PolygonChain.observation_below {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (nonempty : 0 < chain.length)
    (initial coefficients : State ring) (inherited cap : ℝ≥0) (threshold : ℝ)
    (initialBound : distance first initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap)
    (guarded : chain.Guarded coefficients cap inherited threshold) :
    ∀ time ∈ Icc 0 (chain.elapsed : ℝ), affineObservation coefficients (ring.endpoint time initial) < threshold := by
  induction chain generalizing initial inherited with
  | nil => simp [length] at nonempty
  | @cons first middle last duration positive rest ih =>
      rcases guarded with ⟨separated, remainingGuard⟩
      have middleBound : distance middle (ring.endpoint duration initial) ≤
          ((inherited + slabCharge ring first middle duration : ℝ≥0) : ℝ) := by
        simpa only [NNReal.coe_add, slabCharge, NNReal.coe_mk] using
          ring.polygon_endpoint_error first middle initial inherited positive initialBound
      intro time within
      rcases (covered_split duration positive rest).mp within with beforeJoin | ⟨afterJoin, remaining⟩
      · exact ring.polygon_observation_below first middle initial coefficients inherited cap positive
          initialBound coefficientBound (by simpa only [NNReal.coe_add, slabCharge, NNReal.coe_mk] using separated) time beforeJoin
      · have restPositive : 0 < (rest.elapsed : ℝ) := by linarith [remaining.2]
        have bound := ih ((rest.elapsed_positive_iff).mp restPositive) (ring.endpoint duration initial)
          (inherited + slabCharge ring first middle duration) middleBound remainingGuard
          (time - duration) remaining
        rw [← ring.endpoint_add] at bound
        have sumTime : (duration : ℝ) + (time - duration) = time := by ring
        simpa only [sumTime] using bound

def PolygonChain.CellGuarded {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (cell : Fin ring.cells) (inherited : ℝ≥0) (threshold : ℝ) : Prop :=
  chain.Guarded (Pi.single cell 1) 1 inherited threshold

theorem PolygonChain.cellGuarded_cons {ring : Ring} {first middle last : State ring}
    (duration : ℝ≥0) (positive : 0 < (duration : ℝ)) (rest : PolygonChain ring middle last)
    (cell : Fin ring.cells) (inherited : ℝ≥0) (threshold : ℝ) :
    (PolygonChain.cons duration positive rest : PolygonChain ring first last).CellGuarded cell inherited threshold ↔
      max (first cell) (middle cell) +
        ((inherited + slabCharge ring first middle duration : ℝ≥0) : ℝ) < threshold ∧
      rest.CellGuarded cell (inherited + slabCharge ring first middle duration) threshold := by
  simp [CellGuarded, Guarded, affineObservation, Pi.single_apply]

theorem PolygonChain.cell_below {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (nonempty : 0 < chain.length)
    (initial : State ring) (inherited : ℝ≥0) (cell : Fin ring.cells) (threshold : ℝ)
    (initialBound : distance first initial ≤ inherited)
    (guarded : chain.CellGuarded cell inherited threshold) :
    ∀ time ∈ Icc 0 (chain.elapsed : ℝ), ring.endpoint time initial cell < threshold := by
  have coefficients : ∀ i, |(Pi.single cell 1 : State ring) i| ≤ (1 : ℝ≥0) := by
    intro i
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  simpa [affineObservation, Pi.single_apply] using
    chain.observation_below nonempty initial (Pi.single cell 1) inherited 1 threshold
      initialBound coefficients guarded

theorem PolygonChain.cells_below {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (nonempty : 0 < chain.length)
    (initial thresholds : State ring) (inherited : ℝ≥0)
    (initialBound : distance first initial ≤ inherited)
    (guarded : ∀ cell, chain.CellGuarded cell inherited (thresholds cell)) :
    ∀ time ∈ Icc 0 (chain.elapsed : ℝ), ∀ cell, ring.endpoint time initial cell < thresholds cell := by
  intro time within cell
  exact chain.cell_below nonempty initial inherited cell (thresholds cell) initialBound
    (guarded cell) time within

theorem PolygonChain.family_cells_below {ring : Ring} {first last : State ring}
    (chain : PolygonChain ring first last) (nonempty : 0 < chain.length)
    (family : Set (State ring)) (thresholds : State ring) (inherited : ℝ≥0)
    (familyBound : ∀ initial ∈ family, distance first initial ≤ inherited)
    (guarded : ∀ cell, chain.CellGuarded cell inherited (thresholds cell)) :
    ∀ initial ∈ family, ∀ time ∈ Icc 0 (chain.elapsed : ℝ), ∀ cell,
      ring.endpoint time initial cell < thresholds cell := by
  intro initial member
  exact chain.cells_below nonempty initial thresholds inherited (familyBound initial member) guarded

end
end Navier.Endpoint

/-! Exact axiom reports for every public declaration in this module. -/

/-- info: 'Navier.Endpoint.Ring.polygonResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonResidual

/-- info: 'Navier.Endpoint.Ring.polygonCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonCharge

/-- info: 'Navier.Endpoint.Ring.polygonPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonPath

/-- info: 'Navier.Endpoint.Ring.polygonCharge_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonCharge_nonnegative

/-- info: 'Navier.Endpoint.Ring.polygonResidual_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonResidual_first

/-- info: 'Navier.Endpoint.Ring.polygonResidual_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonResidual_last

/-- info: 'Navier.Endpoint.Ring.polygonPath_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonPath_continuous

/-- info: 'Navier.Endpoint.Ring.polygonPath_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonPath_start

/-- info: 'Navier.Endpoint.Ring.polygonPath_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonPath_finish

/-- info: 'Navier.Endpoint.Ring.polygon_trajectory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_trajectory_error

/-- info: 'Navier.Endpoint.Ring.polygon_trajectory_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_trajectory_bound

/-- info: 'Navier.Endpoint.Ring.polygon_physical_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_physical_error

/-- info: 'Navier.Endpoint.Ring.polygon_physical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_physical_bound

/-- info: 'Navier.Endpoint.Ring.polygon_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_endpoint_error

/-- info: 'Navier.Endpoint.Ring.polygon_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_family_bound

/-- info: 'Navier.Endpoint.Ring.polygon_observation_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_observation_upper

/-- info: 'Navier.Endpoint.Ring.polygon_observation_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_observation_below

/-- info: 'Navier.Endpoint.Ring.polygon_family_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_family_below

/-- info: 'Navier.Endpoint.Ring.polygon_zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_zero_duration

/-- info: 'Navier.Endpoint.Ring.polygonCharge_zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonCharge_zero_duration

/-- info: 'Navier.Endpoint.Ring.polygonStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonStep

/-- info: 'Navier.Endpoint.Ring.polygonTwoPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonTwoPath

/-- info: 'Navier.Endpoint.Ring.polygonTwoPath_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonTwoPath_continuous

/-- info: 'Navier.Endpoint.Ring.polygonTwoPath_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonTwoPath_start

/-- info: 'Navier.Endpoint.Ring.polygonTwoPath_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygonTwoPath_finish

/-- info: 'Navier.Endpoint.Ring.polygon_two_slab_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.polygon_two_slab_bound

/-- info: 'Navier.Endpoint.PolygonChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain
/-- info: 'Navier.Endpoint.PolygonChain.slabCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.slabCharge
/-- info: 'Navier.Endpoint.PolygonChain.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.length
/-- info: 'Navier.Endpoint.PolygonChain.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.elapsed
/-- info: 'Navier.Endpoint.PolygonChain.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.charge
/-- info: 'Navier.Endpoint.PolygonChain.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.path
/-- info: 'Navier.Endpoint.PolygonChain.activeCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.activeCharge
/-- info: 'Navier.Endpoint.PolygonChain.toTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.toTrace
/-- info: 'Navier.Endpoint.PolygonChain.trace_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.trace_elapsed
/-- info: 'Navier.Endpoint.PolygonChain.trace_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.trace_charge
/-- info: 'Navier.Endpoint.PolygonChain.elapsed_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.elapsed_positive_iff
/-- info: 'Navier.Endpoint.PolygonChain.covered_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.covered_split
/-- info: 'Navier.Endpoint.PolygonChain.path_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.path_start
/-- info: 'Navier.Endpoint.PolygonChain.path_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.path_join
/-- info: 'Navier.Endpoint.PolygonChain.path_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.path_shift
/-- info: 'Navier.Endpoint.PolygonChain.path_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.path_finish
/-- info: 'Navier.Endpoint.PolygonChain.continuous_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.continuous_path
/-- info: 'Navier.Endpoint.PolygonChain.activeCharge_le_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.activeCharge_le_charge
/-- info: 'Navier.Endpoint.PolygonChain.trajectory_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.trajectory_bound
/-- info: 'Navier.Endpoint.PolygonChain.uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.uniform_bound
/-- info: 'Navier.Endpoint.PolygonChain.endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.endpoint_bound
/-- info: 'Navier.Endpoint.PolygonChain.Guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.Guarded
/-- info: 'Navier.Endpoint.PolygonChain.observation_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.observation_below
/-- info: 'Navier.Endpoint.PolygonChain.CellGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.CellGuarded
/-- info: 'Navier.Endpoint.PolygonChain.cellGuarded_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.cellGuarded_cons
/-- info: 'Navier.Endpoint.PolygonChain.cell_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.cell_below
/-- info: 'Navier.Endpoint.PolygonChain.cells_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.cells_below
/-- info: 'Navier.Endpoint.PolygonChain.family_cells_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonChain.family_cells_below
