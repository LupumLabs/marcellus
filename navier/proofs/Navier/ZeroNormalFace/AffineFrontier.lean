import Navier.ZeroNormalFace.Trace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination

/-!
A calibrated first-gate frontier for a family of coupled affine traces. The
same slope selected for the two shifted coordinates cancels from the time
derivative of the quotient. This gives an equality condition for all
absolutely continuous trajectories, including arbitrary measurable switching.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.ZeroNormalFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.JunctionContinuation (exists_of_ae_on_interval)

noncomputable section

/-- In shifted coordinates the rates are X'=v+aX and Y'=w+(a/2)Y. -/
structure Family where
  v : ℝ
  w : ℝ
  xShift : ℝ
  yShift : ℝ
  slope : Mode → ℝ
  normalSlope : Mode → ℝ

namespace Family

def field (family : Family) : Field where
  axial i := ⟨family.v + family.slope i * family.xShift, family.slope i⟩
  lateral i := ⟨family.w + (family.slope i / 2) * family.yShift, family.slope i / 2⟩
  normalSlope := family.normalSlope

def ratio (family : Family) : ℝ := family.w / family.v

def criticalTime (family : Family) (problem : Problem) : ℝ := (problem.xf - problem.x0) / family.v

def criticalY (family : Family) (problem : Problem) : ℝ :=
  family.ratio * (problem.xf + family.xShift) - family.yShift

def X (family : Family) (path : Trace family.field) (t : ℝ) : ℝ := path.x t + family.xShift

def Y (family : Family) (path : Trace family.field) (t : ℝ) : ℝ := path.y t + family.yShift

def mixedSlope (family : Family) (weight : ℝ) : ℝ := mix weight (family.slope .a) (family.slope .b)

def payoff (family : Family) (path : Trace family.field) (t : ℝ) : ℝ :=
  family.Y path t ^ 2 / family.X path t

theorem ratio_mul_v (family : Family) (hv : 0 < family.v) : family.ratio * family.v = family.w := by
  rw [ratio, div_mul_cancel₀ _ hv.ne']

theorem shifted_dynamics (family : Family) (path : Trace family.field) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop),
    HasDerivAt (family.X path) (family.v + family.mixedSlope (path.weight t) * family.X path t) t ∧
    HasDerivAt (family.Y path) (family.w + family.mixedSlope (path.weight t) / 2 * family.Y path t) t := by
  filter_upwards [path.dynamics] with t ht
  constructor
  · refine (ht.2.1.add_const family.xShift).congr_deriv ?_
    simp only [mixedSlope, X, mix, field, AffineFlow.rate]
    ring
  · refine (ht.2.2.1.add_const family.yShift).congr_deriv ?_
    simp only [mixedSlope, Y, mix, field, AffineFlow.rate]
    ring

private theorem acX (family : Family) (path : Trace family.field) :
    AbsolutelyContinuousOnInterval (family.X path) 0 path.stop := by
  have smooth : ContDiff ℝ 1 (fun _ : ℝ ↦ family.xShift) := contDiff_const
  exact path.acX.fun_add smooth.contDiffOn.absolutelyContinuousOnInterval

private theorem acY (family : Family) (path : Trace family.field) :
    AbsolutelyContinuousOnInterval (family.Y path) 0 path.stop := by
  have smooth : ContDiff ℝ 1 (fun _ : ℝ ↦ family.yShift) := contDiff_const
  exact path.acY.fun_add smooth.contDiffOn.absolutelyContinuousOnInterval

/-- Sharp bound for the payoff, with equality exactly on the straight reference. -/
theorem calibration (family : Family) (path : Trace family.field) {lower : ℝ}
    (hv : 0 < family.v) (stopPos : 0 < path.stop) (lowerPos : 0 < lower)
    (axialLower : ∀ t ∈ Icc 0 path.stop, lower ≤ family.X path t) :
    (family.payoff path path.stop - family.payoff path 0 ≤
      family.v * family.ratio ^ 2 * path.stop) ∧
    (family.payoff path path.stop - family.payoff path 0 =
      family.v * family.ratio ^ 2 * path.stop ↔
        ∀ t ∈ Icc 0 path.stop, family.Y path t = family.ratio * family.X path t) := by
  let defect := fun t ↦ family.Y path t / family.X path t - family.ratio
  have invAC := ac_inv_of_pos_lower_bound (family.acX path) lowerPos (by
    simpa only [uIcc_of_le path.stop_nonneg] using axialLower)
  have payoffAC : AbsolutelyContinuousOnInterval (family.payoff path) 0 path.stop := by
    change AbsolutelyContinuousOnInterval (fun t ↦ family.Y path t ^ 2 / family.X path t)
      0 path.stop
    simpa only [div_eq_mul_inv, pow_two] using
      ((family.acY path).fun_mul (family.acY path)).fun_mul invAC
  have positive (t : ℝ) (ht : t ∈ Icc 0 path.stop) : 0 < family.X path t :=
    lowerPos.trans_le (axialLower t ht)
  have xContinuous : ContinuousOn (family.X path) (Icc 0 path.stop) := by
    simpa only [uIcc_of_le path.stop_nonneg] using (family.acX path).continuousOn
  have yContinuous : ContinuousOn (family.Y path) (Icc 0 path.stop) := by
    simpa only [uIcc_of_le path.stop_nonneg] using (family.acY path).continuousOn
  have defectContinuous : ContinuousOn defect (Icc 0 path.stop) :=
    (yContinuous.div xContinuous (fun t ht ↦ (positive t ht).ne')).sub continuousOn_const
  have derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop),
      HasDerivAt (family.payoff path) (family.v * family.ratio ^ 2 - family.v * defect t ^ 2) t := by
    filter_upwards [family.shifted_dynamics path, ae_restrict_mem measurableSet_Ioo] with t ht hTime
    have hx := (positive t (Ioo_subset_Icc_self hTime)).ne'
    refine ((ht.2.fun_pow 2).fun_div ht.1 hx).congr_deriv ?_
    simp only [defect, ratio, Nat.reduceSub, pow_one]
    field_simp [hx, hv.ne']
    ring
  have bound := linear_rate_sub_sq_calibration stopPos hv payoffAC defectContinuous derivative
  rw [sub_zero] at bound
  refine ⟨bound.1, ⟨?_, ?_⟩⟩
  · intro equal t ht
    exact (div_eq_iff (positive t ht).ne').mp (sub_eq_zero.mp (bound.2.mp equal t ht))
  · intro line
    apply bound.2.mpr
    intro t ht
    exact sub_eq_zero.mpr ((div_eq_iff (positive t ht).ne').mpr (line t ht))

/-- If a full time prefix lies on the reference, its effective slope vanishes a.e. -/
theorem ae_zero_slope_of_reference (family : Family) (path : Trace family.field)
    (hv : 0 < family.v) (hw : 0 < family.w)
    (positive : ∀ t ∈ Icc 0 path.stop, 0 < family.X path t)
    (line : ∀ t ∈ Icc 0 path.stop, family.Y path t = family.ratio * family.X path t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), family.mixedSlope (path.weight t) = 0 := by
  have ratioPos : 0 < family.ratio := div_pos hw hv
  filter_upwards [family.shifted_dynamics path, ae_restrict_mem measurableSet_Ioo] with t ht hTime
  have hClose := Ioo_subset_Icc_self hTime
  have reference := (ht.1.const_mul family.ratio).congr_of_eventuallyEq
    (mem_of_superset (Icc_mem_nhds hTime.1 hTime.2) line)
  have matching := reference.unique ht.2
  rw [mul_add, family.ratio_mul_v hv, line t hClose] at matching
  have sq : (family.ratio * family.X path t) * family.mixedSlope (path.weight t) = 0 := by
    linear_combination 2 * matching
  exact (mul_eq_zero.mp sq).resolve_left (mul_pos ratioPos (positive t hClose)).ne'

/-- A guarded finish above the critical lateral coordinate cannot occur early.
At equality both the endpoint and the intervening trajectory equal the reference. -/
theorem calibrated_bound (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    {path : Trace family.field} (finish : path.FirstFinish problem)
    (hEnd : family.criticalY problem ≤ path.y path.stop) :
    family.criticalTime problem ≤ path.stop ∧
    (path.stop = family.criticalTime problem →
      path.y path.stop = family.criticalY problem ∧
      ∀ t ∈ Icc 0 path.stop, family.Y path t = family.ratio * family.X path t) := by
  let X0 := problem.x0 + family.xShift
  let Xf := problem.xf + family.xShift
  have atStart : family.X path 0 = X0 := by simp only [X, finish.startX, X0]
  have atFinish : family.X path path.stop = Xf := by simp only [X, finish.finishX, Xf]
  have lower (t : ℝ) (ht : t ∈ Icc 0 path.stop) : X0 ≤ family.X path t :=
    add_le_add_left (finish.inSlab startForward t ht).1 family.xShift
  have xfPositive : 0 < Xf := hStart.trans_le (atFinish ▸ lower _ ⟨path.stop_nonneg, le_rfl⟩)
  have ratioPos : 0 < family.ratio := div_pos hw hv
  have ratioSq : 0 < family.ratio ^ 2 := sq_pos_of_pos ratioPos
  have bound := family.calibration path hv (finish.pos width) hStart lower
  have init : family.payoff path 0 = family.ratio ^ 2 * X0 := by
    rw [payoff, atStart, show family.Y path 0 = family.ratio * X0 from by
      simpa only [Y, finish.startY, X0] using hLaunch]
    field_simp [hStart.ne']
  have final : family.ratio ^ 2 * Xf ≤ family.payoff path path.stop := by
    rw [payoff, atFinish, le_div_iff₀ xfPositive]
    have hY : family.ratio * Xf ≤ family.Y path path.stop := by
      simpa only [Y, criticalY, Xf, sub_le_iff_le_add] using hEnd
    calc
      _ = (family.ratio * Xf) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg ratioPos.le xfPositive.le) hY 2
  have relation : family.ratio ^ 2 * Xf - family.ratio ^ 2 * X0 ≤
      family.v * family.ratio ^ 2 * path.stop := by
    linarith [bound.1, init, final]
  refine ⟨?_, ?_⟩
  · rw [criticalTime, div_le_iff₀ hv, ← mul_le_mul_iff_right₀ ratioSq]
    calc
      _ = family.ratio ^ 2 * Xf - family.ratio ^ 2 * X0 := by dsimp [X0, Xf]; ring
      _ ≤ _ := by
        convert relation using 1
        ring
  · intro exactTime
    have timeEq : family.v * path.stop = problem.xf - problem.x0 := by
      rw [exactTime, criticalTime, mul_div_cancel₀ _ hv.ne']
    have capEq : family.v * family.ratio ^ 2 * path.stop =
        family.ratio ^ 2 * Xf - family.ratio ^ 2 * X0 := by
      calc
        _ = family.ratio ^ 2 * (family.v * path.stop) := by ring
        _ = _ := by rw [timeEq]; dsimp [X0, Xf]; ring
    have tight : family.payoff path path.stop - family.payoff path 0 =
        family.v * family.ratio ^ 2 * path.stop := by
      linarith [bound.1, init, final, capEq]
    have line := bound.2.mp tight
    refine ⟨?_, line⟩
    have endEq := line path.stop ⟨path.stop_nonneg, le_rfl⟩
    rw [atFinish, Y] at endEq
    exact eq_sub_iff_add_eq.mpr endEq

theorem no_hit_of_strict_calibration (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (hLower : family.criticalY problem ≤ problem.gateLo)
    (hDeadline : problem.deadline ≤ family.criticalTime problem)
    (strict : family.criticalY problem < problem.gateLo ∨
      problem.deadline < family.criticalTime problem)
    {path : Trace family.field} : ¬ path.Hits problem := by
  intro hit
  have bound := family.calibrated_bound problem hv hw width startForward hStart hLaunch hit.first
    (hLower.trans hit.inGate.1)
  have timeEq := le_antisymm (hit.byDeadline.trans hDeadline) bound.1
  rcases strict with h | h
  · exact h.not_ge ((bound.2 timeEq).1 ▸ hit.inGate.1)
  · exact h.not_ge (bound.1.trans hit.byDeadline)

private theorem mixed_slope_of_critical_hit (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (hLower : family.criticalY problem ≤ problem.gateLo)
    (hDeadline : problem.deadline ≤ family.criticalTime problem)
    {path : Trace family.field} (hit : path.Hits problem) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), family.mixedSlope (path.weight t) = 0 := by
  have bound := family.calibrated_bound problem hv hw width startForward hStart hLaunch hit.first
    (hLower.trans hit.inGate.1)
  have line := (bound.2 (le_antisymm (hit.byDeadline.trans hDeadline) bound.1)).2
  have positive (t : ℝ) (ht : t ∈ Icc 0 path.stop) : 0 < family.X path t :=
    hStart.trans_le (add_le_add_left (hit.first.inSlab startForward t ht).1 family.xShift)
  exact family.ae_zero_slope_of_reference path hv hw positive line

theorem named_hit_forces_zero_slope (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (hLower : family.criticalY problem ≤ problem.gateLo)
    (hDeadline : problem.deadline ≤ family.criticalTime problem)
    {path : Trace family.field} (named : path.Named) (hit : path.Hits problem) :
    family.slope .a = 0 ∨ family.slope .b = 0 := by
  have zero := family.mixed_slope_of_critical_hit problem hv hw width startForward hStart hLaunch
    hLower hDeadline hit
  obtain ⟨t, _, pure, slopeZero⟩ := exists_of_ae_on_interval (hit.first.pos width) (named.and zero)
  rcases pure with pure | pure
  · exact Or.inl (by simpa only [mixedSlope, pure, mix_one] using slopeZero)
  · exact Or.inr (by simpa only [mixedSlope, pure, mix_zero] using slopeZero)

theorem no_named_hit_of_calibration (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (hSlopes : family.slope .a ≠ 0 ∧ family.slope .b ≠ 0)
    (hLower : family.criticalY problem ≤ problem.gateLo)
    (hDeadline : problem.deadline ≤ family.criticalTime problem)
    {path : Trace family.field} (named : path.Named) : ¬ path.Hits problem :=
  fun hit ↦ (family.named_hit_forces_zero_slope problem hv hw width startForward hStart hLaunch hLower hDeadline
    named hit).elim hSlopes.1 hSlopes.2

private theorem linear_ac (start speed stop : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ start + speed * t) 0 stop := by
  have smooth : ContDiff ℝ 1 (fun t : ℝ ↦ start + speed * t) := by fun_prop
  exact smooth.contDiffOn.absolutelyContinuousOnInterval

/-- A constant physical mixture with zero slope produces the straight reference. -/
def referenceTrace (family : Family) (problem : Problem) (weight : ℝ)
    (hWeight : weight ∈ Icc 0 1) (hSlope : family.mixedSlope weight = 0)
    (hStop : 0 ≤ family.criticalTime problem) : Trace family.field where
  stop := family.criticalTime problem
  x := fun t ↦ problem.x0 + family.v * t
  y := fun t ↦ problem.y0 + family.w * t
  z := fun _ ↦ 0
  weight := fun _ ↦ weight
  stop_nonneg := hStop
  acX := linear_ac _ _ _
  acY := linear_ac _ _ _
  acZ := contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  measurableWeight := measurable_const
  dynamics := Filter.Eventually.of_forall fun t ↦ by
    have meanZero : weight * family.slope .a + (1 - weight) * family.slope .b = 0 := hSlope
    refine ⟨hWeight, ?_, ?_, ?_⟩
    · refine ((hasDerivAt_const_mul family.v).const_add problem.x0).congr_deriv ?_
      simp only [field, AffineFlow.rate, mix]
      linear_combination (-(problem.x0 + family.v * t + family.xShift)) * meanZero
    · refine ((hasDerivAt_const_mul family.w).const_add problem.y0).congr_deriv ?_
      simp only [field, AffineFlow.rate, mix]
      linear_combination (-((problem.y0 + family.w * t + family.yShift) / 2)) * meanZero
    · simpa only [mul_zero] using hasDerivAt_const t (0 : ℝ)

theorem referenceTrace_named {family : Family} {problem : Problem} {weight : ℝ}
    {hWeight : weight ∈ Icc 0 1} {hSlope : family.mixedSlope weight = 0}
    {hStop : 0 ≤ family.criticalTime problem} (pure : weight = 1 ∨ weight = 0) :
    (family.referenceTrace problem weight hWeight hSlope hStop).Named :=
  Filter.Eventually.of_forall fun _ ↦ pure

theorem reference_hits_at_critical (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (loClear : problem.sideLo < problem.y0)
    (hiClear : family.criticalY problem < problem.sideHi)
    (gate : family.criticalY problem ∈ Icc problem.gateLo problem.gateHi)
    (deadline : family.criticalTime problem ≤ problem.deadline)
    (hold : family.criticalTime problem ≤ problem.hold)
    (weight : ℝ) (hWeight : weight ∈ Icc 0 1) (hSlope : family.mixedSlope weight = 0) :
    let path := family.referenceTrace problem weight hWeight hSlope
      (div_nonneg (sub_nonneg.mpr width.le) hv.le)
    path.Hits problem ∧ path.stop = family.criticalTime problem ∧
      path.y path.stop = family.criticalY problem := by
  intro path
  have finishX : path.x path.stop = problem.xf := by
    change problem.x0 + family.v * family.criticalTime problem = problem.xf
    rw [criticalTime, mul_div_cancel₀ _ hv.ne']
    ring
  have finishY : path.y path.stop = family.criticalY problem := by
    change problem.y0 + family.w * family.criticalTime problem = family.criticalY problem
    rw [criticalTime, criticalY]
    unfold ratio at *
    linear_combination hLaunch
  refine ⟨⟨?_, deadline, by simpa only [finishY] using gate⟩, rfl, finishY⟩
  refine ⟨by simp [path, referenceTrace], by simp [path, referenceTrace], rfl, finishX,
    ?_, ?_, hold⟩
  · intro t ht
    rw [← finishX]
    exact add_lt_add_right (mul_lt_mul_of_pos_left ht.2 hv) problem.x0
  · intro t ht
    have lowerY : problem.y0 ≤ path.y t := le_add_of_nonneg_right (mul_nonneg hw.le ht.1)
    have upperY : path.y t ≤ path.y path.stop :=
      add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hw.le) problem.y0
    exact ⟨loClear.trans_le lowerY, (finishY ▸ upperY).trans_lt hiClear⟩

theorem relaxed_hit_at_critical (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (loClear : problem.sideLo < problem.y0)
    (hiClear : family.criticalY problem < problem.sideHi)
    (gate : family.criticalY problem ∈ Icc problem.gateLo problem.gateHi)
    (deadline : family.criticalTime problem ≤ problem.deadline)
    (hold : family.criticalTime problem ≤ problem.hold)
    (weight : ℝ) (hWeight : weight ∈ Icc 0 1) (hSlope : family.mixedSlope weight = 0) :
    ∃ path : Trace family.field, path.Hits problem ∧ path.stop = family.criticalTime problem ∧
      path.y path.stop = family.criticalY problem :=
  ⟨_, family.reference_hits_at_critical problem hv hw width hLaunch loClear hiClear gate
    deadline hold weight hWeight hSlope⟩

/-- At the calibrated closed time and gate, the distinction is exactly whether
zero slope is available as a blend or as one actual trace. -/
theorem critical_attainment_iff (family : Family) (problem : Problem)
    (hv : 0 < family.v) (hw : 0 < family.w) (width : problem.x0 < problem.xf)
    (startForward : ∀ i : Mode, 0 < (family.field.axial i).rate problem.x0)
    (hStart : 0 < problem.x0 + family.xShift)
    (hLaunch : problem.y0 + family.yShift = family.ratio * (problem.x0 + family.xShift))
    (loClear : problem.sideLo < problem.y0)
    (hiClear : family.criticalY problem < problem.sideHi)
    (gateLower : problem.gateLo = family.criticalY problem)
    (gateUpper : family.criticalY problem ≤ problem.gateHi)
    (deadline : problem.deadline = family.criticalTime problem)
    (hold : family.criticalTime problem ≤ problem.hold) :
    ((∃ path : Trace family.field, path.Hits problem) ↔
      ∃ weight ∈ Icc (0 : ℝ) 1, family.mixedSlope weight = 0) ∧
    ((∃ path : Trace family.field, path.Named ∧ path.Hits problem) ↔
      family.slope .a = 0 ∨ family.slope .b = 0) := by
  have gate : family.criticalY problem ∈ Icc problem.gateLo problem.gateHi :=
    ⟨gateLower.le, gateUpper⟩
  have build (weight : ℝ) (allowed : weight ∈ Icc (0 : ℝ) 1)
      (hSlope : family.mixedSlope weight = 0) (pure : weight = 1 ∨ weight = 0) :
      ∃ path : Trace family.field, path.Named ∧ path.Hits problem := by
    let path := family.referenceTrace problem weight allowed hSlope
      (div_nonneg (sub_nonneg.mpr width.le) hv.le)
    exact ⟨path, referenceTrace_named pure,
      (family.reference_hits_at_critical problem hv hw width hLaunch loClear hiClear gate
        deadline.symm.le hold weight allowed hSlope).1⟩
  constructor
  · constructor
    · rintro ⟨path, hit⟩
      have zero := family.mixed_slope_of_critical_hit problem hv hw width startForward hStart hLaunch
        gateLower.symm.le deadline.le hit
      have allowed := path.dynamics.mono fun _ h ↦ h.1
      obtain ⟨t, _, h⟩ := exists_of_ae_on_interval (hit.first.pos width) (allowed.and zero)
      exact ⟨path.weight t, h.1, h.2⟩
    · rintro ⟨weight, hWeight, hSlope⟩
      obtain ⟨path, hit, _, _⟩ := family.relaxed_hit_at_critical problem hv hw width hLaunch
        loClear hiClear gate deadline.symm.le hold weight hWeight hSlope
      exact ⟨path, hit⟩
  · constructor
    · rintro ⟨_, named, hit⟩
      exact family.named_hit_forces_zero_slope problem hv hw width startForward hStart hLaunch
        gateLower.symm.le deadline.le named hit
    · intro slopeZero
      rcases slopeZero with aZero | bZero
      · exact build 1 (by simp) (by simpa only [mixedSlope, mix_one] using aZero) (Or.inl rfl)
      · exact build 0 (by simp) (by simpa only [mixedSlope, mix_zero] using bZero) (Or.inr rfl)

theorem exists_zero_mix_of_opposite_sign {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    ∃ weight ∈ Icc (0 : ℝ) 1, mix weight a b = 0 := by
  have diff : 0 < a - b := by linarith
  refine ⟨-b / (a - b), ⟨div_nonneg (neg_nonneg.mpr hb.le) diff.le, ?_⟩, ?_⟩
  · rw [div_le_iff₀ diff]
    linarith
  · unfold mix
    field_simp [diff.ne']
    ring

end Family

end

end Navier.ZeroNormalFace
