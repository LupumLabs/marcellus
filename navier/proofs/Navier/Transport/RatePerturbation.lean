import Navier.Endpoint.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! L1 stability of finite conservative cyclic transport under rate changes.

The proof factors out the componentwise common exposure.  Each remaining
nonnegative jump exposure moves a nonnegative population by at most its
generator's integrated L1 action.  No rate-admission or continuum premise is
used.
-/

namespace Navier.Transport

open scoped NNReal
open MeasureTheory

noncomputable section

def Exposure.scale (factor : ℝ≥0) (exposure : Exposure) : Exposure where
  right := factor * exposure.right
  left := factor * exposure.left

theorem Exposure.scale_exponent (exposure : Exposure) (factor : ℝ≥0) (cells : Nat) :
    (exposure.scale factor).exponent cells =
      (factor : ℝ) • exposure.exponent cells := by
  ext q i
  simp [Exposure.exponent_apply, Exposure.scale, NNReal.coe_mul, smul_eq_mul]
  ring

theorem Exposure.flow_scale_exp (exposure : Exposure) (factor : ℝ≥0) (cells : Nat) :
    (exposure.scale factor).flow cells =
      NormedSpace.exp ((factor : ℝ) • exposure.exponent cells) := by
  rw [Exposure.flow, exposure.scale_exponent]

theorem Exposure.exponent_l1 (exposure : Exposure) (cells : Nat) (q : State cells) :
    (∑ i, |exposure.exponent cells q i|) ≤
      2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, |q i| := by
  have right_nonnegative : 0 ≤ (exposure.right : ℝ) := exposure.right.property
  have left_nonnegative : 0 ≤ (exposure.left : ℝ) := exposure.left.property
  have outgoing_nonnegative : 0 ≤ (exposure.right : ℝ) + exposure.left :=
    add_nonneg right_nonnegative left_nonnegative
  have pointwise (i : Fin cells) :
      |exposure.exponent cells q i| ≤
        (exposure.right : ℝ) * |q ((finRotate cells).symm i)| +
        (exposure.left : ℝ) * |q (finRotate cells i)| +
        ((exposure.right : ℝ) + exposure.left) * |q i| := by
    rw [exposure.exponent_apply]
    calc
      |(exposure.right : ℝ) * q ((finRotate cells).symm i) +
          (exposure.left : ℝ) * q (finRotate cells i) -
          ((exposure.right : ℝ) + exposure.left) * q i|
        ≤ |(exposure.right : ℝ) * q ((finRotate cells).symm i) +
            (exposure.left : ℝ) * q (finRotate cells i)| +
          |((exposure.right : ℝ) + exposure.left) * q i| := abs_sub _ _
      _ ≤ (exposure.right : ℝ) * |q ((finRotate cells).symm i)| +
            (exposure.left : ℝ) * |q (finRotate cells i)| +
            ((exposure.right : ℝ) + exposure.left) * |q i| := by
        have incoming :
            |(exposure.right : ℝ) * q ((finRotate cells).symm i) +
                (exposure.left : ℝ) * q (finRotate cells i)| ≤
              (exposure.right : ℝ) * |q ((finRotate cells).symm i)| +
                (exposure.left : ℝ) * |q (finRotate cells i)| := by
          calc
            _ ≤ |(exposure.right : ℝ) * q ((finRotate cells).symm i)| +
                |(exposure.left : ℝ) * q (finRotate cells i)| := abs_add_le _ _
            _ = _ := by
              rw [abs_mul, abs_mul, abs_of_nonneg right_nonnegative,
                abs_of_nonneg left_nonnegative]
        have outgoing :
            |((exposure.right : ℝ) + exposure.left) * q i| ≤
              ((exposure.right : ℝ) + exposure.left) * |q i| := by
          rw [abs_mul, abs_of_nonneg outgoing_nonnegative]
        exact add_le_add incoming outgoing
  have right_shift :
      (∑ i, |q ((finRotate cells).symm i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate cells).symm (fun i => |q i|)
  have left_shift :
      (∑ i, |q (finRotate cells i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate cells) (fun i => |q i|)
  calc
    _ ≤ ∑ i,
        ((exposure.right : ℝ) * |q ((finRotate cells).symm i)| +
          (exposure.left : ℝ) * |q (finRotate cells i)| +
          ((exposure.right : ℝ) + exposure.left) * |q i|) :=
      Finset.sum_le_sum fun i _ => pointwise i
    _ = 2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, |q i| := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, right_shift, left_shift]
      ring

theorem Exposure.exponent_difference_l1 (first second : Exposure) (cells : Nat)
    (q : State cells) :
    Navier.Endpoint.distance (first.exponent cells q) (second.exponent cells q) ≤
      2 * (|(first.right : ℝ) - second.right| +
        |(first.left : ℝ) - second.left|) * ∑ i, |q i| := by
  let deltaRight : ℝ := (first.right : ℝ) - second.right
  let deltaLeft : ℝ := (first.left : ℝ) - second.left
  have formula (i : Fin cells) :
      first.exponent cells q i - second.exponent cells q i =
        deltaRight * q ((finRotate cells).symm i) +
          deltaLeft * q (finRotate cells i) - (deltaRight + deltaLeft) * q i := by
    rw [first.exponent_apply, second.exponent_apply]
    dsimp [deltaRight, deltaLeft]
    ring
  have pointwise (i : Fin cells) :
      |first.exponent cells q i - second.exponent cells q i| ≤
        |deltaRight| * |q ((finRotate cells).symm i)| +
          |deltaLeft| * |q (finRotate cells i)| +
          (|deltaRight| + |deltaLeft|) * |q i| := by
    rw [formula]
    have incoming :
        |deltaRight * q ((finRotate cells).symm i) +
            deltaLeft * q (finRotate cells i)| ≤
          |deltaRight| * |q ((finRotate cells).symm i)| +
            |deltaLeft| * |q (finRotate cells i)| := by
      calc
        _ ≤ |deltaRight * q ((finRotate cells).symm i)| +
            |deltaLeft * q (finRotate cells i)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have outgoing :
        |(deltaRight + deltaLeft) * q i| ≤
          (|deltaRight| + |deltaLeft|) * |q i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    calc
      |deltaRight * q ((finRotate cells).symm i) +
          deltaLeft * q (finRotate cells i) - (deltaRight + deltaLeft) * q i|
        ≤ |deltaRight * q ((finRotate cells).symm i) +
            deltaLeft * q (finRotate cells i)| +
          |(deltaRight + deltaLeft) * q i| := abs_sub _ _
      _ ≤ _ := add_le_add incoming outgoing
  have right_shift :
      (∑ i, |q ((finRotate cells).symm i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate cells).symm (fun i => |q i|)
  have left_shift :
      (∑ i, |q (finRotate cells i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate cells) (fun i => |q i|)
  calc
    Navier.Endpoint.distance (first.exponent cells q) (second.exponent cells q) =
        ∑ i, |first.exponent cells q i - second.exponent cells q i| := rfl
    _ ≤ ∑ i,
        (|deltaRight| * |q ((finRotate cells).symm i)| +
          |deltaLeft| * |q (finRotate cells i)| +
          (|deltaRight| + |deltaLeft|) * |q i|) :=
      Finset.sum_le_sum fun i _ => pointwise i
    _ = 2 * (|deltaRight| + |deltaLeft|) * ∑ i, |q i| := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, right_shift, left_shift]
      ring
    _ = 2 * (|(first.right : ℝ) - second.right| +
        |(first.left : ℝ) - second.left|) * ∑ i, |q i| := rfl

private def commonExposure (first second : Exposure) : Exposure where
  right := min first.right second.right
  left := min first.left second.left

private def excessExposure (first second : Exposure) : Exposure where
  right := first.right - min first.right second.right
  left := first.left - min first.left second.left

private theorem min_add_excess (first second : ℝ≥0) :
    min first second + (first - min first second) = first := by
  rw [add_comm]
  exact tsub_add_cancel_of_le (min_le_left first second)

private theorem Exposure.common_add_excess (first second : Exposure) :
    (commonExposure first second).add (excessExposure first second) = first := by
  cases first with
  | mk firstRight firstLeft =>
    cases second with
    | mk secondRight secondLeft =>
      simp [commonExposure, excessExposure, Exposure.add]

private theorem commonExposure_comm (first second : Exposure) :
    commonExposure first second = commonExposure second first := by
  cases first with
  | mk firstRight firstLeft =>
    cases second with
    | mk secondRight secondLeft =>
      simp [commonExposure, min_comm]

private theorem coe_two_sided_min_gap (first second : ℝ≥0) :
    ((first - min first second : ℝ≥0) : ℝ) +
        ((second - min first second : ℝ≥0) : ℝ) =
      |(first : ℝ) - second| := by
  rcases le_total first second with ordered | ordered
  · have castOrdered : (first : ℝ) ≤ second := by exact_mod_cast ordered
    rw [min_eq_left ordered, NNReal.coe_sub (le_rfl : first ≤ first),
      NNReal.coe_sub ordered]
    rw [abs_of_nonpos (sub_nonpos.mpr castOrdered)]
    ring
  · have castOrdered : (second : ℝ) ≤ first := by exact_mod_cast ordered
    rw [min_eq_right ordered, NNReal.coe_sub ordered,
      NNReal.coe_sub (le_rfl : second ≤ second)]
    rw [abs_of_nonneg (sub_nonneg.mpr castOrdered)]
    ring

private theorem Exposure.excess_mass_sum (first second : Exposure) :
    ((excessExposure first second).right : ℝ) +
        (excessExposure second first).right +
        ((excessExposure first second).left : ℝ) +
        (excessExposure second first).left =
      |(first.right : ℝ) - second.right| +
        |(first.left : ℝ) - second.left| := by
  have right := coe_two_sided_min_gap first.right second.right
  have left := coe_two_sided_min_gap first.left second.left
  dsimp [excessExposure]
  rw [min_comm second.right first.right, min_comm second.left first.left]
  linarith

private def scaledCurve (exposure : Exposure) (cells : Nat) (q : State cells)
    (time : ℝ) : State cells :=
  (NormedSpace.exp (time • exposure.exponent cells)) q

private theorem Exposure.scaledCurve_hasDerivAt (exposure : Exposure) (cells : Nat)
    (q : State cells) (time : ℝ) :
    HasDerivAt (fun t => (NormedSpace.exp (t • exposure.exponent cells)) q)
      (exposure.exponent cells (scaledCurve exposure cells q time)) time := by
  simpa [scaledCurve, mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const' (exposure.exponent cells) time).clm_apply
      (hasDerivAt_const time q)

private theorem Exposure.scaledCurve_eq_flow (exposure : Exposure) (cells : Nat)
    (q : State cells) (time : ℝ) (nonnegative : 0 ≤ time) :
    scaledCurve exposure cells q time =
      (exposure.scale ⟨time, nonnegative⟩).flow cells q := by
  change (NormedSpace.exp (time • exposure.exponent cells)) q =
    (NormedSpace.exp ((exposure.scale ⟨time, nonnegative⟩).exponent cells)) q
  congr 1
  rw [exposure.scale_exponent]
  congr 1

theorem Exposure.flow_displacement (exposure : Exposure) (cells : Nat) (q : State cells)
    (nonnegative : ∀ i, 0 ≤ q i) :
    Navier.Endpoint.distance (exposure.flow cells q) q ≤
      2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, q i := by
  let curve := scaledCurve exposure cells q
  let derivative := fun time => exposure.exponent cells (curve time)
  have curve_hasDeriv (time : ℝ) :
      HasDerivAt curve (derivative time) time := by
    change HasDerivAt
      (fun t => (NormedSpace.exp (t • exposure.exponent cells)) q)
      (exposure.exponent cells ((NormedSpace.exp (time • exposure.exponent cells)) q)) time
    exact exposure.scaledCurve_hasDerivAt cells q time
  have curve_continuous : Continuous curve :=
    continuous_iff_continuousAt.mpr fun time => (curve_hasDeriv time).continuousAt
  have derivative_continuous : Continuous derivative :=
    (exposure.exponent cells).continuous.comp curve_continuous
  have coordinates (i : Fin cells) : Continuous (fun time => derivative time i) :=
    (continuous_apply i).comp derivative_continuous
  have absolute (i : Fin cells) : Continuous (fun time => |derivative time i|) :=
    (coordinates i).abs
  have endpoint_zero : curve 0 = q := by
    simp [curve, scaledCurve]
  have endpoint_one : curve 1 = exposure.flow cells q := by
    simp [curve, scaledCurve, Exposure.flow]
  have flow_nonnegative_at (time : ℝ) (time_nonnegative : 0 ≤ time) :
      ∀ i, 0 ≤ curve time i := by
    change ∀ i, 0 ≤ scaledCurve exposure cells q time i
    rw [exposure.scaledCurve_eq_flow cells q time time_nonnegative]
    exact (exposure.scale ⟨time, time_nonnegative⟩).flow_nonnegative cells q nonnegative
  have flow_mass_at (time : ℝ) (time_nonnegative : 0 ≤ time) :
      (∑ i, curve time i) = ∑ i, q i := by
    change (∑ i, scaledCurve exposure cells q time i) = ∑ i, q i
    rw [exposure.scaledCurve_eq_flow cells q time time_nonnegative]
    exact (exposure.scale ⟨time, time_nonnegative⟩).flow_mass cells q
  have absolute_mass_at (time : ℝ) (time_nonnegative : 0 ≤ time) :
      (∑ i, |curve time i|) = ∑ i, q i := by
    calc
      _ = ∑ i, curve time i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_of_nonneg (flow_nonnegative_at time time_nonnegative i)]
      _ = ∑ i, q i := flow_mass_at time time_nonnegative
  have rate_bound (time : ℝ) (inside : time ∈ Set.Icc (0 : ℝ) 1) :
      (∑ i, |derivative time i|) ≤
        2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, q i := by
    have generator_bound := exposure.exponent_l1 cells (curve time)
    simpa only [derivative, absolute_mass_at time inside.1] using generator_bound
  have fundamental (i : Fin cells) :
      (∫ time in (0 : ℝ)..1, derivative time i) = curve 1 i - curve 0 i := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun time => curve time i) (f' := fun time => derivative time i)
      (fun time _ =>
        ((ContinuousLinearMap.proj i : State cells →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          time (curve_hasDeriv time)))
      ((coordinates i).intervalIntegrable 0 1)
  have integrable :
      IntervalIntegrable (fun time => ∑ i, |derivative time i|) volume 0 1 :=
    (continuous_finsetSum _ (fun i _ => absolute i)).intervalIntegrable 0 1
  calc
    Navier.Endpoint.distance (exposure.flow cells q) q =
        ∑ i, |curve 1 i - curve 0 i| := by
      simp [Navier.Endpoint.distance, endpoint_zero, endpoint_one]
    _ = ∑ i, |∫ time in (0 : ℝ)..1, derivative time i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fundamental]
    _ ≤ ∑ i, ∫ time in (0 : ℝ)..1, |derivative time i| := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun time => derivative time i) (by norm_num : (0 : ℝ) ≤ 1))
    _ = ∫ time in (0 : ℝ)..1, ∑ i, |derivative time i| :=
      (intervalIntegral.integral_finsetSum
        (fun i _ => (absolute i).intervalIntegrable 0 1)).symm
    _ ≤ ∫ _time in (0 : ℝ)..1,
        2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, q i :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        integrable (continuous_const.intervalIntegrable 0 1) rate_bound
    _ = 2 * ((exposure.right : ℝ) + exposure.left) * ∑ i, q i := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

theorem Exposure.flow_difference_bound (first second : Exposure) (cells : Nat)
    (q : State cells) (nonnegative : ∀ i, 0 ≤ q i) :
    Navier.Endpoint.distance (first.flow cells q) (second.flow cells q) ≤
      2 * (|(first.right : ℝ) - second.right| +
        |(first.left : ℝ) - second.left|) * ∑ i, q i := by
  let common := commonExposure first second
  let firstOnly := excessExposure first second
  let secondOnly := excessExposure second first
  have first_decomposition : common.add firstOnly = first := by
    simpa [common, firstOnly] using first.common_add_excess second
  have second_decomposition : common.add secondOnly = second := by
    change (commonExposure first second).add (excessExposure second first) = second
    rw [commonExposure_comm first second]
    exact second.common_add_excess first
  let shared := common.flow cells q
  have shared_nonnegative : ∀ i, 0 ≤ shared i :=
    common.flow_nonnegative cells q nonnegative
  have shared_mass : (∑ i, shared i) = ∑ i, q i :=
    common.flow_mass cells q
  have first_flow : first.flow cells q = firstOnly.flow cells shared := by
    rw [← first_decomposition, Exposure.flow_add]
    simp only [mul_apply_eq_comp, shared, common]
  have second_flow : second.flow cells q = secondOnly.flow cells shared := by
    rw [← second_decomposition, Exposure.flow_add]
    simp only [mul_apply_eq_comp, shared, common]
  calc
    Navier.Endpoint.distance (first.flow cells q) (second.flow cells q) ≤
        Navier.Endpoint.distance (firstOnly.flow cells shared) shared +
          Navier.Endpoint.distance shared (secondOnly.flow cells shared) := by
      rw [first_flow, second_flow]
      exact Navier.Endpoint.distance_triangle _ _ _
    _ ≤ 2 * ((firstOnly.right : ℝ) + firstOnly.left) * ∑ i, shared i +
        2 * ((secondOnly.right : ℝ) + secondOnly.left) * ∑ i, shared i := by
      apply add_le_add
      · exact firstOnly.flow_displacement cells shared shared_nonnegative
      · calc
          Navier.Endpoint.distance shared (secondOnly.flow cells shared) =
              Navier.Endpoint.distance (secondOnly.flow cells shared) shared :=
            Navier.Endpoint.distance_symm _ _
          _ ≤ 2 * ((secondOnly.right : ℝ) + secondOnly.left) * ∑ i, shared i :=
            secondOnly.flow_displacement cells shared shared_nonnegative
    _ = 2 * (|(first.right : ℝ) - second.right| +
          |(first.left : ℝ) - second.left|) * ∑ i, q i := by
      rw [shared_mass]
      have residual := Exposure.excess_mass_sum first second
      have mass_nonnegative : 0 ≤ ∑ i, q i :=
        Finset.sum_nonneg fun i _ => nonnegative i
      dsimp [firstOnly, secondOnly]
      nlinarith [residual, mass_nonnegative]

theorem Exposure.flow_difference_mass_cap (first second : Exposure) (cells : Nat)
    (q : State cells) (nonnegative : ∀ i, 0 ≤ q i) :
    Navier.Endpoint.distance (first.flow cells q) (second.flow cells q) ≤
      2 * ∑ i, q i := by
  calc
    Navier.Endpoint.distance (first.flow cells q) (second.flow cells q) ≤
        ∑ i, (first.flow cells q i + second.flow cells q i) := by
      change (∑ i, |first.flow cells q i - second.flow cells q i|) ≤ _
      apply Finset.sum_le_sum
      intro i _
      calc
        |first.flow cells q i - second.flow cells q i| ≤
            |first.flow cells q i| + |second.flow cells q i| := abs_sub _ _
        _ = first.flow cells q i + second.flow cells q i := by
          rw [abs_of_nonneg (first.flow_nonnegative cells q nonnegative i),
            abs_of_nonneg (second.flow_nonnegative cells q nonnegative i)]
    _ = 2 * ∑ i, q i := by
      rw [Finset.sum_add_distrib, first.flow_mass, second.flow_mass]
      ring

theorem flow_ofRates_difference_bound (right left otherRight otherLeft duration : ℝ≥0)
    (cells : Nat) (q : State cells) (nonnegative : ∀ i, 0 ≤ q i) :
    Navier.Endpoint.distance
        ((Exposure.ofRates right left duration).flow cells q)
        ((Exposure.ofRates otherRight otherLeft duration).flow cells q) ≤
      2 * (duration : ℝ) *
        (|(right : ℝ) - otherRight| + |(left : ℝ) - otherLeft|) * ∑ i, q i := by
  have right_gap :
      |((duration * right : ℝ≥0) : ℝ) - (duration * otherRight : ℝ≥0)| =
        (duration : ℝ) * |(right : ℝ) - otherRight| := by
    calc
      _ = |(duration : ℝ) * ((right : ℝ) - otherRight)| := by
        congr 1
        simp only [NNReal.coe_mul]
        ring
      _ = _ := by
        rw [abs_mul]
        rw [abs_of_nonneg (show 0 ≤ (duration : ℝ) by exact duration.property)]
  have left_gap :
      |((duration * left : ℝ≥0) : ℝ) - (duration * otherLeft : ℝ≥0)| =
        (duration : ℝ) * |(left : ℝ) - otherLeft| := by
    calc
      _ = |(duration : ℝ) * ((left : ℝ) - otherLeft)| := by
        congr 1
        simp only [NNReal.coe_mul]
        ring
      _ = _ := by
        rw [abs_mul]
        rw [abs_of_nonneg (show 0 ≤ (duration : ℝ) by exact duration.property)]
  calc
    _ ≤ 2 * (|((duration * right : ℝ≥0) : ℝ) -
          (duration * otherRight : ℝ≥0)| +
        |((duration * left : ℝ≥0) : ℝ) - (duration * otherLeft : ℝ≥0)|) * ∑ i, q i :=
      Exposure.flow_difference_bound _ _ cells q nonnegative
    _ = _ := by rw [right_gap, left_gap]; ring

theorem flow_ofRates_difference_constant (right left otherRight otherLeft duration : ℝ≥0)
    (cells : Nat) (value : ℝ) :
    Navier.Endpoint.distance
        ((Exposure.ofRates right left duration).flow cells (fun _ => value))
        ((Exposure.ofRates otherRight otherLeft duration).flow cells (fun _ => value)) = 0 := by
  rw [(Exposure.ofRates right left duration).flow_constant cells value,
    (Exposure.ofRates otherRight otherLeft duration).flow_constant cells value]
  simp [Navier.Endpoint.distance]

private theorem distance_add_le {cells : Nat} (a b c d : State cells) :
    Navier.Endpoint.distance (a + b) (c + d) ≤
      Navier.Endpoint.distance a c + Navier.Endpoint.distance b d := by
  calc
    Navier.Endpoint.distance (a + b) (c + d) =
        ∑ i, |(a i - c i) + (b i - d i)| := by
      simp only [Navier.Endpoint.distance, Pi.add_apply]
      congr 1
      funext i
      ring
    _ ≤ ∑ i, (|a i - c i| + |b i - d i|) :=
      Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = Navier.Endpoint.distance a c + Navier.Endpoint.distance b d := by
      simp [Navier.Endpoint.distance, Finset.sum_add_distrib]

theorem flow_ofRates_two_cohort_difference_bound
    (right left otherRight otherLeft duration₀ duration₁ : ℝ≥0)
    (cells : Nat) (q₀ q₁ : State cells)
    (nonnegative₀ : ∀ i, 0 ≤ q₀ i) (nonnegative₁ : ∀ i, 0 ≤ q₁ i) :
    Navier.Endpoint.distance
        (((Exposure.ofRates right left duration₀).flow cells q₀) +
          ((Exposure.ofRates right left duration₁).flow cells q₁))
        (((Exposure.ofRates otherRight otherLeft duration₀).flow cells q₀) +
          ((Exposure.ofRates otherRight otherLeft duration₁).flow cells q₁)) ≤
      2 * (|(right : ℝ) - otherRight| + |(left : ℝ) - otherLeft|) *
        ((∑ i, q₀ i) * duration₀ + (∑ i, q₁ i) * duration₁) := by
  let delta : ℝ := |(right : ℝ) - otherRight| + |(left : ℝ) - otherLeft|
  calc
    _ ≤
        Navier.Endpoint.distance
            ((Exposure.ofRates right left duration₀).flow cells q₀)
            ((Exposure.ofRates otherRight otherLeft duration₀).flow cells q₀) +
          Navier.Endpoint.distance
            ((Exposure.ofRates right left duration₁).flow cells q₁)
            ((Exposure.ofRates otherRight otherLeft duration₁).flow cells q₁) :=
      distance_add_le _ _ _ _
    _ ≤ 2 * duration₀ * delta * ∑ i, q₀ i +
        2 * duration₁ * delta * ∑ i, q₁ i := by
      apply add_le_add
      · simpa [delta, mul_comm, mul_left_comm, mul_assoc] using
          flow_ofRates_difference_bound right left otherRight otherLeft duration₀
            cells q₀ nonnegative₀
      · simpa [delta, mul_comm, mul_left_comm, mul_assoc] using
          flow_ofRates_difference_bound right left otherRight otherLeft duration₁
            cells q₁ nonnegative₁
    _ = _ := by
      dsimp [delta]
      ring

end
end Navier.Transport

/-- info: 'Navier.Transport.Exposure.exponent_difference_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.Exposure.exponent_difference_l1

/-- info: 'Navier.Transport.Exposure.flow_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.Exposure.flow_difference_bound

/-- info: 'Navier.Transport.Exposure.flow_difference_mass_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.Exposure.flow_difference_mass_cap

/-- info: 'Navier.Transport.flow_ofRates_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.flow_ofRates_difference_bound

/-- info: 'Navier.Transport.flow_ofRates_difference_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.flow_ofRates_difference_constant

/-- info: 'Navier.Transport.flow_ofRates_two_cohort_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Transport.flow_ofRates_two_cohort_difference_bound
