import Navier.Analysis.ShearForcedGrowth
import Navier.Analysis.ShearCalibration

/-!
# Signed stress and relative energy in one inequality

A decreasing weight charges the signed energy primitive. Only the
primitive and the smooth test readings are differentiated. The joint
form retains the direction of the error and the sign of both defects.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} {p r j c E : ℝ → ℝ}

structure StorageWeight (p : ℝ → ℝ) (T : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval p 0 T
  slope : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv p s ≤ 0
  terminal : 0 ≤ p T

/-- The true energy may lie strictly below its continuous majorant.
The sign of the slope makes this slack favorable. -/
theorem StorageWeight.integral (weight : StorageWeight p T) (ht : 0 ≤ T)
    (hi : IntervalIntegrable r volume 0 T) (hj : IntervalIntegrable j volume 0 T)
    (hc : IntervalIntegrable c volume 0 T)
    (energy : ∀ t ∈ Icc 0 T, E t ≤ E 0 + ∫ u in (0 : ℝ)..t, r u)
    (joint : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      j t + p t * r t + deriv p t * E t ≤ c t) :
    (∫ t in (0 : ℝ)..T, j t) + p T * E T ≤ p 0 * E 0 + ∫ t in (0 : ℝ)..T, c t := by
  let F := fun t => E 0 + ∫ u in (0 : ℝ)..t, r u
  have ac : AbsolutelyContinuousOnInterval F 0 T := by
    have const : AbsolutelyContinuousOnInterval (fun _ => E 0) 0 T :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    exact const.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have prod := weight.ac.fun_mul ac
  have le : (∫ t in (0 : ℝ)..T, j t + deriv (fun s => p s * F s) t) ≤
      ∫ t in (0 : ℝ)..T, c t := by
    apply intervalIntegral.integral_mono_ae_restrict ht (hj.add prod.intervalIntegrable_deriv) hc
    filter_upwards [joint, weight.slope, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_of_ae weight.ac.ae_differentiableAt] with t step slope mem dr dp
    have hu : t ∈ uIcc 0 T := by rwa [uIcc_of_le ht]
    have df : HasDerivAt F (r t) t := (dr hu 0 left_mem_uIcc).const_add _
    rw [((dp hu).hasDerivAt.fun_mul df).deriv]
    have slack : deriv p t * F t ≤ deriv p t * E t :=
      mul_le_mul_of_nonpos_left (energy t mem) slope
    linarith only [step, slack]
  rw [intervalIntegral.integral_add hj prod.intervalIntegrable_deriv, prod.integral_deriv_eq_sub,
    show F 0 = E 0 by simp [F]] at le
  have term : p T * E T ≤ p T * F T :=
    mul_le_mul_of_nonneg_left (energy T (right_mem_Icc.mpr ht)) weight.terminal
  linarith only [le, term]

variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : EnergyForms V H} {v W ψ A : ℝ → H}
  {u w : ℝ → V} {R : ℝ → V →ₗ[ℝ] ℝ} {B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}

/-- A scalar test of production, observed stress, primal and adjoint defects. -/
def EnergyForms.storageRate (P : EnergyForms V H) (w : V) (R : V →ₗ[ℝ] ℝ)
    (A : H) (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (p dp : ℝ) (x : V) : ℝ :=
  let y := P.lift x
  B y y + (⟪A, y⟫_ℝ + B (P.lift w) y + B y (P.lift w)) +
    2 * p * (P.L x x + P.B x w x - R x) + dp * ‖y‖^2

private theorem EnergyTests.storage_integral (tests : EnergyTests P v W u w R T)
    (ht : 0 ≤ T) (weight : StorageWeight p T)
    (hj : IntervalIntegrable j volume 0 T) (hc : IntervalIntegrable c volume 0 T)
    (joint : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      let x := u t - w t
      j t + 2 * p t * (P.L x x + P.B x (w t) x - R t x) + deriv p t * ‖P.lift x‖^2 ≤ c t) :
    (∫ t in (0 : ℝ)..T, j t) + p T * ‖v T - W T‖^2 ≤
      p 0 * ‖v 0 - W 0‖^2 + ∫ t in (0 : ℝ)..T, c t := by
  have hi := (tests.competitor.add tests.reference).sub tests.cross
  refine weight.integral (E := fun s => ‖v s - W s‖^2) ht hi hj hc ?_ ?_
  · intro t mem
    rcases ht.eq_or_lt with hz | pos
    · simp [le_antisymm (mem.2.trans_eq hz.symm) mem.1]
    have cf := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le ht] at cf
    refine weak_energy_le (e := fun s => v s - W s) pos tests.weak
      (continuousOn_const.add cf) ?_ mem
    filter_upwards [tests.balances, ae_restrict_mem measurableSet_Icc] with s hb hs
    have sub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le ht]
      exact Icc_subset_Icc_right hs.2
    have a := tests.competitor.mono_set sub
    have b := tests.reference.mono_set sub
    rw [Pi.add_apply, norm_sub_sq_real, norm_sub_sq_real, intervalIntegral.integral_sub (a.add b)
      (tests.cross.mono_set sub), intervalIntegral.integral_add a b]
    linarith only [hb.1, hb.2.1, hb.2.2]
  · filter_upwards [tests.traces, joint] with s rep step
    dsimp only at step
    rw [map_sub P.lift, rep.1, rep.2, ← P.cancellation] at step
    linarith only [step]

/-- With an exact reference and an exact adjoint the joint inequality is
homogeneous. The storage at the initial time is the entire stress cost. -/
theorem EnergyTests.storage_exact (tests : EnergyTests P v W u w 0 T)
    (test : AdjointTesting v W ψ A B T) (ht : 0 ≤ T) (weight : StorageWeight p T)
    (joint : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x : V,
      B s (P.lift x) (P.lift x) + 2 * p s * (P.L x x + P.B x (w s) x) +
        deriv p s * ‖P.lift x‖^2 ≤ 0) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + p 0 * ‖v 0 - W 0‖^2 := by
  have le := tests.storage_integral ht weight (test.residual_integrable ht)
    (intervalIntegrable_const (c := 0)) (by
      filter_upwards [tests.traces, joint] with s rep step
      simpa [map_sub, rep.1, rep.2] using step (u s - w s))
  rw [intervalIntegral.integral_zero, add_zero] at le
  rw [test.identity ht]
  exact add_le_add_right ((le_add_of_nonneg_right
    (mul_nonneg weight.terminal (sq_nonneg _))).trans le) _

/-- An auxiliary scalar balance. Its two endpoint values remain in the estimate. -/
structure TestCorrection (v : ℝ → H) (X Y : ℝ → H → ℝ) (T : ℝ) : Prop where
  integrable : IntervalIntegrable (fun t => Y t (v t)) volume 0 T
  change : (∫ t in (0 : ℝ)..T, Y t (v t)) = X T (v T) - X 0 (v 0)

variable {X Y : ℝ → H → ℝ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem TestCorrection.add {X' Y' : ℝ → H → ℝ} (a : TestCorrection v X Y T)
    (b : TestCorrection v X' Y' T) : TestCorrection v (X + X') (Y + Y') T where
  integrable := a.integrable.add b.integrable
  change := by
    simp only [Pi.add_apply, intervalIntegral.integral_add a.integrable b.integrable, a.change,
      b.change]
    ring

open scoped Interval in
/-- Centering a weak reading on m allows either sign of the correction
weight a. Its rate includes the full cubic term from convection. -/
theorem WeakBalance.square_correction {a m : ℝ → ℝ} (test : WeakBalance v ψ A B T)
    (ht : 0 ≤ T) (cont : ContinuousOn ψ (Icc 0 T))
    (ha : AbsolutelyContinuousOnInterval a 0 T) (hm : AbsolutelyContinuousOnInterval m 0 T) :
    TestCorrection v (fun t y => a t * (⟪ψ t, y⟫_ℝ - m t)^2)
      (fun t y => deriv a t * (⟪ψ t, y⟫_ℝ - m t)^2 +
        2 * a t * (⟪ψ t, y⟫_ℝ - m t) * (⟪A t, y⟫_ℝ + B t y y - deriv m t)) T := by
  let z := fun t => ⟪ψ 0, v 0⟫_ℝ + (∫ s in (0 : ℝ)..t, ⟪A s, v s⟫_ℝ + B s (v s) (v s)) - m t
  have ac : AbsolutelyContinuousOnInterval z 0 T := by
    have init : AbsolutelyContinuousOnInterval (fun _ => ⟪ψ 0, v 0⟫_ℝ) 0 T :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    exact (init.add (test.integrable.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc)).sub hm
  have pairing (t : ℝ) (mem : t ∈ Icc 0 T) : z t = ⟪ψ t, v t⟫_ℝ - m t := by
    rw [test.endpoint cont mem]
  have prod := ha.fun_mul (ac.fun_mul ac)
  have eq : deriv (fun t => a t * (z t * z t)) =ᵐ[volume.restrict (Ι (0 : ℝ) T)]
      fun t => deriv a t * (⟪ψ t, v t⟫_ℝ - m t)^2 + 2 * a t * (⟪ψ t, v t⟫_ℝ - m t) *
        (⟪A t, v t⟫_ℝ + B t (v t) (v t) - deriv m t) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae ha.ae_differentiableAt,
      ae_restrict_of_ae hm.ae_differentiableAt,
      ae_restrict_of_ae test.integrable.ae_hasDerivAt_integral] with t mem da dm dr
    have hu := uIoc_subset_uIcc mem
    have dz : HasDerivAt z (⟪A t, v t⟫_ℝ + B t (v t) (v t) - deriv m t) t :=
      ((dr hu 0 left_mem_uIcc).const_add _).sub (dm hu).hasDerivAt
    rw [((da hu).hasDerivAt.fun_mul (dz.fun_mul dz)).deriv, pairing t (by rwa [← uIcc_of_le ht])]
    ring
  refine ⟨prod.intervalIntegrable_deriv.congr_ae eq, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict eq, prod.integral_deriv_eq_sub,
    pairing T (right_mem_Icc.mpr ht), pairing 0 (left_mem_Icc.mpr ht)]
  ring

/-- The joint bound need only hold on a certified region. This permits a
cubic term from a finite projection to be paid on a bounded error ball. -/
theorem EnergyTests.storage_corrected (tests : EnergyTests P v W u w R T)
    (test : WeakBalance v ψ A B T) (ht : 0 ≤ T) (cont : ContinuousOn ψ (Icc 0 T))
    (rate : IntervalIntegrable (fun t => ⟪A t, W t⟫_ℝ + B t (W t) (W t)) volume 0 T)
    (weight : StorageWeight p T) (hc : IntervalIntegrable c volume 0 T)
    (corr : TestCorrection v X Y T) {region : ℝ → Set H}
    (reach : ∀ᵐ t ∂volume.restrict (Icc 0 T), v t - W t ∈ region t)
    (joint : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V, P.lift x ∈ region t →
      P.storageRate (w t) (R t) (A t) (B t) (p t) (deriv p t) x +
        Y t (P.lift x + W t) ≤ c t) :
    ⟪ψ T, v T⟫_ℝ + p T * ‖v T - W T‖^2 + X T (v T) ≤
      testedCenter W ψ A B T + ⟪ψ 0, v 0 - W 0⟫_ℝ + p 0 * ‖v 0 - W 0‖^2 +
        X 0 (v 0) + ∫ t in (0 : ℝ)..T, c t := by
  have main := tests.storage_integral ht weight ((test.integrable.sub rate).add corr.integrable) hc
    (by
      filter_upwards [tests.traces, reach, joint] with t rep allowed h
      have lift : P.lift (u t - w t) = v t - W t := by rw [map_sub, rep.1, rep.2]
      have step := h (u t - w t) (by rwa [lift])
      unfold EnergyForms.storageRate at step
      dsimp only at step ⊢
      rw [lift, rep.2, sub_add_cancel] at step
      rw [lift]
      simp only [inner_sub_right, map_sub, LinearMap.sub_apply] at step ⊢
      linarith only [step])
  rw [intervalIntegral.integral_add (test.integrable.sub rate) corr.integrable, corr.change,
    intervalIntegral.integral_sub test.integrable rate] at main
  rw [test.endpoint cont (right_mem_Icc.mpr ht), testedCenter, inner_sub_right]
  linarith only [main]

theorem EnergyTests.storage (tests : EnergyTests P v W u w R T)
    (test : WeakBalance v ψ A B T) (ht : 0 ≤ T) (cont : ContinuousOn ψ (Icc 0 T))
    (rate : IntervalIntegrable (fun t => ⟪A t, W t⟫_ℝ + B t (W t) (W t)) volume 0 T)
    (weight : StorageWeight p T) (hc : IntervalIntegrable c volume 0 T)
    (joint : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : V,
      P.storageRate (w t) (R t) (A t) (B t) (p t) (deriv p t) x ≤ c t) :
    ⟪ψ T, v T⟫_ℝ ≤ testedCenter W ψ A B T + ⟪ψ 0, v 0 - W 0⟫_ℝ +
      p 0 * ‖v 0 - W 0‖^2 + ∫ t in (0 : ℝ)..T, c t := by
  have empty : TestCorrection v (fun _ _ => 0) (fun _ _ => 0) T :=
    ⟨intervalIntegrable_const, by simp⟩
  have bound := tests.storage_corrected test ht cont rate weight hc empty (region := fun _ => univ)
    (Filter.Eventually.of_forall fun _ => mem_univ _) (by
      filter_upwards [joint] with t step
      intro x _
      simpa using step x)
  simp only [add_zero] at bound
  exact (le_add_of_nonneg_right (mul_nonneg weight.terminal (sq_nonneg _))).trans bound

/-- The initial price can include a bound for the finite correction.
Retain both input distance and unused budget. -/
theorem storage_calibration {h k : H} {μ ε Q F C y : ℝ} (unit : ‖h‖ = 1)
    (bound : y ≤ F + ⟪μ • h, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖^2 + C) :
    y + ε * (μ / 2 - ε * Q) * ‖k - h‖^2 + ε * μ / 2 * (1 - ‖k‖^2) ≤ F + C := by
  have charge := calibration (k := k) (ε := ε) (μ := μ) (Q := Q) (loss := F + C - y)
    unit (by linarith only [bound])
  linarith only [charge]

/-- A localized cubic cost for the centered square of a tested coordinate. -/
theorem square_cubic_cost {a σ M : ℝ} {x χ : H} {B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (reach : ‖x‖ ≤ M) (strain : |B x x| ≤ σ * ‖x‖^2) :
    |2 * a * ⟪χ, x⟫_ℝ * B x x| ≤ 2 * |a| * ‖χ‖ * M * σ * ‖x‖^2 := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have control : |⟪χ, x⟫_ℝ| ≤ ‖χ‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left reach (norm_nonneg _))
  have pos := (norm_nonneg _).trans reach
  exact (mul_le_mul (mul_le_mul_of_nonneg_left control (by positivity : 0 ≤ 2 * |a|))
    strain (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The weight is smooth and nonnegative and vanishes at both ends.
Its rising part invalidates the weighted inequality for zero rate.
The energy is the square of the smooth trace 1 - 2t. -/
theorem storage_slope_obstruction :
    ∃ p E : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      Continuous E ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t ∧ 0 ≤ E t ∧ E t ≤ E 0) ∧
      (∫ t in (0 : ℝ)..1, deriv p t * E t) = -1 / 15 := by
  let p := fun t : ℝ => t^2 - t^3
  let E := fun t : ℝ => (1 - 2 * t)^2
  refine ⟨p, E, ContDiffOn.absolutelyContinuousOnInterval (by unfold p; fun_prop),
    by simp [p], by simp [p], by unfold E; fun_prop, ?_, ?_⟩
  · intro t ht
    refine ⟨sub_nonneg.mpr ?_, sq_nonneg _, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg t)]
    · unfold E
      linarith only [mul_le_mul_of_nonneg_left ht.2 ht.1]
  · have dp : deriv p = fun t => 2 * t - 3 * t^2 := by
      funext t
      apply HasDerivAt.deriv
      apply (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).pow 3)).congr_deriv
      norm_num
    rw [dp]
    have d (t : ℝ) : HasDerivAt (fun u => u^2 - 11 / 3 * u^3 + 5 * u^4 - 12 / 5 * u^5)
        ((2 * t - 3 * t^2) * E t) t := by
      have h := hasDerivAt_id' t
      apply ((((h.pow 2).sub ((h.pow 3).const_mul (11 / 3))).add
        ((h.pow 4).const_mul 5)).sub ((h.pow 5).const_mul (12 / 5))).congr_deriv
      unfold E
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (by apply Continuous.intervalIntegrable; unfold E; fun_prop)]
    norm_num

/-- Two coordinates share a unit input. Only x produces energy and only
y contributes to the reading. Arbitrary changes of direction are allowed. -/
def splitReadings : Set ℝ :=
  {z | ∃ x y : ℝ → ℝ,
    IntervalIntegrable (fun t => 2 * x t^2) volume 0 (1/2) ∧
    IntervalIntegrable (fun t => y t^2) volume 0 (1/2) ∧
    x 0^2 + y 0^2 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) (1/2), x t^2 + y t^2 ≤ 1 + ∫ s in (0 : ℝ)..t, 2 * x s^2) ∧
    z = ∫ s in (0 : ℝ)..(1/2), y s^2}

/-- The joint price 1/2 - t is exact. Allowing both production and
reading to charge the entire energy admits a strictly larger value. -/
theorem storage_split_strict :
    IsGreatest splitReadings (1/2) ∧
    ∃ E : ℝ → ℝ, Continuous E ∧ E 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), 0 ≤ E t ∧ E t = 1 + ∫ s in (0 : ℝ)..t, 2 * E s) ∧
      1/2 < ∫ s in (0 : ℝ)..(1/2), E s := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun _ => 0, fun _ => 1, intervalIntegrable_const, intervalIntegrable_const,
      by norm_num, ?_, ?_⟩
    · intro t _
      simp
    · simp
  · rintro _ ⟨x, y, hi, hj, init, energy, rfl⟩
    let p := fun t : ℝ => 1/2 - t
    have dp (t : ℝ) : deriv p t = -1 := ((hasDerivAt_id' t).const_sub _).deriv
    have wt : StorageWeight p (1/2) :=
      ⟨ContDiffOn.absolutelyContinuousOnInterval (by unfold p; fun_prop),
        Filter.Eventually.of_forall (fun t => by rw [dp]; norm_num), by simp [p]⟩
    have h := wt.integral (E := fun t => x t^2 + y t^2) (by norm_num) hi hj
      (intervalIntegrable_const (c := 0)) (by simpa only [init] using energy) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [dp]
        unfold p
        linarith only [mul_nonneg ht.1 (sq_nonneg (x t))])
    simpa [p, init] using h
  · let E := fun t : ℝ => Real.exp (2 * t)
    have cont : Continuous E := by unfold E; fun_prop
    have d (s : ℝ) : HasDerivAt E (2 * E s) s := by
      apply ((hasDerivAt_id' s).const_mul 2).exp.congr_deriv
      unfold E
      ring
    have eq (t : ℝ) : (∫ s in (0 : ℝ)..t, 2 * E s) = E t - E 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
        ((continuous_const.mul cont).intervalIntegrable _ _)
    have init : E 0 = 1 := by simp [E]
    refine ⟨E, cont, init, ?_, ?_⟩
    · intro t _
      rw [eq, init]
      exact ⟨(Real.exp_pos _).le, by ring⟩
    · have bound := eq (1/2)
      rw [intervalIntegral.integral_const_mul, init,
        show E (1/2) = Real.exp 1 by norm_num [E]] at bound
      linarith only [bound, Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.StorageWeight.integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.StorageWeight.integral

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.storage_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.storage_exact

/-- info: 'Navier.Shear.Nonlinear.TestCorrection.add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.TestCorrection.add

/-- info: 'Navier.Shear.Nonlinear.WeakBalance.square_correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakBalance.square_correction

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.storage_corrected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.storage_corrected

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.storage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.storage

/-- info: 'Navier.Shear.Nonlinear.storage_calibration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.storage_calibration

/-- info: 'Navier.Shear.Nonlinear.square_cubic_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.square_cubic_cost

/-- info: 'Navier.Shear.Nonlinear.storage_slope_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.storage_slope_obstruction

/-- info: 'Navier.Shear.Nonlinear.storage_split_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.storage_split_strict
