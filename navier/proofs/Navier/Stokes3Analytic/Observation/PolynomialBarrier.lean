import Navier.Stokes3Analytic.Continuation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A rational comparison envelope for a finite polynomial majorant of the residual. -/

namespace Navier.Stokes3Analytic.Observation.PolynomialBarrier

open Set Filter Topology Continuation

/-- Nonnegative monomial majorants are added before the time comparison. -/
noncomputable def residual (S : Finset ℕ) (δ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ q ∈ S, δ q * t ^ q

theorem continuous_residual (S : Finset ℕ) (δ : ℕ → ℝ) : Continuous (residual S δ) := by
  unfold residual
  fun_prop

private noncomputable def monomial (α δ : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  δ * t ^ (q + 1) / (((q : ℝ) + 1) * (1 - α * t / ((q : ℝ) + 2)))

/-- Geometric bound with denominator `1 - α t / (q + 2)` for each selected degree `q`. -/
noncomputable def envelope (α : ℝ) (S : Finset ℕ) (δ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ q ∈ S, monomial α (δ q) q t

theorem envelope_zero (α : ℝ) (S : Finset ℕ) (δ : ℕ → ℝ) : envelope α S δ 0 = 0 := by
  simp [envelope, monomial]

private theorem denominator_pos {α t T : ℝ} {q : ℕ} (rate_nonneg : 0 ≤ α)
    (time_le : t ≤ T) (denominator : 0 < 1 - α * T / ((q : ℝ) + 2)) :
    0 < 1 - α * t / ((q : ℝ) + 2) :=
  denominator.trans_le (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left time_le rate_nonneg) (by positivity)) _)

private noncomputable def excess (α δ : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  δ * t ^ q * (α * t / ((q : ℝ) + 2)) ^ 2 /
    (((q : ℝ) + 1) * (1 - α * t / ((q : ℝ) + 2)) ^ 2)

private theorem hasDerivAt_monomial {α δ t : ℝ} {q : ℕ}
    (denominator : 0 < 1 - α * t / ((q : ℝ) + 2)) :
    HasDerivAt (monomial α δ q) (α * monomial α δ q t + δ * t ^ q + excess α δ q t) t := by
  have numerator := (hasDerivAt_pow (q + 1) t).const_mul δ
  have affine := ((((hasDerivAt_id t).const_mul α).div_const ((q : ℝ) + 2)).const_sub 1)
    |>.const_mul ((q : ℝ) + 1)
  have nonzero : ((q : ℝ) + 1) * (1 - α * t / ((q : ℝ) + 2)) ≠ 0 :=
    ne_of_gt (mul_pos (by positivity) denominator)
  refine (numerator.fun_div affine nonzero).congr_deriv ?_
  have a : (q : ℝ) + 1 ≠ 0 := by positivity
  have b : 0 < (q : ℝ) + 2 := by positivity
  have cap : α * t / ((q : ℝ) + 2) < 1 := by linarith
  have c : 0 < (q : ℝ) + 2 - α * t := by
    have := (div_lt_iff₀ b).mp cap
    linarith
  simp only [id, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, monomial, excess]
  rw [pow_succ]
  field_simp [a, b.ne', c.ne', denominator.ne']
  ring

/-- The rational envelope is a differentiable supersolution wherever its denominators are
positive and the degree weights and evaluation time are nonnegative. -/
theorem hasDerivAt_envelope {α t : ℝ} {S : Finset ℕ} {δ : ℕ → ℝ} (time : 0 ≤ t)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - α * t / ((q : ℝ) + 2)) :
    HasDerivAt (envelope α S δ) (deriv (envelope α S δ) t) t ∧
      α * envelope α S δ t + residual S δ t ≤ deriv (envelope α S δ) t := by
  have derivative := HasDerivAt.fun_sum (u := S) fun q hq =>
    hasDerivAt_monomial (δ := δ q) (denominators q hq)
  change HasDerivAt (envelope α S δ) _ t at derivative
  rw [derivative.deriv]
  refine ⟨derivative, ?_⟩
  rw [envelope, residual, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q hq => le_add_of_nonneg_right (by
    have := nonneg q hq
    unfold excess
    positivity)

/-- On the closed time window the envelope is nondecreasing. -/
theorem envelope_mono {α T : ℝ} {S : Finset ℕ} {δ : ℕ → ℝ} (rate_nonneg : 0 ≤ α)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - α * T / ((q : ℝ) + 2)) :
    MonotoneOn (envelope α S δ) (Icc 0 T) := by
  intro x hx y hy order
  unfold envelope
  refine Finset.sum_le_sum fun q hq => ?_
  have hp := denominator_pos rate_nonneg hy.2 (denominators q hq)
  have denominator_order : ((q : ℝ) + 1) * (1 - α * y / ((q : ℝ) + 2)) ≤
      ((q : ℝ) + 1) * (1 - α * x / ((q : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left order rate_nonneg) (by positivity)) _)
      (by positivity)
  unfold monomial
  have hδ := nonneg q hq
  have hx0 := hx.1
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hp)
    denominator_order).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 order _) hδ) (by positivity))

/-- A continuous radius with zero initial allowance stays below the rational envelope if the
right Dini slope bound holds below `b` and the envelope passes the strict endpoint check. -/
theorem le_envelope {α T b : ℝ} {S : Finset ℕ} {δ : ℕ → ℝ} {R : ℝ → ℝ}
    (rate_nonneg : 0 ≤ α) (time : 0 ≤ T) (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - α * T / ((q : ℝ) + 2))
    (check : envelope α S δ T < b) (continuous : ContinuousOn R (Icc 0 T)) (initial : R 0 ≤ 0)
    (slope_bound : ∀ x ∈ Ico 0 T, R x < b → ∀ a, α * R x + residual S δ x < a →
      ∃ᶠ z in 𝓝[>] x, slope R x z < a) :
    ∀ x ∈ Icc 0 T, R x ≤ envelope α S δ x ∧ R x < b := by
  set B := envelope α S δ
  set Q := fun x => min (R x) b
  let F := fun x => if R x < b then α * R x + residual S δ x else 0
  have Q_cont : ContinuousOn Q (Icc 0 T) := (continuous_id.min continuous_const).comp_continuousOn continuous
  have Q_slope : ∀ x ∈ Ico 0 T, ∀ a, F x < a → ∃ᶠ z in 𝓝[>] x, slope Q x z < a := by
    intro x inside a above
    by_cases below : R x < b
    · have hq : α * R x + residual S δ x < a := by simpa [F, below] using above
      have within : ContinuousWithinAt R (Icc x T) x :=
        (continuous x (Ico_subset_Icc_self inside)).mono (Icc_subset_Icc_left inside.1)
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE inside.2] at within
      have near : ∀ᶠ z in 𝓝[>] x, R z < b :=
        nhdsWithin_mono _ Ioi_subset_Ici_self (within (Iio_mem_nhds below))
      refine ((slope_bound x inside below a hq).and_eventually near).mono fun z hz => ?_
      simpa only [slope_def_field, Q, min_eq_left hz.2.le, min_eq_left below.le] using hz.1
    · have positive : 0 < a := by simpa [F, below] using above
      refine ((eventually_mem_nhdsWithin (s := Ioi x) (a := x)).mono fun z hz => ?_).frequently
      rw [slope_def_field, show Q x = b from min_eq_right (not_lt.mp below)]
      exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _))
        (sub_nonneg.mpr (le_of_lt hz))).trans_lt positive
  have derivative : ∀ x ∈ Icc 0 T, HasDerivAt B (deriv B x) x ∧
      α * B x + residual S δ x ≤ deriv B x := fun x hx =>
    hasDerivAt_envelope hx.1 nonneg fun q hq => denominator_pos rate_nonneg hx.2 (denominators q hq)
  have mono := envelope_mono rate_nonneg nonneg denominators
  have upper : ∀ x ∈ Icc 0 T, B x ≤ B T := fun x hx => mono hx ⟨time, le_rfl⟩ hx.2
  let E := fun x => Real.exp ((α + 1) * (x - T))
  have E_pos (x : ℝ) : 0 < E x := Real.exp_pos _
  have E_le (x : ℝ) (hx : x ≤ T) : E x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))
  have E_derivative (x : ℝ) : HasDerivAt E (E x * (α + 1)) x := by
    simpa only [E, id, mul_one] using (((hasDerivAt_id x).sub_const T).const_mul (α + 1)).exp
  have perturb (η : ℝ) (η_pos : 0 < η) (η_small : η < b - B T) :
      ∀ x ∈ Icc 0 T, Q x ≤ B x + η * E x := by
    have pert_derivative (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivAt (fun y => B y + η * E y)
        (deriv B x + η * (E x * (α + 1))) x :=
      (derivative x hx).1.add ((E_derivative x).const_mul η)
    refine fun x hx => image_le_of_liminf_slope_right_lt_deriv_boundary' Q_cont Q_slope
      (B := fun y => B y + η * E y) (B' := fun y => deriv B y + η * (E y * (α + 1)))
      ?_ (fun y hy => (pert_derivative y hy).continuousAt.continuousWithinAt)
      (fun y hy => (pert_derivative y (Ico_subset_Icc_self hy)).hasDerivWithinAt) ?_ hx
    · have hQ : Q 0 ≤ 0 := (min_le_left _ _).trans initial
      rw [show B 0 = 0 from envelope_zero α S δ, zero_add]
      exact hQ.trans (mul_nonneg η_pos.le (E_pos 0).le)
    · intro y hy touching
      have hy' := Ico_subset_Icc_self hy
      have bump := mul_le_of_le_one_right η_pos.le (E_le y hy.2.le)
      have low : Q y < b := by rw [touching]; linarith [upper y hy']
      have Rlow := (min_lt_iff.mp low).resolve_right (lt_irrefl b)
      have value : R y = B y + η * E y := (min_eq_left Rlow.le).symm.trans touching
      change (if R y < b then α * R y + residual S δ y else 0) < _
      rw [if_pos Rlow, value]
      nlinarith [(derivative y hy').2, mul_pos η_pos (E_pos y)]
  intro x hx
  have gap : 0 < (b - B T) / 2 := by linarith
  have bounded : Q x ≤ B x := by
    refine le_of_forall_pos_le_add fun ε ε_pos => ?_
    have η_pos := lt_min ε_pos gap
    have η_small : min ε ((b - B T) / 2) < b - B T := by
      linarith [min_le_right ε ((b - B T) / 2)]
    have bump := mul_le_of_le_one_right η_pos.le (E_le x hx.2)
    exact (perturb _ η_pos η_small x hx).trans (by linarith [min_le_left ε ((b - B T) / 2)])
  have low : Q x < b := bounded.trans_lt ((upper x hx).trans_lt check)
  have Rlow := (min_lt_iff.mp low).resolve_right (lt_irrefl b)
  exact ⟨(min_eq_left Rlow.le).symm.trans_le bounded, Rlow⟩

/-- Use the original continuation polynomial with the finite residual majorant at time `x`. -/
theorem le_envelope_of_polynomial {nu D V T b : ℝ} {S : Finset ℕ} {δ : ℕ → ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (damping : 0 ≤ D) (velocity : 0 ≤ V) (time : 0 ≤ T)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - rate nu D V b * T / ((q : ℝ) + 2))
    (check : envelope (rate nu D V b) S δ T < b) (continuous : ContinuousOn R (Icc 0 T))
    (initial : R 0 ≤ 0) (radius_nonneg : ∀ x ∈ Ico 0 T, 0 ≤ R x)
    (slope_bound : ∀ x ∈ Ico 0 T, ∀ a, polynomial nu D V (residual S δ x) (R x) < a →
      ∃ᶠ z in 𝓝[>] x, slope R x z < a) :
    ∀ x ∈ Icc 0 T, R x ≤ envelope (rate nu D V b) S δ x ∧ R x < b :=
  le_envelope (rate_nonneg viscous damping) time nonneg denominators check continuous initial
    fun x hx below a above => slope_bound x hx a
      ((polynomial_le viscous velocity (radius_nonneg x hx) below.le).trans_lt above)

end Navier.Stokes3Analytic.Observation.PolynomialBarrier

/-- info: 'Navier.Stokes3Analytic.Observation.PolynomialBarrier.hasDerivAt_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.PolynomialBarrier.hasDerivAt_envelope

/-- info: 'Navier.Stokes3Analytic.Observation.PolynomialBarrier.le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.PolynomialBarrier.le_envelope

/-- info: 'Navier.Stokes3Analytic.Observation.PolynomialBarrier.le_envelope_of_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.PolynomialBarrier.le_envelope_of_polynomial
