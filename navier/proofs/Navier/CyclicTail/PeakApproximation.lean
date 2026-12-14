import Navier.Analysis.EulerPowers
import Navier.Analysis.FiniteEnvelope
import Navier.CyclicTail.PeakNorm
import Navier.CyclicTail.PeakRigidity

/-!
# Sharp cost of finite quadratic envelopes

Two strings of Euler powers suffice. An adjacent pair of opposite steps
contracts in the original norm, and a long run of either sign does too.
Convexity and the Euler limit then give contraction for every exact gain.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Navier.Analysis ContinuousLinearMap Filter
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

private def generator (a : ℝ) : Op :=
  (-(19 / 20) : ℝ) • (1 : Op) + (-a / 6) • drift

private theorem gain_exp (t a : ℝ) :
    gainMap t a = NormedSpace.exp (t • generator a) := by
  have scalar (c : ℝ) : NormedSpace.exp (c • (1 : Op)) = Real.exp c • (1 : Op) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one, NormedSpace.algebraMap_exp_comm]
  rw [gainMap_factor, generator, smul_add, smul_smul, smul_smul,
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.one_left _).smul_left _)
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top]),
    scalar, smul_mul_assoc, one_mul, mul_comm t (-(19 / 20)), ← mul_div_assoc, mul_neg]

private def endpoint (b : Bool) : ℝ := if b then 20 else -20

private def step (h : ℝ) (b : Bool) : Op := 1 + h • generator (endpoint b)

/-- The mixed product loses its linear drift term. -/
private theorem mixed_eq (h : ℝ) (b : Bool) :
    step h (!b) * step h b =
      ((1 - 19 / 20 * h) ^ 2 : ℝ) • (1 : Op) -
      ((h * (20 / 6)) ^ 2 : ℝ) • (drift * drift) := by
  cases b <;> simp only [step, generator, endpoint, Bool.not_true, Bool.not_false,
    if_true, Bool.false_eq_true, if_false, smul_add, smul_smul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] <;> module

private theorem mixed_le {h : ℝ} (pos : 0 ≤ h) (small : h ≤ 1 / 1000) (b : Bool) :
    ‖step h (!b) * step h b‖ ≤ 1 := by
  rw [mixed_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]
  have cap := DynamicMargin.drift_cap
  have square : ‖drift * drift‖ ≤ 8 * 8 :=
    (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) cap)
  have unit : ‖(1 : Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine (add_le_add (mul_le_mul_of_nonneg_left unit (sq_nonneg _))
    (mul_le_mul_of_nonneg_left square (sq_nonneg _))).trans ?_
  nlinarith [mul_nonneg pos (sub_nonneg.mpr small)]

private theorem interpolate {p : Lattice → ℝ}
    (add : ∀ x y, p (x + y) ≤ p x + p y)
    (smul : ∀ c : ℝ, ∀ x, p (c • x) = |c| * p x)
    {h : ℝ} (ends : ∀ b x, p (step h b x) ≤ p x)
    {a : ℝ} (ha : |a| ≤ 20) (x : Lattice) :
    p ((1 + h • generator a : Op) x) ≤ p x := by
  let u := (20 + a) / 40
  have hu : 0 ≤ u := by unfold u; linarith [(abs_le.mp ha).1]
  have hv : 0 ≤ 1 - u := by unfold u; linarith [(abs_le.mp ha).2]
  have eq : (1 + h • generator a : Op) = u • step h true + (1 - u) • step h false := by
    simp only [step, endpoint, generator, u, if_true, Bool.false_eq_true, if_false]
    module
  rw [eq, add_apply, smul_apply, smul_apply]
  refine (add _ _).trans ?_
  rw [smul, smul, abs_of_nonneg hu, abs_of_nonneg hv]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ends true x) hu)
    (mul_le_mul_of_nonneg_left (ends false x) hv)).trans_eq (by ring)

/-- At most 2n pieces, with the identity shared between the two strings. -/
def eulerFamily (n : ℕ) : Bool × Fin n → Op :=
  powerFamily (step (7 / 10 / n)) n

private theorem endpoint_norm (t : ℝ) (b : Bool) :
    ‖gainMap t (endpoint b)‖ = ‖weightedFlow t‖ := by
  have h : |endpoint b| = 20 := by cases b <;> norm_num [endpoint]
  rw [gainMap, family_norm, h, show t * 20 / 20 = t by ring]
  simp

private theorem generator_cap (b : Bool) : ‖generator (endpoint b)‖ ≤ 28 := by
  have h : |endpoint b| = 20 := by cases b <;> norm_num [endpoint]
  unfold generator
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_neg, h]
  norm_num
  linarith only [DynamicMargin.drift_cap, show ‖(1 : Op)‖ ≤ 1 from ContinuousLinearMap.norm_id_le]

private theorem local_budget (b : Bool) {h : ℝ} (small : h ≤ 1 / 1000) :
    (7 / 10 * ‖generator (endpoint b)‖) ^ 2 / 2 *
      Real.exp (h * ‖generator (endpoint b)‖) ≤ 206 := by
  have cap := generator_cap b
  have exponent : h * ‖generator (endpoint b)‖ ≤ 28 / 1000 :=
    (mul_le_mul small cap (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have exp := (Real.exp_le_exp.mpr exponent).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left cap
      (by norm_num : (0 : ℝ) ≤ 7 / 10)) 2) (by norm_num)) exp
    (Real.exp_pos _).le (by positivity)).trans ?_
  norm_num

/-- Once the Euler error fits within the terminal slack, the envelope
contracts in continuous time and approximates the least gauge uniformly
on the unit ball. -/
theorem eulerFamily_spec (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {n : ℕ} [nonzero : NeZero n] (small : 7 / 10 / (n : ℝ) ≤ 1 / 1000)
    {ε : ℝ} (hε : 0 ≤ ε) (slack : ε ≤ 1 - ‖weightedFlow (7 / 10)‖)
    (budget : peak * (peak + ε) * 206 / n ≤ ε) :
    PeakGauge (envelope (eulerFamily n)) (peak + ε) ∧
    ∀ x, orbitGauge x ≤ envelope (eulerFamily n) x ∧
      envelope (eulerFamily n) x ≤ orbitGauge x + ε * ‖x‖ := by
  let h : ℝ := 7 / 10 / n
  have hn : 0 < n := NeZero.pos n
  have pos : 0 < h := by unfold h; positivity
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  have hp : 0 ≤ peak := zero_le_one.trans (large_peak bound).le
  have error (b : Bool) (k : ℕ) (hk : k ≤ n) :
      ‖step h b ^ k - gainMap (k * h) (endpoint b)‖ ≤ ε := by
    rw [gain_exp]
    refine euler_powers_of_bounded (generator (endpoint b)) (7 / 10) (by norm_num) hn hp hε
      (fun i _ => ?_) ?_ hk
    · rw [← gain_exp, endpoint_norm]
      exact bound _ (by positivity)
    · exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (local_budget b small) (by positivity))
        (by positivity : (0 : ℝ) ≤ n)).trans budget
  have last (b : Bool) : ‖step h b ^ n‖ ≤ 1 := by
    have err := error b n le_rfl
    rw [show (n : ℝ) * h = 7 / 10 by unfold h; field_simp] at err
    refine (norm_le_norm_sub_add _ (gainMap (7 / 10) (endpoint b))).trans ?_
    rw [endpoint_norm]
    linarith only [err, slack]
  have comm (b : Bool) : Commute (step h (!b)) (step h b) := by
    change step h (!b) * step h b = step h b * step h (!b)
    rw [mixed_eq]
    simpa only [Bool.not_not] using (mixed_eq h (!b)).symm
  let F := eulerFamily n
  have contract (t a : ℝ) (ht : 0 ≤ t) (ha : |a| ≤ 20) (x : Lattice) :
      envelope F (gainMap t a x) ≤ envelope F x := by
    rw [gain_exp]
    exact contract_exp_of_euler _ (envelope_continuous F) (envelope_add F) (envelope_smul F)
      _ pos (interpolate (envelope_add F) (envelope_smul F)
        (envelope_step _ last comm (mixed_le pos.le small)) ha) t ht x
  have lower : ∀ x, ‖x‖ ≤ envelope F x := powerFamily_lower _ n
  have upper (x : Lattice) : envelope F x ≤ orbitGauge x + ε * ‖x‖ := by
    apply envelope_le
    rintro ⟨b, k, hk⟩
    let G := gainMap (k * h) (endpoint b)
    have close : ‖(step h b ^ k - G) x‖ ≤ ε * ‖x‖ :=
      le_of_opNorm_le _ (error b k hk.le) x
    rw [sub_apply] at close
    have exactGain : ‖G x‖ ≤ orbitGauge x :=
      gainMap_le_orbitGauge terminal (by positivity) (by cases b <;> norm_num [endpoint]) x
    rw [add_comm]
    exact (norm_le_norm_sub_add _ (G x)).trans (add_le_add close exactGain)
  refine ⟨⟨lower, fun x => ?_, envelope_add F, envelope_smul F, contract⟩,
    fun x => ⟨orbitGauge_minimal lower contract x, upper x⟩⟩
  rw [add_mul]
  exact (upper x).trans (add_le_add (orbitGauge_spec terminal |>.upper x) le_rfl)

/-- Every sufficiently fine mesh works, including for intermediate amplitudes. -/
theorem eventually_eulerFamily (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {C : ℝ} (cost : peak < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], PeakGauge (envelope (eulerFamily n)) C := by
  let ε := min (C - peak) (1 - ‖weightedFlow (7 / 10)‖)
  have pos : 0 < ε := lt_min (sub_pos.mpr cost) (sub_pos.mpr terminal)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (7 / 10 : ℝ)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 1000),
    (tendsto_const_div_atTop_nhds_zero_nat (peak * (peak + ε) * 206)).eventually_lt_const pos]
    with n small budget inst
  have h := (eulerFamily_spec terminal small.le pos.le (min_le_right _ _) budget.le).1
  have bound : peak + ε ≤ C := by linarith only [show ε ≤ C - peak from min_le_left _ _]
  exact { h with
    upper := fun x => (h.upper x).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg x)) }

/-- Attainment matters. A countable supremum need not have an active piece. -/
def QuadraticMaximum (p : Lattice → ℝ) (ι : Type*) : Prop :=
  ∃ M : ι → Op, ∀ x, IsGreatest (Set.range fun i => ⟪x, M i x⟫_ℝ) (p x ^ 2)

theorem envelope_quadratic {ι : Type*} [indices : Fintype ι] [nonempty : Nonempty ι] (F : ι → Op) :
    QuadraticMaximum (envelope F) ι := by
  let M (i : ι) := adjoint (F i) * F i
  have eq (x : Lattice) (i : ι) : ⟪x, M i x⟫_ℝ = ‖F i x‖ ^ 2 := by
    unfold M
    rw [mul_apply_eq_comp, adjoint_inner_right, real_inner_self_eq_norm_sq]
  refine ⟨M, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := envelope_attained F x
    exact ⟨i, (eq x i).trans (congrArg (· ^ 2) hi.symm)⟩
  · rintro _ ⟨i, rfl⟩
    exact (eq x i).trans_le (pow_le_pow_left₀ (norm_nonneg _) (le_envelope F i x) 2)

theorem PeakGauge.strict_of_quadratic {p : Lattice → ℝ} {C : ℝ} (h : PeakGauge p C)
    (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {ι : Type*} [countable : Countable ι] (repr : QuadraticMaximum p ι) : peak < C := by
  apply h.peak_le.lt_of_ne
  rintro rfl
  have sharp : SharpGauge p := ⟨h.lower, h.upper, fun t ht => h.contract t 20 ht (by norm_num)⟩
  obtain ⟨M, active⟩ := repr
  obtain ⟨y, _, gap⟩ := sharp.quadratic_gap terminal M fun i x => (active x).2 ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := (active y).1
  exact (gap i).ne hi

/-- Finite quadratic maxima have exactly the open ray of feasible costs.
In contrast, the full orbit gauge is feasible at the endpoint. -/
theorem finite_quadratic_iff (terminal : ‖weightedFlow (7 / 10)‖ < 1) (C : ℝ) :
    (∃ (p : Lattice → ℝ) (ι : Type), Finite ι ∧ PeakGauge p C ∧ QuadraticMaximum p ι) ↔
      peak < C := by
  constructor
  · rintro ⟨p, ι, fin, h, repr⟩
    exact h.strict_of_quadratic terminal repr
  · intro cost
    obtain ⟨n, hn, h⟩ := (Nat.eventually_pos.and (eventually_eulerFamily terminal cost)).exists
    letI : NeZero n := ⟨hn.ne'⟩
    exact ⟨_, _, inferInstanceAs (Finite (Bool × Fin n)), h, envelope_quadratic (eulerFamily n)⟩

/-- A sufficient size bound using only the upper observations. No lower
witness, singular gap or numerical evaluation of Euler powers is needed. -/
theorem PeakNodes.euler_bound (h : PeakNodes) {n : ℕ} [nonzero : NeZero n] (size : 400000 ≤ n) :
    PeakGauge (envelope (eulerFamily n)) (1017 / 1000) := by
  have terminal : ‖weightedFlow (7 / 10)‖ < 1 := h.terminal.trans_lt (by norm_num)
  have hn : (400000 : ℝ) ≤ n := by exact_mod_cast size
  have pos : (0 : ℝ) < n := by linarith only [hn]
  have cap : peak ≤ 10164 / 10000 := h.upper.trans (peak_rounding.2.le.trans (by norm_num))
  have upper : peak + 6 / 10000 ≤ 1017 / 1000 := by linarith only [cap]
  have small : 7 / 10 / (n : ℝ) ≤ 1 / 1000 := (div_le_iff₀ pos).mpr (by linarith only [hn])
  have slack : 6 / 10000 ≤ 1 - ‖weightedFlow (7 / 10)‖ := by linarith only [h.terminal]
  have budget : peak * (peak + 6 / 10000) * 206 / n ≤ 6 / 10000 := by
    obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
    have hp := large_peak bound
    apply (div_le_iff₀ pos).mpr
    have prod := mul_le_mul cap upper (by linarith only [hp]) (by norm_num)
    linarith only [prod, hn]
  have spec := (eulerFamily_spec terminal small (by norm_num) slack budget).1
  exact { spec with
    upper := fun x => (spec.upper x).trans (mul_le_mul_of_nonneg_right upper (norm_nonneg x)) }

/-- The existing upper observations alone separate a finite envelope
from every single common quadratic metric at the same decay rate. -/
theorem PeakNodes.envelope_gap (h : PeakNodes) :
    (∃ (p : Lattice → ℝ) (ι : Type), Finite ι ∧ PeakGauge p (1017 / 1000) ∧
      QuadraticMaximum p ι) ∧
    ∀ {M : Op} {m b : ℝ}, CommonMetric M m b (1 / 20) → 513 / 500 < Real.sqrt (b / m) := by
  exact ⟨⟨_, Bool × Fin 400000, inferInstance, h.euler_bound (n := 400000) le_rfl,
    envelope_quadratic _⟩, fun metric => (h.metric_gap metric).2⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.finite_quadratic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.finite_quadratic_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.envelope_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.envelope_gap

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound
