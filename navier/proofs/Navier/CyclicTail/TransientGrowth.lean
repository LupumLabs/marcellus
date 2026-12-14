import Navier.CyclicTail.TransientGrowthMetric
import Navier.CyclicTail.FiveCertificate

/-!
# Continuous transient growth in preconditioned time

Place the Rayleigh vector at the *middle* of the observation interval.
The gap from the upper numerical abscissa is a nonnegative quadratic form.
Near the witness its cost is bounded by a small constant plus a quadratic
in time, using only one application of the generator. Integrating this
estimate in both directions pays a cubic loss. No inverse or decay record
is needed.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "A" => atAmplitude 20
local notation "w" => Rayleigh.witness

private def gap (v : Lattice) : ℝ :=
  ⟪A v, v⟫_ℝ + 3849 / 100000 * ‖v‖ ^ 2

private theorem gap_bounds (v : Lattice) : 0 ≤ gap v ∧ gap v ≤ 2077 / 1000 * ‖v‖ ^ 2 := by
  have h := (floor_iff_radius (311547 / 1000000)).mp (by
    intro x
    convert five_floor x using 2
    norm_num) v
  unfold gap
  change 0 ≤ ⟪v + (20/6 : ℝ) • drift v, v⟫_ℝ + _ ∧
    ⟪v + (20/6 : ℝ) • drift v, v⟫_ℝ + _ ≤ _
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2, sq_nonneg ‖v‖]

private theorem gap_add (u v : Lattice) :
    gap (u + v) ≤ 33 * gap u + 33 / 32 * gap v := by
  have h := (gap_bounds ((32 : ℝ) • u - v)).1
  simp only [gap, map_sub, map_smul, map_add, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 32)] at h ⊢
  linarith only [h]

private def path (t : ℝ) : Lattice := NormedSpace.exp (t • (-A)) w

private theorem init : path 0 = w := by
  unfold path
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

private theorem ode (t : ℝ) : HasDerivAt path (-(A (path t))) t := by
  unfold path
  simpa [mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const' (-A) t).clm_apply (hasDerivAt_const t w)

private theorem ode_speed (t : ℝ) :
    HasDerivAt (fun s => A (path s)) (-(A (A (path t)))) t := by
  simpa only [Function.comp_def, map_neg] using (A).hasFDerivAt.comp_hasDerivAt t (ode t)

private def window : Set ℝ := Set.Icc (-(3 / 50)) (3 / 50)

private theorem center : 0 ∈ window := by norm_num [window]

/-- Linear integrating factors suffice on this short interval. -/
private theorem barriers (y : ℝ → Lattice) (dy : ∀ t, HasDerivAt y (-(A (y t))) t) :
    AntitoneOn (fun t => (1 - 2 / 25 * t) * ‖y t‖ ^ 2) window ∧
    MonotoneOn (fun t => (1 + 41 / 10 * t) * ‖y t‖ ^ 2) (Set.Icc (-(3 / 50)) 0) := by
  have d (b t : ℝ) :
      HasDerivAt (fun s => (1 + b * s) * ‖y s‖ ^ 2)
        (b * ‖y t‖ ^ 2 + (1 + b * t) * (-2 * ⟪A (y t), y t⟫_ℝ)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add 1).fun_mul
      (dy t).norm_sq).congr_deriv ?_
    rw [inner_neg_right, real_inner_comm (y t)]
    ring
  have hf (b : ℝ) (t : ℝ) :
      DifferentiableAt ℝ (fun s => (1 + b * s) * ‖y s‖ ^ 2) t := (d b t).differentiableAt
  constructor
  · simp only [sub_eq_add_neg, ← neg_mul]
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ =>
      (hf _ t).continuousAt.continuousWithinAt) (fun t _ =>
      (hf _ t).differentiableWithinAt) ?_
    intro t ht
    rw [(d _ t).deriv]
    have h : t ∈ window := interior_subset ht
    have e := (gap_bounds (y t)).1
    unfold gap at e
    linarith only [mul_nonneg (show 0 ≤ 1 + -(2 / 25) * t by linarith [h.2]) e,
      mul_le_mul_of_nonneg_right h.1 (sq_nonneg ‖y t‖), sq_nonneg ‖y t‖]
  · refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ =>
      (hf _ t).continuousAt.continuousWithinAt) (fun t _ =>
      (hf _ t).differentiableWithinAt) ?_
    intro t ht
    rw [(d _ t).deriv]
    have h : t ∈ Set.Icc (-(3 / 50)) 0 := interior_subset ht
    have e := (gap_bounds (y t)).2
    unfold gap at e
    linarith only [mul_le_mul_of_nonneg_left e
      (show 0 ≤ 1 + 41 / 10 * t by linarith [h.1]),
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg ‖y t‖), sq_nonneg ‖y t‖]

private theorem speed_near (t : ℝ) (ht : t ∈ window) :
    ‖deriv path t‖ ≤ 4 * ‖w‖ := by
  rw [(ode t).deriv, norm_neg]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Rayleigh.mass]
  obtain ⟨hf, hb⟩ := barriers _ ode_speed
  rcases le_total 0 t with h | h
  · have e := hf center ht h
    simp only [init] at e
    linarith only [e, speed, mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ‖A (path t)‖)]
  · have e := hb ⟨ht.1, h⟩ (by norm_num : (0 : ℝ) ∈ Set.Icc (-(3 / 50)) 0) h
    simp only [init] at e
    linarith only [e, speed, mul_le_mul_of_nonneg_right ht.1 (sq_nonneg ‖A (path t)‖)]

private theorem gap_near (t : ℝ) (ht : t ∈ window) :
    gap (path t) ≤ (1 / 4500 + 343 / 10 * t ^ 2) * ‖w‖ ^ 2 := by
  have diff := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (ode t).differentiableAt) speed_near center ht
  rw [init, sub_zero, Real.norm_eq_abs] at diff
  have b := pow_le_pow_left₀ (norm_nonneg _) diff 2
  rw [mul_pow, mul_pow, sq_abs] at b
  have s := gap_add w (path t - w)
  rw [add_sub_cancel, show gap w = -104239963674 + 3849 / 100000 * ‖w‖ ^ 2 by
    rw [gap, energy]] at s
  have h := (gap_bounds (path t - w)).2
  rw [Rayleigh.mass] at b s ⊢
  linarith only [s, h, b, sq_nonneg t]

private def comparison (t : ℝ) : ℝ :=
  (1 - 153 / 2000 * t) * ‖path t‖ ^ 2 + (t / 2000 + 23 * t ^ 3) * ‖w‖ ^ 2

private theorem comparison_mono : MonotoneOn comparison window := by
  have d (t : ℝ) :
      HasDerivAt comparison
        (-153 / 2000 * ‖path t‖ ^ 2 + (1 - 153 / 2000 * t) * (-2 * ⟪A (path t), path t⟫_ℝ)
          + (1 / 2000 + 69 * t ^ 2) * ‖w‖ ^ 2) t := by
    have dt := hasDerivAt_id' t
    refine (((dt.const_mul (153 / 2000)).const_sub 1 |>.fun_mul (ode t).norm_sq).add
      (((dt.div_const 2000).add ((dt.pow 3).const_mul 23)).mul_const (‖w‖ ^ 2))).congr_deriv ?_
    rw [inner_neg_right, real_inner_comm (path t)]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ =>
    (d t).continuousAt.continuousWithinAt) (fun t _ =>
    (d t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(d t).deriv]
  have h : t ∈ window := interior_subset ht
  have e := gap_near t h
  have g := (gap_bounds (path t)).1
  unfold gap at e g
  linarith only [mul_le_mul_of_nonneg_right h.2 (sq_nonneg ‖path t‖),
    mul_le_mul_of_nonneg_right h.1 g, e, sq_nonneg ‖path t‖, sq_nonneg ‖w‖,
    mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)]

/-- A rational test for any proposed gain at time 2h. -/
theorem gain_test {h c : ℝ} (hh : 0 ≤ h) (hu : h ≤ 3 / 50)
    (test : (1 - 153 / 2000 * h) * c ^ 2 <
      1 + 153 / 2000 * h - (h / 1000 + 46 * h ^ 3) * (1 + 2 / 25 * h)) :
    c < ‖NormedSpace.exp ((2 * h) • (-A))‖ := by
  have hm : -h ∈ window := ⟨by linarith, by linarith⟩
  have hp : h ∈ window := ⟨by linarith, hu⟩
  have e := (barriers path ode).1 hm center (by linarith)
  simp only [init, mul_zero, sub_zero, one_mul, mul_neg, sub_neg_eq_add] at e
  have pos : 0 < ‖path (-h)‖ ^ 2 := by
    by_contra! bad
    rw [Rayleigh.mass] at e
    linarith only [e, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1 + 2 / 25 * h by positivity) bad]
  have study := comparison_mono hm hp (by linarith)
  unfold comparison at study
  have eq : (NormedSpace.exp ((2 * h) • (-A))) (path (-h)) = path h := by
    have hc : Commute ((2 * h) • (-A)) ((-h) • (-A)) :=
      ((Commute.refl (-A)).smul_left _).smul_right _
    unfold path
    change (NormedSpace.exp ((2 * h) • (-A)) * NormedSpace.exp ((-h) • (-A))) w = _
    have split := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])
    rw [← split, ← add_smul,
      show 2 * h + -h = h by ring]
  by_contra! bad
  have b := ((NormedSpace.exp ((2 * h) • (-A))).le_opNorm (path (-h))).trans
    (mul_le_mul_of_nonneg_right bad (norm_nonneg _))
  rw [eq] at b
  have b₂ := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow] at b₂
  linarith only [study, mul_lt_mul_of_pos_right test pos,
    mul_le_mul_of_nonneg_left b₂ (show 0 ≤ 1 - 153 / 2000 * h by linarith),
    mul_le_mul_of_nonneg_left e (show 0 ≤ h / 1000 + 46 * h ^ 3 by positivity)]

/-- Unconditional continuous gain at a positive time on the full lattice. -/
theorem amplification :
    100168 / 100000 < ‖NormedSpace.exp ((1 / 15 : ℝ) • (-A))‖ := by
  rw [show (1 / 15 : ℝ) = 2 * (1 / 30) by norm_num]
  exact gain_test (by norm_num) (by norm_num) (by norm_num)

/-- The operator norm remains above one throughout a nontrivial interval.
The initial input is allowed to depend on the observation time. -/
theorem growth_interval {t : ℝ} (ht : 0 < t) (hu : t ≤ 11 / 100) :
    1 < ‖NormedSpace.exp (t • (-A))‖ := by
  rw [show t = 2 * (t / 2) by ring]
  refine gain_test (by positivity) (by linarith) ?_
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hu 2) ht.le
  linarith only [ht, e, mul_le_mul_of_nonneg_right hu ht.le,
    mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le 3)]

/-- This obstruction applies to any exponential envelope, including envelopes
obtained without a quadratic renorming. -/
theorem prefactor_test {h c C ρ : ℝ} (hh : 0 ≤ h) (hu : h ≤ 3 / 50) (hc : 0 ≤ c)
    (test : (1 - 153 / 2000 * h) * c ^ 2 <
      1 + 153 / 2000 * h - (h / 1000 + 46 * h ^ 3) * (1 + 2 / 25 * h))
    (bound : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • (-A))‖ ≤ C * Real.exp (-(ρ * t))) :
    c * (1 + ρ * (2 * h)) < C := by
  have b := (gain_test hh hu test).trans_le (bound _ (by positivity))
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (by rw [add_comm]; exact Real.add_one_le_exp _) hc) b

theorem prefactor_twentieth {C : ℝ}
    (bound : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • (-A))‖ ≤
      C * Real.exp (-((1 / 20) * t))) :
    10059 / 10000 < C := by
  have b := prefactor_test (h := 1 / 20) (c := 10009 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) bound
  linarith only [b]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gain_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gain_test

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.amplification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.amplification

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.prefactor_twentieth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.prefactor_twentieth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.growth_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.growth_interval
