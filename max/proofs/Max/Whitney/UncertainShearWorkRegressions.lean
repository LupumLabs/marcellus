import Max.Whitney.UncertainShearWork

/-! Sharp moving-branch budgets and the small-coefficient obstruction on
actual quadratic shear parents. Distances below use the product max metric. -/

namespace Max.UncertainShearWorkRegressions

open MeasureTheory Set Max.UncertainShearWork
open Max.CoalescingOwnership (shearChart shearInverse shearReference Point)

set_option autoImplicit false

noncomputable section

/-- The full-parent energy of the unit mode is two for either shear. -/
theorem unit_parent_energy {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ _ in shearChart h '' shearReference, (1 : ℝ)) = 2 := by
  have work := overlap_integral (m := fun _ => 1) hh hh continuous_const (by simp)
  simpa [overlap, ← two_mul] using work

/-- One bound covers the contact and every pair of moving roots. -/
theorem unit_normalized_bound (offset : ℝ) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) (1 / 4)) :
    quadraticExcess offset 1 η / 2 ≤ 1 / 6 := by
  rw [quadratic_excess_resolved offset zero_lt_one le_rfl hη.1 (by linarith [hη.2]), div_one]
  have radius : Real.sqrt η ≤ 1 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [hη.2]⟩
  have product := mul_le_mul hη.2 radius (Real.sqrt_nonneg η) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

theorem contact_and_terminal (offset : ℝ) :
    quadraticExcess offset 1 0 = 0 ∧ quadraticExcess offset 1 (1 / 4) / 2 = 1 / 6 := by
  have contact := quadratic_excess_resolved_radius offset (b := 1) (η := 0) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have terminal := quadratic_excess_resolved_radius offset (b := 1) (η := 1 / 4) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [contact, terminal]
  norm_num

theorem regime_boundary (offset : ℝ) {b : ℝ} (hb : 0 < b) (h₁ : b ≤ 1) :
    quadraticExcess offset b b = 8 * b / 3 ∧
      8 * b * Real.sqrt (b / b) / 3 = 4 * b - 4 * b / 3 := by
  rw [quadratic_excess_saturated offset hb.le le_rfl h₁, div_self hb.ne', Real.sqrt_one]
  constructor <;> ring

theorem small_coefficient_exact (offset : ℝ) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    quadraticExcess offset (η / 2) η = 10 * η / 3 := by
  rw [quadratic_excess_saturated offset (by linarith [hη.1]) (by linarith [hη.1]) hη.2]
  ring

/-- Both maps of a quadratic chart obey a common Lipschitz bound on the
whole strip over the convex base, independent of the constant vertical offset. -/
theorem quadratic_chart_regular (a offset : ℝ) (ha : |a| ≤ 3 / 2) :
    LipschitzOnWith 4 (shearChart (fun x => offset + a * x ^ 2)) {p : Point | p.1 ∈ Icc (-1 : ℝ) 1} ∧
    LipschitzOnWith 4 (shearInverse (fun x => offset + a * x ^ 2)) {p : Point | p.1 ∈ Icc (-1 : ℝ) 1} := by
  have direct (k t : ℝ) (hk : |k| ≤ 3 / 2) :
      LipschitzOnWith 4 (shearChart (fun x => t + k * x ^ 2)) {p : Point | p.1 ∈ Icc (-1 : ℝ) 1} := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu
    change x ∈ Icc (-1 : ℝ) 1 at hx
    change u ∈ Icc (-1 : ℝ) 1 at hu
    let d := dist (x,y,z) (u,v,w)
    have dx : |x-u| ≤ d := le_max_left _ _
    have dy : |y-v| ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have dz : |z-w| ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    have hd : 0 ≤ d := dist_nonneg
    have sum : |x+u| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
    have coeff := mul_le_mul hk sum (abs_nonneg (x+u)) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have height : |t+k*x^2 - (t+k*u^2)| ≤ 3 * d := by
      rw [show t+k*x^2 - (t+k*u^2) = k*(x+u)*(x-u) by ring, abs_mul, abs_mul]
      exact mul_le_mul (by linarith only [coeff]) dx (abs_nonneg _) (by norm_num)
    change max |x-u| (max |y-v| |(t+k*x^2+z) - (t+k*u^2+w)|) ≤ (4 : ℝ) * d
    apply max_le (by linarith) (max_le (by linarith) ?_)
    rw [show (t+k*x^2+z) - (t+k*u^2+w) = (t+k*x^2 - (t+k*u^2)) + (z-w) by ring]
    linarith only [abs_add_le (t+k*x^2 - (t+k*u^2)) (z-w), height, dz]
  refine ⟨direct a offset ha, ?_⟩
  have inverse : shearInverse (fun x => offset + a*x^2) = shearChart (fun x => -offset + (-a)*x^2) := by
    funext p
    simp only [shearChart, shearInverse, Prod.mk.injEq, true_and]
    ring
  rw [inverse]
  exact direct (-a) (-offset) (by simpa using ha)

/-- The very parents in the shrinking-coefficient witness have the same
forward and inverse Lipschitz bound throughout the admitted parameter range. -/
theorem small_coefficient_charts_regular (offset : ℝ) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) (1 / 4)) :
    let c := fun x : ℝ => offset + x ^ 2
    let f := fun x : ℝ => offset + (1 + η / 2) * x ^ 2 - η
    let strip := {p : Point | p.1 ∈ Icc (-1 : ℝ) 1}
    (LipschitzOnWith 4 (shearChart c) strip ∧ LipschitzOnWith 4 (shearInverse c) strip) ∧
    (LipschitzOnWith 4 (shearChart f) strip ∧ LipschitzOnWith 4 (shearInverse f) strip) := by
  dsimp only
  constructor
  · simpa only [one_mul] using quadratic_chart_regular 1 offset (by norm_num)
  · have coeff : |1 + η / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have eq : (fun x : ℝ => offset + (1 + η / 2) * x ^ 2 - η) =
        (fun x => (offset - η) + (1 + η / 2) * x ^ 2) := by funext x; ring
    rw [eq]
    exact quadratic_chart_regular _ _ coeff

/-- For every positive exponent and every positive proposed resolution, a
strictly positive coefficient in the uniformly regular family violates the
claimed superlinear bound. -/
theorem no_uniform_superlinear (offset : ℝ) {C α resolution : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hres : 0 < resolution) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 4), η ≤ resolution ∧
      C * η ^ (1 + α) < quadraticExcess offset (η / 2) η := by
  let q := (1 / (C+1)) ^ α⁻¹
  let η := min (min resolution (1/4)) q
  have qpos : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have pos : 0 < η := lt_min (lt_min hres (by norm_num)) qpos
  have small : η ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have res : η ≤ resolution := (min_le_left _ _).trans (min_le_left _ _)
  have power : η ^ α ≤ 1 / (C+1) := by
    calc
      _ ≤ q ^ α := Real.rpow_le_rpow pos.le (min_le_right _ _) hα.le
      _ = _ := Real.rpow_inv_rpow (by positivity) hα.ne'
  have scale : C * η ^ α < 1 := calc
    _ ≤ C * (1 / (C+1)) := mul_le_mul_of_nonneg_left power hC
    _ = C / (C+1) := by ring
    _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨η, ⟨pos, small⟩, res, ?_⟩
  rw [small_coefficient_exact offset ⟨pos.le, by linarith only [small]⟩,
    Real.rpow_add pos, Real.rpow_one]
  nlinarith only [mul_lt_mul_of_pos_right scale pos, pos]

open Matrix Max.MixedPairing

/-- The realized opposite linear modes attain the positive upper endpoint. -/
theorem twoMode_terminal :
    mixed (twoModeExcess (1 / 2)) ![0, 1] ![0, -1] = 3 / 20 ∧
    energy (twoModeGram (fun x => x ^ 2)) ![0, 1] = 2 / 3 ∧
    energy (twoModeGram (fun x => 2 * x ^ 2 - (1 / 2) ^ 2)) ![0, -1] = 2 / 3 := by
  rw [twoMode_excess (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1), twoMode_gram (by fun_prop : Continuous (fun x : ℝ => x ^ 2)),
    twoMode_gram (by fun_prop : Continuous (fun x : ℝ => 2 * x ^ 2 - (1 / 2) ^ 2))]
  norm_num [energy, mixed, dotProduct, mulVec, Fin.sum_univ_two]

theorem twoMode_terminal_reject :
    ¬ UniformBound (twoModeExcess (1 / 2)) (twoModeGram (fun x => x ^ 2))
      (twoModeGram (fun x => 2 * x ^ 2 - (1 / 2) ^ 2)) ((11 / 50 : ℝ) ^ 2) := by
  intro claimed
  have witness := claimed ![0, 1] ![0, -1]
  rw [twoMode_terminal.1, twoMode_terminal.2.1, twoMode_terminal.2.2] at witness
  norm_num at witness

end

end Max.UncertainShearWorkRegressions

/-- info: 'Max.UncertainShearWorkRegressions.unit_parent_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.unit_parent_energy

/-- info: 'Max.UncertainShearWorkRegressions.unit_normalized_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.unit_normalized_bound

/-- info: 'Max.UncertainShearWorkRegressions.contact_and_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.contact_and_terminal

/-- info: 'Max.UncertainShearWorkRegressions.small_coefficient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.small_coefficient_exact

/-- info: 'Max.UncertainShearWorkRegressions.quadratic_chart_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.quadratic_chart_regular

/-- info: 'Max.UncertainShearWorkRegressions.no_uniform_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.no_uniform_superlinear

/-- info: 'Max.UncertainShearWorkRegressions.twoMode_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.twoMode_terminal

/-- info: 'Max.UncertainShearWorkRegressions.twoMode_terminal_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.twoMode_terminal_reject

/-- info: 'Max.UncertainShearWorkRegressions.small_coefficient_charts_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWorkRegressions.small_coefficient_charts_regular
