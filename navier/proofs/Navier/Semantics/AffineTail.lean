import Navier.Semantics.AffineField
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor endpoint enclosures for the conservative affine reconstruction. -/

namespace Navier.Semantics.AffineField

open HybridModel FieldSampling AmountComparison

noncomputable section

variable {cells : ℕ}

/-- `terms` counts the terms beyond the initial value and first derivative. -/
def endpoint (p : AffineField cells) (terms : ℕ) (h : ℝ) : Field cells :=
  p.initial + h • p.initialDerivative + ∑ k ∈ Finset.range terms,
    (h ^ (k + 2) / (k + 2).factorial) • (generator cells p.transport ^ k) p.initialSecond

theorem endpoint_zero (p : AffineField cells) (terms : ℕ) : p.endpoint terms 0 = p.initial := by
  simp [endpoint]

theorem endpoint_succ (p : AffineField cells) (terms : ℕ) (h : ℝ) :
    p.endpoint (terms + 1) h = p.endpoint terms h +
      (h ^ (terms + 2) / (terms + 2).factorial) •
        (generator cells p.transport ^ terms) p.initialSecond := by
  simp only [endpoint, Finset.sum_range_succ]
  abel

private def jet (p : AffineField cells) : ℕ → ℝ → Field cells
  | 0 => p.value
  | 1 => p.first
  | k + 2 => fun t => evolve p.transport t ((generator cells p.transport ^ k) p.initialSecond)

private theorem jet_derivative (p : AffineField cells) (k : ℕ) (t : ℝ) :
    HasDerivAt (jet p k) (jet p (k + 1) t) t := by
  match k with
  | 0 => exact p.value_derivative t
  | 1 => simpa [jet, second] using p.first_derivative t
  | k + 2 =>
    simpa [jet, pow_succ', mul_apply_eq_comp] using
      evolve_derivative p.transport ((generator cells p.transport ^ k) p.initialSecond) t

private theorem component_derivative (p : AffineField cells) (j : Fin cells) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => jet p k u j) (jet p (k + 1) t j) t :=
  (hasDerivAt_pi.mp (jet_derivative p k t)) j

private theorem component_iterated (p : AffineField cells) (j : Fin cells) (k : ℕ) :
    iteratedDeriv k (fun t => p.value t j) = fun t => jet p k t j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (component_derivative p j k t).deriv

private theorem component_smooth (p : AffineField cells) (j : Fin cells) (k : ℕ) :
    ContDiff ℝ k (fun t => p.value t j) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  have differentiable (m : ℕ) : Differentiable ℝ (iteratedDeriv m (fun t => p.value t j)) := by
    rw [component_iterated]
    exact fun t => (component_derivative p j m t).differentiableAt
  exact ⟨fun m _ => (differentiable m).continuous, fun m _ => differentiable m⟩

private theorem component_within (p : AffineField cells) (j : Fin cells) (k : ℕ)
    {h : ℝ} (duration : 0 < h) :
    iteratedDerivWithin k (fun t => p.value t j) (Set.uIcc 0 h) 0 = jet p k 0 j := by
  rw [Set.uIcc_of_le duration.le,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc duration)
      (component_smooth p j k).contDiffAt ⟨le_rfl, duration.le⟩,
    component_iterated]

private theorem endpoint_taylor (p : AffineField cells) (terms : ℕ) {h : ℝ}
    (duration : 0 < h) (j : Fin cells) :
    taylorWithinEval (fun t => p.value t j) (terms + 1) (Set.uIcc 0 h) 0 h =
      p.endpoint terms h j := by
  induction terms with
  | zero =>
    simp [taylorWithinEval_succ, component_within p j _ duration, jet,
      value_zero, first, evolve_zero, primitive, endpoint]
  | succ k ih =>
    rw [taylorWithinEval_succ, ih, component_within p j _ duration]
    simp only [jet, evolve_zero, endpoint, Finset.sum_range_succ, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Contractivity bounds the first omitted derivative throughout the step. -/
theorem endpoint_error (p : AffineField cells) (terms : ℕ) {h : ℝ} (duration : 0 ≤ h) :
    ‖p.value h - p.endpoint terms h‖ ≤
      ‖(generator cells p.transport ^ terms) p.initialSecond‖ *
        h ^ (terms + 2) / (terms + 2).factorial := by
  rcases duration.eq_or_lt with zero | positive
  · subst h
    simp [value_zero, endpoint]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  obtain ⟨t, ht, remainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := terms + 1) (ne_of_lt positive) (component_smooth p j (terms + 2)).contDiffOn
  rw [endpoint_taylor p terms positive j, component_iterated] at remainder
  have time : 0 ≤ t := by rw [Set.uIoo_of_lt positive] at ht; exact ht.1.le
  have cap := (norm_le_pi_norm (evolve p.transport t
    ((generator cells p.transport ^ terms) p.initialSecond)) j).trans
      (evolve_norm p.transport time _)
  change |p.value h j - p.endpoint terms h j| ≤ _
  rw [remainder]
  simpa [jet, abs_div, abs_mul, abs_pow, abs_of_nonneg duration, sub_zero] using
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (pow_nonneg duration _))
      (show (0 : ℝ) ≤ (terms + 2).factorial by positivity)

/-- Both directional rates contribute, including on empty grids. -/
def generatorBound (c : Coefficients) : ℝ := 2 * ((c.right : ℝ) + c.left)

theorem generatorBound_nonneg (c : Coefficients) : 0 ≤ generatorBound c := by
  unfold generatorBound
  positivity

theorem generator_norm_bound (c : Coefficients) (r : Field cells) :
    ‖generator cells c r‖ ≤ generatorBound c * ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (generatorBound_nonneg c) (norm_nonneg r))).mpr
  intro j
  change |generator cells c r j| ≤ _
  rw [generator_apply]
  calc
    _ ≤ |(c.right : ℝ) * r ((finRotate cells).symm j)| +
        |(c.left : ℝ) * r (finRotate cells j)| +
        |((c.right : ℝ) + c.left) * r j| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (c.right : ℝ) * ‖r‖ + (c.left : ℝ) * ‖r‖ +
        ((c.right : ℝ) + c.left) * ‖r‖ := by
      simp only [abs_mul]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ c.right from c.right.property),
        abs_of_nonneg (show (0 : ℝ) ≤ c.left from c.left.property),
        abs_of_nonneg (show (0 : ℝ) ≤ (c.right : ℝ) + c.left from
          add_nonneg c.right.property c.left.property)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm r _) c.right.property)
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm r _) c.left.property))
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm r _)
          (add_nonneg c.right.property c.left.property))
    _ = _ := by unfold generatorBound; ring

private theorem power_norm (c : Coefficients) (r : Field cells) (k : ℕ) :
    ‖(generator cells c ^ k) r‖ ≤ generatorBound c ^ k * ‖r‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (generator_norm_bound c _).trans
      ((mul_le_mul_of_nonneg_left ih (generatorBound_nonneg c)).trans_eq (by ring))

private theorem norm_le_amount (r : Field cells) : ‖r‖ ≤ amount r := by
  have nonneg : 0 ≤ amount r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (pi_norm_le_iff_of_nonneg nonneg).mpr
  intro j
  change |r j| ≤ ∑ i, |r i|
  exact Finset.single_le_sum (fun i _ => abs_nonneg (r i)) (Finset.mem_univ j)

theorem endpoint_error_from_amount (p : AffineField cells) (terms : ℕ) {h : ℝ}
    (duration : 0 ≤ h) :
    ‖p.value h - p.endpoint terms h‖ ≤ amount p.initialSecond *
      generatorBound p.transport ^ terms * h ^ (terms + 2) / (terms + 2).factorial := by
  apply (p.endpoint_error terms duration).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg duration _)
  calc
    _ ≤ _ := power_norm p.transport p.initialSecond terms
    _ ≤ generatorBound p.transport ^ terms * amount p.initialSecond :=
      mul_le_mul_of_nonneg_left (norm_le_amount _) (pow_nonneg (generatorBound_nonneg _) _)
    _ = _ := mul_comm _ _

/-- The checker uses a geometric allowance; contractivity proves a smaller remainder. -/
theorem endpoint_error_geometric (p : AffineField cells) (terms : ℕ) {h : ℝ}
    (duration : 0 ≤ h) (admitted : generatorBound p.transport * h / (terms + 3) < 1) :
    ‖p.value h - p.endpoint terms h‖ ≤
      (amount p.initialSecond * generatorBound p.transport ^ terms * h ^ (terms + 2) /
        (terms + 2).factorial) / (1 - generatorBound p.transport * h / (terms + 3)) := by
  apply (p.endpoint_error_from_amount terms duration).trans
  have ratio : 0 ≤ generatorBound p.transport * h / (terms + 3) :=
    div_nonneg (mul_nonneg (generatorBound_nonneg _) duration) (by positivity)
  apply (le_div_iff₀ (sub_pos.mpr admitted)).mpr
  exact mul_le_of_le_one_right (by
    unfold amount
    exact div_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (pow_nonneg (generatorBound_nonneg _) _)) (pow_nonneg duration _)) (by positivity))
    (by linarith)

end
end Navier.Semantics.AffineField

/-- info: 'Navier.Semantics.AffineField.endpoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.endpoint_zero

/-- info: 'Navier.Semantics.AffineField.endpoint_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.endpoint_succ

/-- info: 'Navier.Semantics.AffineField.endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.endpoint_error

/-- info: 'Navier.Semantics.AffineField.generatorBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.generatorBound_nonneg

/-- info: 'Navier.Semantics.AffineField.generator_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.generator_norm_bound

/-- info: 'Navier.Semantics.AffineField.endpoint_error_from_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.endpoint_error_from_amount

/-- info: 'Navier.Semantics.AffineField.endpoint_error_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.endpoint_error_geometric
