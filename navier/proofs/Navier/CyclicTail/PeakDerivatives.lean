import Navier.CyclicTail.PeakOrbit
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Operator derivative bounds for the candidate Gram family

The first derivative sees only the symmetric part of the weighted generator.
For the next two derivatives we bound the two terms of the product rule
separately. All estimates hold on the full lattice.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Symmetry Navier.Analysis
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

def weightedGenerator : Op := (-19 / 20 : ℝ) • (1 : Op) - (20 / 6 : ℝ) • drift

private def step (T : Op) : Op := star weightedGenerator * T + T * weightedGenerator

private def pullback (T : Op) (t : ℝ) : Op :=
  star (candidateFlow t) * T * candidateFlow t

theorem weightedGenerator_norm : ‖weightedGenerator‖ ≤ 1657 / 60 := by
  have one : ‖(1 : Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  unfold weightedGenerator
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (by norm_num : (-19 : ℝ) / 20 < 0), abs_of_pos (by norm_num : (0 : ℝ) < 20 / 6)]
  linarith only [one, DynamicMargin.drift_cap]

private theorem first_norm : ‖step 1‖ ≤ 198849 / 50000 := by
  rw [step, mul_one, one_mul]
  let S := adjoint weightedGenerator + weightedGenerator
  have sym : S.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adjoint weightedGenerator x + weightedGenerator x, y⟫_ℝ = ⟪x, adjoint weightedGenerator y + weightedGenerator y⟫_ℝ
    rw [inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right, add_comm]
  change ‖S‖ ≤ _
  rw [S.norm_eq_iSup_rayleighQuotient sym]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]; norm_num
  change |⟪S x, x⟫_ℝ / ‖x‖ ^ 2| ≤ _
  rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)), abs_le]
  have form : ⟪S x, x⟫_ℝ = 2 * ⟪weightedGenerator x, x⟫_ℝ := by
    rw [show S = adjoint weightedGenerator + weightedGenerator from rfl, add_apply, inner_add_left,
      adjoint_inner_left, real_inner_comm (weightedGenerator x) x, two_mul]
  have q : |⟪drift x, x⟫_ℝ| ≤ 311547 / 1000000 * ‖x‖ ^ 2 := five_direct.radius x
  rw [form, weightedGenerator, sub_apply, smul_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor <;> linarith only [abs_le.mp q, sq_nonneg ‖x‖]

private theorem step_norm (T : Op) : ‖step T‖ ≤ (2 * (1657 / 60)) * ‖T‖ := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [norm_star]
  linarith only [mul_le_mul_of_nonneg_right weightedGenerator_norm (norm_nonneg T)]

theorem weightedFlow_deriv (t : ℝ) :
    HasDerivAt weightedFlow (weightedGenerator * weightedFlow t) t := by
  refine ((((hasDerivAt_id' t).div_const 20).exp).smul
    (hasDerivAt_exp_smul_const' (-atAmplitude 20) t)).congr_deriv ?_
  simp only [weightedGenerator, weightedFlow, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm,
    atAmplitude, neg_mul, add_mul, show ContinuousLinearMap.id ℝ Lattice = (1 : Op) from rfl]
  module

theorem weightedFlow_deriv_right (t : ℝ) :
    HasDerivAt weightedFlow (weightedFlow t * weightedGenerator) t := by
  refine ((((hasDerivAt_id' t).div_const 20).exp).smul
    (hasDerivAt_exp_smul_const (-atAmplitude 20) t)).congr_deriv ?_
  simp only [weightedGenerator, weightedFlow, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc,
    atAmplitude, mul_neg, mul_add, show ContinuousLinearMap.id ℝ Lattice = (1 : Op) from rfl]
  module

private theorem candidate_deriv (t : ℝ) :
    HasDerivAt candidateFlow (weightedGenerator * candidateFlow t) t :=
  ((weightedFlow_deriv t).mul_const candidate).congr_deriv (mul_assoc _ _ _)

private theorem pullback_deriv (T : Op) : deriv (pullback T) = pullback (step T) := by
  funext t
  have d := candidate_deriv t
  refine ((d.star.mul_const T).mul d).deriv.trans ?_
  simp only [pullback, step, star_mul, mul_add, add_mul, mul_assoc]

theorem weightedFlow_local_norm {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 0.27610) :
    ‖weightedFlow t‖ ≤ 1.026 := by
  rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, exposureFlow_const]
  refine (mul_le_mul_of_nonneg_left (exposure_floor _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, abs_of_nonneg (by positivity : 0 ≤ t * 20)]
  refine (Real.exp_le_exp.mpr (show _ ≤ 0.025 by linarith only [hi])).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

private theorem flow_norm {t : ℝ} (ht : t ∈ MeasuredOrbit.cell) : ‖candidateFlow t‖ ≤ 1.026 :=
  (restricted_le (weightedFlow t) candidate candidate_le).trans
    (weightedFlow_local_norm (by linarith only [ht.1]) ht.2)

private theorem pullback_norm {t a : ℝ} {T : Op} (ht : t ∈ MeasuredOrbit.cell) (h : ‖T‖ ≤ a) :
    ‖pullback T t‖ ≤ 1.026 * a * 1.026 := by
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_)
    (flow_norm ht) (norm_nonneg _) (by have := (norm_nonneg _).trans h; positivity))
  rw [norm_star]
  exact mul_le_mul (flow_norm ht) h (norm_nonneg _) (by norm_num)

/-- All three local derivative ceilings follow from the lattice generator,
independently of the measured input and correction vector. -/
theorem candidateGram_caps (t : ℝ) (ht : t ∈ MeasuredOrbit.cell) :
    ‖deriv candidateGram t‖ ≤ 4.213 ∧ ‖deriv (deriv candidateGram) t‖ ≤ 233 ∧
      ‖deriv (deriv (deriv candidateGram)) t‖ ≤ 12900 := by
  have eq : candidateGram = pullback 1 := by
    funext s
    rw [pullback, mul_one]
    rfl
  rw [eq, pullback_deriv, pullback_deriv, pullback_deriv]
  have second := (step_norm (step 1)).trans (mul_le_mul_of_nonneg_left first_norm (by norm_num))
  have third := (step_norm (step (step 1))).trans (mul_le_mul_of_nonneg_left second (by norm_num))
  exact ⟨(pullback_norm ht first_norm).trans (by norm_num),
    (pullback_norm ht second).trans (by norm_num), (pullback_norm ht third).trans (by norm_num)⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_caps

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedGenerator_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedGenerator_norm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deriv

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deriv_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deriv_right

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_local_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_local_norm
