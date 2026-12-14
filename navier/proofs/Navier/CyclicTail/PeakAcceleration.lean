import Navier.Analysis.PeakFrontierMeasured
import Navier.CyclicTail.PeakCenter

/-!
# A directional third derivative for the candidate peak

The generator commutes with the projection. Consequently every Gram
derivative satisfies the same two-term differential equation. Pairing
the third derivative against the winner costs one measured second
action and one generator action.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Symmetry Navier.Analysis MeasuredOrbit PeakFrontier
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

private theorem flow_right (t : ℝ) :
    HasDerivAt candidateFlow (candidateFlow t * weightedGenerator) t := by
  have eq : candidateFlow = fun s => candidate * weightedFlow s := by
    funext s
    apply ContinuousLinearMap.ext
    exact fun x => (candidate_flow s x).symm
  rw [eq]
  exact ((weightedFlow_deriv_right t).const_mul candidate).congr_deriv
    (mul_assoc _ _ _).symm

private def advance (X : Op) := adjoint weightedGenerator * X + X * weightedGenerator

private theorem advance_deriv {M : ℝ → Op} (d : ∀ t, HasDerivAt M (advance (M t)) t) (t : ℝ) :
    HasDerivAt (deriv M) (advance (deriv M t)) t := by
  rw [show deriv M = fun s => advance (M s) from funext fun s => (d s).deriv]
  exact ((d t).const_mul (adjoint weightedGenerator)).add ((d t).mul_const weightedGenerator)

private theorem candidate_eqn (t : ℝ) :
    HasDerivAt candidateGram (advance (candidateGram t)) t := by
  have d := flow_right t
  refine (d.star.mul d).congr_deriv ?_
  change _ = advance (adjoint (candidateFlow t) * candidateFlow t)
  simp only [advance, star_mul, star_eq_adjoint, mul_assoc]

theorem candidateGram_slope (t : ℝ) (x : Lattice) :
    ⟪x, deriv candidateGram t x⟫_ℝ = 2 * ⟪weightedGenerator x, candidateGram t x⟫_ℝ := by
  rw [(candidate_eqn t).deriv, advance, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_add_right, adjoint_inner_right, two_mul, add_right_inj]
  exact (candidateGram_family.sym t x (weightedGenerator x)).symm.trans (real_inner_comm _ _)

/-- Specialize the third action to the measured input before applying
the mean value theorem. Only one of the two terms pays the full
second derivative norm. -/
theorem candidate_second_drift {u z : Lattice} {t : ℝ}
    (m : Measurements candidateGram u z) (seed : ‖weightedGenerator u‖ ≤ 3.59)
    (ht : t ∈ cell) :
    ‖deriv (deriv candidateGram) t u - deriv (deriv candidateGram) center u‖ ≤ 0.0091 := by
  let D := deriv (deriv candidateGram)
  have cap (s : ℝ) (hs : s ∈ cell) : ‖advance (D s) u‖ ≤ 910 := by
    have scale : ‖adjoint weightedGenerator‖ ≤ 1657 / 60 := by
      rw [adjoint.norm_map]
      exact weightedGenerator_norm
    rw [advance, add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    apply (norm_add_le _ _).trans
    have left := ((adjoint weightedGenerator).le_of_opNorm_le scale (D s u)).trans
      (mul_le_mul_of_nonneg_left (m.second_action candidateGram_family hs) (by norm_num))
    have right := ((D s).le_of_opNorm_le (m.accel s hs) _).trans
      (mul_le_mul_of_nonneg_left seed (by norm_num))
    exact (add_le_add left right).trans (by norm_num)
  have diff (s : ℝ) : HasDerivAt (fun r => D r u) (advance (D s) u) s := by
    have d := advance_deriv (advance_deriv candidate_eqn) s
    simpa using d.clm_apply (hasDerivAt_const (𝕜 := ℝ) s u)
  have hc : center ∈ cell := by norm_num [center, cell]
  have span : ‖t - center‖ ≤ 0.00001 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold center
    constructor <;> linarith only [ht.1, ht.2]
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (diff s).hasDerivWithinAt) cap hc ht).trans ?_
  exact (mul_le_mul_of_nonneg_left span (by norm_num : 0 ≤ (910 : ℝ))).trans (by norm_num)

theorem candidateGram_third (t : ℝ) (x : Lattice) :
    ⟪x, deriv (deriv (deriv candidateGram)) t x⟫_ℝ =
      2 * ⟪weightedGenerator x, deriv (deriv candidateGram) t x⟫_ℝ := by
  have d := advance_deriv (advance_deriv candidate_eqn) t
  have f := candidateGram_family
  have sym := ReducedCurvature.deriv_sym (f.diff₂ t)
    (Filter.Eventually.of_forall fun s => ReducedCurvature.deriv_sym (f.diff s)
      (Filter.Eventually.of_forall fun r => f.sym r))
  rw [d.deriv, advance, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_add_right, adjoint_inner_right, ← sym, real_inner_comm _ x,
    two_mul]

theorem candidate_directional {u z : Lattice} {t : ℝ}
    (m : Measurements candidateGram u z) (ht : t ∈ cell) :
    DirectionalBound candidateGram candidateGainSq u t 129 := by
  intro v h sign high
  have act := measured_second_action m candidateGram_family ht h sign high
  have gen := weightedGenerator.le_of_opNorm_le weightedGenerator_norm (v t)
  rw [h.self_of_nhds.unit, mul_one] at gen
  rw [candidateGram_third, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul gen act (norm_nonneg _) (by norm_num))) (by norm_num)).trans (by norm_num)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_third

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_directional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_directional

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_slope

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_second_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_second_drift
