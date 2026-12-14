import Navier.CyclicTail.PeakRivals
import Navier.CyclicTail.StrongTest

/-!
# Restoring the deleted cube

On the omitted coordinates the flow has squared gain exp(-19t/10).
The candidate count absorbs this scalar block. Signed observations
extend by zero on both channels, including the damping channel.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Symmetry
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {t : ℝ} {u v : Lattice}

private theorem flow_exterior (t : ℝ) (x : Lattice) :
    exterior 2 (weightedFlow t x) = weightedFlow t (exterior 2 x) := by
  have hc : Commute (exterior 2) (t • (-atAmplitude 20)) := by
    apply ContinuousLinearMap.ext
    intro y
    simp [atAmplitude, drift_exterior_two, exterior_two_drift]
  have h := DFunLike.congr_fun hc.exp_right.eq x
  simpa [weightedFlow] using congrArg (fun y => Real.exp (t / 20) • y) h

private theorem flow_inside (t : ℝ) (x : Lattice) :
    inside 2 (weightedFlow t x) = Real.exp (-(19 / 20) * t) • inside 2 x := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Lattice →L[ℝ] Lattice)
  have sem : SemiconjBy (inside 2) ((-(t * 20) / 6) • drift) 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp [inside, exterior_two_drift]
  have h := DFunLike.congr_fun sem.exp_right.eq x
  change inside 2 (gainMap t 20 x) = _
  rw [gainMap_factor, smul_apply, map_smul]
  simpa using congrArg (fun y => Real.exp (-(19 / 20) * t) • y) h

theorem weightedFlow_deleted_split (t : ℝ) (x : Lattice) :
    ‖weightedFlow t x‖ ^ 2 =
      Real.exp (-(19 / 10) * t) * ‖inside 2 x‖ ^ 2 + ‖weightedFlow t (exterior 2 x)‖ ^ 2 := by
  rw [StrongTest.split_mass 2 (weightedFlow t x), flow_exterior, flow_inside, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq, ← Real.exp_add,
    show -(19 / 20) * t + -(19 / 20) * t = -(19 / 10) * t by ring]

private theorem exterior_candidate (x : Lattice) :
    candidate (exterior 2 x) = exterior 2 (candidate x) := by
  have h := rivals_inside 2 x
  simp only [inside, sub_apply, id_apply, map_sub, sub_right_inj] at h
  simp only [rivals_apply, map_sub, sub_right_inj] at h
  exact h

/-- The count on the fixed sector extends to the Gramian with projected
input on the ambient lattice. The discarded scalar block pays no extra gap. -/
theorem candidate_cap_of_deleted (ht : 47 / 200 ≤ t)
    (outer : exterior 2 u = u) (fixed : candidate u = u)
    (cap : ∀ x : Lattice, exterior 2 x = x → candidate x = x → ⟪u, x⟫_ℝ = 0 →
      ‖weightedFlow t x‖ ^ 2 ≤ 0.966 * ‖x‖ ^ 2)
    (x : Lattice) (orth : ⟪u, x⟫_ℝ = 0) :
    ‖(weightedFlow t).comp candidate x‖ ^ 2 ≤ 0.966 * ‖x‖ ^ 2 := by
  have small : Real.exp (-(19 / 10) * t) ≤ 0.966 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [ht, Real.add_one_le_exp (19 / 10 * t)]
  have h := cap (exterior 2 (candidate x)) (exterior_idem _ _)
    (by rw [exterior_candidate, candidate_idem])
    (by rw [← exterior_inner, outer, ← candidate_inner, fixed, orth])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (candidate_le x) 2) (by norm_num : (0 : ℝ) ≤ 0.966))
  rw [comp_apply, weightedFlow_deleted_split, StrongTest.split_mass 2 (candidate x), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right small (sq_nonneg _)) h

/-- The moving trial's unprojected Gram residual already lies in the
deleted fixed sector. Projection introduces no norm loss. -/
theorem candidate_gram_of_deleted (t : ℝ) (outer : exterior 2 v = v) (fixed : candidate v = v) :
    adjoint ((weightedFlow t).comp candidate) ((weightedFlow t).comp candidate v) =
      adjoint (weightedFlow t) (weightedFlow t v) ∧
    exterior 2 (adjoint (weightedFlow t) (weightedFlow t v)) =
      adjoint (weightedFlow t) (weightedFlow t v) := by
  constructor
  · apply ext_inner_right ℝ
    intro x
    rw [adjoint_inner_left, adjoint_inner_left, comp_apply, comp_apply, fixed, ← candidate_flow,
      ← candidate_inner, candidate_flow, fixed]
  · apply ext_inner_right ℝ
    intro x
    rw [exterior_inner, adjoint_inner_left, adjoint_inner_left, ← flow_exterior,
      ← exterior_inner, flow_exterior, outer]

variable {P N : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
    {Zp : P →L[ℝ] Lattice} {Zm : N →L[ℝ] Lattice} {loss : ℝ}

/-- Composing the synthesis with the exterior cut pads its rows by zeros. -/
theorem padded_observation (Z : P →L[ℝ] Lattice) (x : Lattice) :
    adjoint ((exterior 2).comp Z) x = adjoint Z (exterior 2 x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, adjoint_inner_left, comp_apply, exterior_inner]

theorem signed_energy_of_deleted (ht : 0 ≤ t) (hl : 0 ≤ loss)
    (energy : ∀ x : Lattice, exterior 2 x = x →
      ‖weightedFlow t x‖ ^ 2 ≤ (Real.exp (-(3 / 5) * t) + loss) * ‖x‖ ^ 2 +
        ‖adjoint Zp x‖ ^ 2 - ‖adjoint Zm x‖ ^ 2) (x : Lattice) :
    ‖weightedFlow t x‖ ^ 2 ≤ (Real.exp (-(3 / 5) * t) + loss) * ‖x‖ ^ 2 +
      ‖adjoint ((exterior 2).comp Zp) x‖ ^ 2 - ‖adjoint ((exterior 2).comp Zm) x‖ ^ 2 := by
  have small : Real.exp (-(19 / 10) * t) ≤ Real.exp (-(3 / 5) * t) + loss :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans (le_add_of_nonneg_right hl)
  rw [weightedFlow_deleted_split, StrongTest.split_mass 2 x, padded_observation, padded_observation]
  linarith only [energy _ (exterior_idem 2 x), mul_le_mul_of_nonneg_right small (sq_nonneg ‖inside 2 x‖)]

/-- Project the two padded stacks only after restoring the scalar block. -/
theorem rival_energy_of_deleted (ht : 0 ≤ t) (hl : 0 ≤ loss)
    (energy : ∀ x : Lattice, exterior 2 x = x →
      ‖weightedFlow t x‖ ^ 2 ≤ (Real.exp (-(3 / 5) * t) + loss) * ‖x‖ ^ 2 +
        ‖adjoint Zp x‖ ^ 2 - ‖adjoint Zm x‖ ^ 2) (x : Lattice) :
    ‖(weightedFlow t).comp rivals x‖ ^ 2 ≤ (Real.exp (-(3 / 5) * t) + loss) * ‖x‖ ^ 2 +
      ‖adjoint (rivals.comp ((exterior 2).comp Zp)) x‖ ^ 2 -
      ‖adjoint (rivals.comp ((exterior 2).comp Zm)) x‖ ^ 2 :=
  rival_energy (add_nonneg (Real.exp_pos _).le hl) (signed_energy_of_deleted ht hl energy) x

/-- The unprojected reconstruction budget suffices for the padded rivals. -/
theorem rival_columns_of_deleted {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] {ι : Type*} [Fintype ι] {B : U →L[ℝ] P} {Y : U →L[ℝ] Lattice}
    {τ : ℝ} (e : OrthonormalBasis ι ℝ P)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ τ) :
    ∑ i, ‖(rivals.comp ((exterior 2).comp Zp)) (e i) -
      (rivals.comp ((exterior 2).comp Y)) (adjoint B (e i))‖ ^ 2 ≤ τ := by
  apply rival_columns e
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) columns
  rw [comp_apply, comp_apply, ← map_sub]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (StrongTest.split_mass 2 _).symm

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deleted_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_deleted_split

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_cap_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_cap_of_deleted

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_gram_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_gram_of_deleted

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.padded_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.padded_observation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_energy_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_energy_of_deleted

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rival_energy_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rival_energy_of_deleted

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rival_columns_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rival_columns_of_deleted
