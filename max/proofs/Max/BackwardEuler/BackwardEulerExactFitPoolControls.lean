import Max.BackwardEuler.BackwardEulerExactFitRigidity
import Mathlib.LinearAlgebra.Vandermonde

/-! # Fixed-pool pure and mixed cubic Euler laws

The dyadic example uses a positive cutoff and singleton power boxes. Its five
physical nodes admit a strict mixed simplex. Every selection of four nodes
from that pool forces a nonpositive mass. Two fresh dyadic nodes give a
strict pure simplex at the same cutoff, target and precision.

The rational pool has a zero mass on every four-subset. Its mixed
simplex is exact over the rationals, while the used node `3 / 10` has a
positive directed width on every dyadic grid.
-/

namespace Max.BackwardEulerExactFitPoolControls

open Max.BackwardEulerMomentEnclosure
open Max.BackwardEulerMomentAnchors
open Matrix
open scoped BigOperators

set_option autoImplicit false

def cubicDegree (i : Fin 3) : ℕ := i.val + 1

def cubicTarget (γ : ℚ) (i : Fin 3) : ℚ := (1 + γ * cubicDegree i)⁻¹

/-- The constant row and the three cubic moment equations, for arbitrary
rational node weights in the submitted order. -/
def RealizesCubic (x w : Fin 4 → ℚ) (γ : ℚ) : Prop :=
  (vandermonde x)ᵀ *ᵥ w = targetVector (cubicTarget γ)

/-- The homogeneous Vandermonde equations hold for the physical masses
of every four-node exact law of the anchor replay model. -/
theorem realizesCubic_of_exactLaw {c : Certificate 4 3} {b γ : ℚ} {t : NodeTable 4 b}
    (law : c.ExactLaw t cubicDegree (cubicTarget γ)) :
    RealizesCubic t.node (c.mass t cubicDegree (cubicTarget γ)) γ := by
  funext i
  induction i using Fin.cases with
  | zero =>
    change (∑ j, t.node j ^ 0 * c.mass t cubicDegree (cubicTarget γ) j) = 1
    simpa only [pow_zero, one_mul] using law.normalized
  | succ i =>
    change (∑ j, t.node j ^ cubicDegree i * c.mass t cubicDegree (cubicTarget γ) j) = cubicTarget γ i
    simpa only [mul_comm] using law.moments i

private theorem test_omissions (x : Fin 5 → ℚ) (distinct : Function.Injective x)
    (γ : ℚ) (weights : Fin 5 → Fin 4 → ℚ)
    (rows : ∀ k, RealizesCubic (x ∘ k.succAbove) (weights k) γ)
    (P : ℚ → Prop) (issue : ∀ k, ∃ j, P (weights k j))
    (index : Fin 4 → Fin 5) (unique : Function.Injective index) (w : Fin 4 → ℚ)
    (solves : RealizesCubic (x ∘ index) w γ) : ∃ j, P (w j) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, index j ≠ k := by
    by_contra! surj
    have bound := Fintype.card_le_of_surjective index surj
    simp at bound
  choose g hg using fun j => Fin.exists_succAbove_eq (hk j)
  have inj : Function.Injective g := fun i j eq => unique ((hg i).symm.trans (eq ▸ hg j))
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have reindex (j) : k.succAbove (e j) = index j := hg j
  have arranged : RealizesCubic (x ∘ k.succAbove) (w ∘ e.symm) γ := by
    funext i
    change (∑ j, x (k.succAbove j) ^ i.val * w (e.symm j)) = _
    rw [← e.sum_comp (fun j => x (k.succAbove j) ^ i.val * w (e.symm j))]
    have row := congrFun solves i
    change (∑ j, x (index j) ^ i.val * w j) = _ at row
    simpa only [reindex, Equiv.symm_apply_apply] using row
  have det : (vandermonde (x ∘ k.succAbove))ᵀ.det ≠ 0 := by
    rw [det_transpose, det_vandermonde_ne_zero_iff]
    exact distinct.comp Fin.succAbove_right_injective
  have same : w ∘ e.symm = weights k :=
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)))
      (arranged.trans (rows k).symm)
  obtain ⟨j, hj⟩ := issue k
  have value : w (e.symm j) = weights k j := congrFun same j
  exact ⟨e.symm j, value.symm ▸ hj⟩

private def merged (left : ℚ) : Matrix (Fin 5) (Fin 4) ℚ :=
  !![left, 0, 0, 0; 1 - left, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def exactRecord {n : ℕ} {b : ℚ} (t : NodeTable n b) (p : ℕ)
    (mix : Matrix (Fin n) (Fin 4) ℚ) (inverse : Matrix (Fin 4) (Fin 4) ℚ) : Certificate n 3 where
  mix := mix
  fitted := powerMatrix t cubicDegree * mix
  inverse := inverse
  radius := 0
  precision := p

private theorem law_on_grid {n : ℕ} {b γ : ℚ} (t : NodeTable n b) (c : Certificate n 3)
    (premises : (∀ k j, 0 ≤ c.mix k j) ∧ (∀ j, ∑ k, c.mix k j = 1) ∧
      (∀ k, 0 < ∑ j, c.mix k j) ∧ (∀ j, c.fitted 0 j = 1) ∧ c.fitted * c.inverse = 1 ∧
      (∀ j, 0 < c.fittedMass (cubicTarget γ) j) ∧ c.fitted = c.trueAnchors t cubicDegree ∧
      ∀ k i, (t.node k).den ^ cubicDegree i ∣ 2 ^ c.precision) :
    (∀ j i, c.coordinateError t cubicDegree j i = 0) ∧ c.ExactLaw t cubicDegree (cubicTarget γ) := by
  obtain ⟨nonneg, stochastic, used, first, inv, pos, fit, grid⟩ := premises
  have zero := (c.zero_errors_iff_fitted_eq_and_den_dvd t cubicDegree nonneg stochastic used first).mpr
    ⟨fit, grid⟩
  exact ⟨zero, c.exact_law_of_zero_error t cubicDegree _ nonneg stochastic used first inv pos zero⟩

namespace Dyadic

def pool : NodeTable 5 (1 / 16) where
  node := ![1 / 16, 1 / 8, 1 / 2, 7 / 8, 15 / 16]
  ordered := by decide +kernel
  base_nonneg := by norm_num
  support := by decide +kernel

def mixed : Certificate 5 3 := exactRecord pool 12 (merged (1 / 2))
  !![336 / 221, -32 / 5, 9472 / 1105, -4096 / 1105;
    -19 / 17, 1544 / 105, -16896 / 595, 26624 / 1785;
    508 / 221, -488 / 15, 91776 / 1105, -180224 / 3315;
    -376 / 221, 848 / 35, -489088 / 7735, 333824 / 7735]

/-- Two positive entries in the first column give genuine mixing. All
coordinate errors vanish and the four rational anchor weights are positive. -/
theorem mixed_exact : 0 < mixed.mix 0 0 ∧ 0 < mixed.mix 1 0 ∧
    mixed.fittedMass (cubicTarget 1) = ![64 / 255, 127 / 255, 32 / 255, 32 / 255] ∧
    (∀ j i, mixed.coordinateError pool cubicDegree j i = 0) ∧
      mixed.ExactLaw pool cubicDegree (cubicTarget 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply law_on_grid
  decide +kernel

theorem mixed_physical_masses :
    mixed.mass pool cubicDegree (cubicTarget 1) = ![32 / 255, 32 / 255, 127 / 255, 32 / 255, 32 / 255] := by
  have inv : mixed.trueAnchors pool cubicDegree * mixed.inverse = 1 := by decide +kernel
  rw [Certificate.mass, Matrix.inv_eq_right_inv inv]
  decide +kernel

/-- The precision of the mixed witness is the least possible on this whole
pool for any fitted matrix and any nonnegative fully used mixing. -/
theorem precision_ge_twelve (c : Certificate 5 3) (nonneg : ∀ k j, 0 ≤ c.mix k j)
    (used : ∀ k, 0 < ∑ j, c.mix k j) (zero : ∀ j i, c.coordinateError pool cubicDegree j i = 0) :
    12 ≤ c.precision := by
  have single := c.node_power_width_eq_zero_of_zero_errors pool cubicDegree nonneg used zero 0 2
  have divides := (power_width_eq_zero_iff _ _ _ _ _).mp single
  rw [show (pool.node 0).den = 16 by decide +kernel, show cubicDegree 2 = 3 from rfl] at divides
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp divides

private def omissionWeights : Fin 5 → Fin 4 → ℚ :=
  !![8 / 27, 11 / 27, 8 / 27, 0; 32 / 147, 83 / 147, 0, 32 / 147;
    -22 / 39, 83 / 78, 83 / 78, -22 / 39; 32 / 147, 0, 83 / 147, 32 / 147;
    0, 8 / 27, 11 / 27, 8 / 27]

/-- Every ordering of four distinct pool nodes forces a nonpositive mass.
Omitting the central node forces a pair of strictly negative masses. -/
theorem four_nodes_force_nonpositive (index : Fin 4 → Fin 5) (distinct : Function.Injective index)
    (w : Fin 4 → ℚ) (solves : RealizesCubic (pool.node ∘ index) w 1) : ∃ j, w j ≤ 0 := by
  apply test_omissions pool.node pool.ordered.injective 1 omissionWeights _ (fun z => z ≤ 0) _
    index distinct w solves
  · unfold RealizesCubic
    decide +kernel
  · decide +kernel

def freshPool : NodeTable 4 (1 / 16) where
  node := ![1 / 16, 1 / 4, 3 / 4, 15 / 16]
  ordered := by decide +kernel
  base_nonneg := by norm_num
  support := by decide +kernel

def freshPure : Certificate 4 3 := exactRecord freshPool 12 1
  !![120 / 77, -768 / 77, 3968 / 231, -2048 / 231;
    -15 / 22, 138 / 11, -896 / 33, 512 / 33;
    5 / 22, -158 / 33, 640 / 33, -512 / 33;
    -8 / 77, 512 / 231, -2176 / 231, 2048 / 231]

/-- Allowing two new nodes at the same cutoff recovers a strict pure
singleton fit for the same cubic Euler target and precision. -/
theorem fresh_pure_exact : freshPure.mix = 1 ∧
    freshPure.fittedMass (cubicTarget 1) = ![8 / 99, 83 / 198, 83 / 198, 8 / 99] ∧
    (∀ j i, freshPure.coordinateError freshPool cubicDegree j i = 0) ∧
      freshPure.ExactLaw freshPool cubicDegree (cubicTarget 1) := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  apply law_on_grid
  decide +kernel

end Dyadic

namespace RationalPool

def pool : NodeTable 5 (1 / 8) where
  node := ![1 / 8, 3 / 10, 11 / 18, 33 / 40, 1]
  ordered := by decide +kernel
  base_nonneg := by norm_num
  support := by decide +kernel

def mixed : Certificate 5 3 := exactRecord pool 0 (merged (48 / 173))
  !![20933 / 6860, -241681 / 20580, 151721 / 10290, -2076 / 343;
    -41553 / 6860, 2983797 / 75460, -2458917 / 37730, 119556 / 3773;
    300 / 49, -70100 / 1617, 132200 / 1617, -24000 / 539;
    -726 / 343, 5335 / 343, -10746 / 343, 6480 / 343]

private def omissionWeights : Fin 5 → Fin 4 → ℚ :=
  !![11 / 27, 0, 16 / 27, 0; 176 / 1125, 81 / 125, 0, 44 / 225;
    0, 11 / 27, 16 / 27, 0; 176 / 1125, 0, 81 / 125, 44 / 225;
    0, 11 / 27, 0, 16 / 27]

/-- Every pure four-subset of the rational pool gives at least one exactly
zero mass, in every ordering of the four nodes. -/
theorem four_nodes_force_zero (index : Fin 4 → Fin 5) (distinct : Function.Injective index)
    (w : Fin 4 → ℚ) (solves : RealizesCubic (pool.node ∘ index) w (7 / 11)) : ∃ j, w j = 0 := by
  apply test_omissions pool.node pool.ordered.injective (7 / 11) omissionWeights _ (fun z => z = 0) _
    index distinct w solves
  · unfold RealizesCubic
    decide +kernel
  · decide +kernel

/-- The two disjoint positive laws in the rational calibration give exactly
the same normalized cubic Euler moments. -/
theorem disjoint_laws :
    cubicTarget (7 / 11) = ![11 / 18, 11 / 25, 11 / 32] ∧
    ∀ i : Fin 4,
      (∑ j, (![176 / 1125, 0, 81 / 125, 0, 44 / 225] : Fin 5 → ℚ) j * pool.node j ^ i.val) =
        targetVector (cubicTarget (7 / 11)) i ∧
      (∑ j, (![0, 11 / 27, 0, 16 / 27, 0] : Fin 5 → ℚ) j * pool.node j ^ i.val) =
        targetVector (cubicTarget (7 / 11)) i := by decide +kernel

/-- The mixed simplex is nonsingular and gives strictly positive exact
anchor and physical masses for the unrounded rational moment columns. -/
theorem mixed_rational_law :
    0 < mixed.mix 0 0 ∧ 0 < mixed.mix 1 0 ∧
    mixed.fittedMass (cubicTarget (7 / 11)) = ![1903 / 6750, 81 / 250, 8 / 27, 22 / 225] ∧
      mixed.ExactLaw pool cubicDegree (cubicTarget (7 / 11)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply Certificate.exact_law_of_displacement <;> decide +kernel

/-- The off-grid denominator of the physical node `3 / 10` excludes every
fully used exact fit on this five-node pool, for all precisions and fits. -/
theorem no_singleton_fit (c : Certificate 5 3) (nonneg : ∀ k j, 0 ≤ c.mix k j)
    (used : ∀ k, 0 < ∑ j, c.mix k j) : ¬ ∀ j i, c.coordinateError pool cubicDegree j i = 0 := by
  intro zero
  have single := c.node_power_width_eq_zero_of_zero_errors pool cubicDegree nonneg used zero 1 0
  have divides := (power_width_eq_zero_iff _ _ _ _ _).mp single
  rw [show (pool.node 1).den = 10 by decide +kernel, show cubicDegree 0 = 1 from rfl] at divides
  have five : 5 ∣ 2 ^ c.precision := (by decide : 5 ∣ 10 ^ 1).trans divides
  exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow five)

end RationalPool

/-- info: 'Max.BackwardEulerExactFitPoolControls.Dyadic.mixed_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dyadic.mixed_exact

/-- info: 'Max.BackwardEulerExactFitPoolControls.Dyadic.four_nodes_force_nonpositive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dyadic.four_nodes_force_nonpositive

/-- info: 'Max.BackwardEulerExactFitPoolControls.Dyadic.fresh_pure_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dyadic.fresh_pure_exact

end Max.BackwardEulerExactFitPoolControls
