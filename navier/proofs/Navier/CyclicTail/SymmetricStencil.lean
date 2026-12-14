import Navier.CyclicTail.WeightedSquare
import Mathlib.Logic.Equiv.Bool

/-!
# The symmetric drift on single modes

Reversing the six shifts of a single mode identifies the adjoint on the full
lattice. Squaring the resulting stencil keeps every signed path to each endpoint.
-/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- The symmetric block from `l = neighbor k j s` to `k`. The two transport
terms subtract, while the two rank-one terms use opposite orientations. -/
def symBlock (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) : Vec :=
  let l := neighbor k j s
  let q := project l v
  let a := (weight k : ℝ)
  let b := (weight l : ℝ)
  let h := j + 1
  if tail k ∧ tail l then
    (3 / (2 * a * b)) • project k
      (((sign s : ℝ) * (l h : ℝ) * (a - b)) • q +
        (a * q j) • EuclideanSpace.single h 1 + (b * q h) • EuclideanSpace.single j 1)
  else 0

theorem symBlock_inner (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) :
    ⟪symBlock k j s v, u⟫_ℝ =
      (edge k j s (project k u) (project (neighbor k j s) v) +
        edge (neighbor k j s) j (!s) (project (neighbor k j s) v) (project k u)) / 2 := by
  dsimp only [symBlock, edge]
  rw [neighbor_reverse]
  by_cases ht : tail k ∧ tail (neighbor k j s)
  · have ha : 0 < (weight k : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast tail_weight ht.1)
    have hb : 0 < (weight (neighbor k j s) : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast tail_weight ht.2)
    have hcoord : neighbor k j s (j + 1) = k (j + 1) :=
      if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
    have hs : (sign (!s) : ℝ) = -(sign s : ℝ) := by cases s <;> simp [sign]
    simp only [if_pos ht, if_pos ht.symm, real_inner_smul_left, project_inner,
      inner_add_left, EuclideanSpace.inner_single_left, map_one, hcoord, hs,
      real_inner_comm (project k u) (project (neighbor k j s) v)]
    field_simp
    ring
  · rw [if_neg ht, if_neg ht, if_neg (mt And.symm ht)]
    simp

theorem symBlock_adjoint (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) :
    ⟪symBlock k j s v, u⟫_ℝ = ⟪v, symBlock (neighbor k j s) j (!s) u⟫_ℝ := by
  rw [symBlock_inner, real_inner_comm, symBlock_inner, neighbor_reverse, Bool.not_not, add_comm]

@[simp] theorem symBlock_zero (k : Wave) (j : Fin 3) (s : Bool) : symBlock k j s 0 = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [symBlock_adjoint, inner_zero_left, inner_zero_left]

theorem symBlock_sum (k : Wave) (j : Fin 3) (s : Bool) {ι : Type*} (F : Finset ι) (v : ι → Vec) :
    symBlock k j s (∑ i ∈ F, v i) = ∑ i ∈ F, symBlock k j s (v i) := by
  apply ext_inner_right ℝ
  intro u
  simp only [sum_inner, symBlock_adjoint k j s]

private theorem drift_coord (x : Lattice) (k : Wave) :
    drift x k = ∑ j, ∑ s, block k j s (x (neighbor k j s)) := by
  change operator x k - x k = _
  exact sub_eq_iff_eq_add.mpr ((realization.action x k).trans (add_comm _ _))

private theorem drift_single (k : Wave) (u : Vec) :
    drift (lp.single 2 k u) = ∑ j, ∑ s,
      lp.single 2 (neighbor k j s) (block (neighbor k j s) j (!s) u) := by
  refine lp.ext (funext fun l => ?_)
  simp only [drift_coord, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp Equiv.boolNot]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.boolNot_apply]
  by_cases h : l = neighbor k j s
  · rw [h, neighbor_reverse, lp.single_apply_self, lp.single_apply_self]
  · have hn : neighbor l j (!s) ≠ k := by
      intro e
      apply h
      rw [← e]
      simpa only [Bool.not_not] using (neighbor_reverse l j (!s)).symm
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ h]
    simp [block, project]

/-- Pair against a single mode to recover the adjoint contribution without
interchanging infinite sums. -/
theorem symDrift_apply (x : Lattice) (k : Wave) :
    symDrift x k = ∑ j, ∑ s, symBlock k j s (x (neighbor k j s)) := by
  apply ext_inner_right ℝ
  intro u
  rw [← lp.inner_single_right k u (symDrift x), symDrift, smul_apply, add_apply,
    real_inner_smul_left, inner_add_left, adjoint_inner_left, real_inner_comm (drift _) x,
    lp.inner_single_right, drift_coord, drift_single]
  simp only [sum_inner, lp.inner_single_left, block_inner, neighbor_reverse, symBlock_inner,
    ← Finset.sum_div, Finset.sum_add_distrib]
  ring

/-- All paths with endpoint `m` contribute to this single vector, including
the returns to `k` when `m = k`. -/
theorem symSquare_apply (k m : Wave) (v : Vec) :
    symDrift (symDrift (lp.single 2 m v)) k =
      ∑ j, ∑ s, ∑ i, ∑ t, if neighbor (neighbor k j s) i t = m then
        symBlock k j s (symBlock (neighbor k j s) i t v) else 0 := by
  simp only [symDrift_apply, symBlock_sum, lp.single_apply, Pi.single_apply, apply_ite,
    symBlock_zero]

end
end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.symBlock_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.symBlock_inner

/-- info: 'Navier.CyclicTail.Lattice.symDrift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.symDrift_apply

/-- info: 'Navier.CyclicTail.Lattice.symSquare_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.symSquare_apply
