import Navier.CyclicTail.Harmonic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Logic.Equiv.Bool

/-! Directional weights for distant harmonics, including the reverse trip. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

private theorem harmonic_single (m : ℕ) (c : ℝ) (k : Wave) (u : Vec) :
    harmonic m c (lp.single 2 k u) =
      c • ∑ s, lp.single 2 (jumpInput m s k) (jumpBlock m (!s) (jumpInput m s k) u) := by
  refine lp.ext (funext fun l => ?_)
  simp only [harmonic_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply]
  congr 1
  rw [← Equiv.sum_comp Equiv.boolNot]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.boolNot_apply]
  by_cases h : l = jumpInput m s k
  · rw [h, jumpInput_reverse, lp.single_apply_self, lp.single_apply_self]
  · have hn : jumpInput m (!s) l ≠ k := by
      intro he
      apply h
      rw [← he]
      simpa using (jumpInput_reverse m (!s) l).symm
    rw [lp.single_apply_ne _ _ _ hn, jumpBlock_zero, lp.single_apply_ne _ _ _ h]

private theorem row_norm (m : ℕ) (c : ℝ) (x : Lattice) (k : Wave) :
    ‖harmonic m c x k‖ ≤ |c| * (1 / 3 + (m : ℝ) / 9) *
      (‖x (jumpInput m true k)‖ + ‖x (jumpInput m false k)‖) := by
  rw [harmonic_apply, norm_smul, Real.norm_eq_abs, Fintype.sum_bool, mul_assoc, mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (jumpBlock_norm _ _ _ _) (jumpBlock_norm _ _ _ _))) (abs_nonneg _)

private theorem adjoint_row_norm (m : ℕ) (c : ℝ) (x : Lattice) (k : Wave) :
    ‖adjoint (harmonic m c) x k‖ ≤ |c| * (1 / 3 + (m : ℝ) / 9) *
      (‖x (jumpInput m true k)‖ + ‖x (jumpInput m false k)‖) := by
  let u := adjoint (harmonic m c) x k
  change ‖u‖ ≤ _
  by_cases hz : u = 0
  · rw [hz, norm_zero]
    positivity
  have edge (s : Bool) :
      |⟪x (jumpInput m s k), jumpBlock m (!s) (jumpInput m s k) u⟫_ℝ| ≤
        ‖x (jumpInput m s k)‖ * ((1 / 3 + (m : ℝ) / 9) * ‖u‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (jumpBlock_norm _ _ _ _) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← sq, ← real_inner_self_eq_norm_sq]
  change ⟪adjoint (harmonic m c) x k, u⟫_ℝ ≤ _
  rw [← lp.inner_single_right k u (adjoint (harmonic m c) x), adjoint_inner_left,
    harmonic_single, real_inner_smul_right, Fintype.sum_bool, inner_add_right,
    lp.inner_single_right, lp.inner_single_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (edge true) (edge false))) (abs_nonneg _)).trans_eq (by ring)

private theorem shifted_mass (m : ℕ) (s : Bool) (x : Lattice) :
    HasSum (fun k => ‖x (jumpInput m s k)‖ ^ 2) (‖x‖ ^ 2) := by
  let e : Wave ≃ Wave :=
    { toFun := jumpInput m s
      invFun := jumpInput m (!s)
      left_inv := jumpInput_reverse m s
      right_inv := fun k => by simpa using jumpInput_reverse m (!s) k }
  exact e.hasSum_iff.mpr (realization.parseval x)

/-- Both directions use the same two permutations of the input mass. -/
private theorem weighted_rows (m : ℕ) (T : Lattice →L[ℝ] Lattice) (p : Wave → ℝ)
    {W a : ℝ} (hp : ∀ k, 0 < p k) (hT : ∀ x k, T x k = p k • x k)
    (hr : ∀ k s, p k ≤ W * p (jumpInput m s k)) (ha : 0 ≤ a) (x y : Lattice)
    (h : ∀ k, ‖y k‖ ≤ a * (‖x (jumpInput m true k)‖ + ‖x (jumpInput m false k)‖)) :
    ‖T y‖ ≤ 2 * a * W * ‖T x‖ := by
  have hW : 0 < W := pos_of_mul_pos_left ((hp 0).trans_le (hr 0 true)) (hp _).le
  apply le_of_sq_le_sq _ (by positivity)
  have total := ((shifted_mass m true (T x)).add (shifted_mass m false (T x))).mul_left
    (2 * (a * W) ^ 2)
  refine (hasSum_le ?_ (realization.parseval (T y)) total).trans_eq (by ring)
  intro k
  have step (s : Bool) :
      p k * ‖x (jumpInput m s k)‖ ≤ W * ‖T x (jumpInput m s k)‖ := by
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (hp _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr k s) (norm_nonneg _)
  have bound : ‖T y k‖ ≤ a * W * (‖T x (jumpInput m true k)‖ + ‖T x (jumpInput m false k)‖) := by
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (hp _)]
    refine (mul_le_mul_of_nonneg_left (h k) (hp k).le).trans ?_
    rw [mul_left_comm, mul_add, mul_assoc a W, mul_add W]
    exact mul_le_mul_of_nonneg_left (add_le_add (step true) (step false)) ha
  refine (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans ?_
  rw [mul_pow, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (‖T x (jumpInput m true k)‖ - ‖T x (jumpInput m false k)‖)]

theorem harmonic_weighted (m : ℕ) (c : ℝ) (T : Lattice →L[ℝ] Lattice) (p : Wave → ℝ)
    {W : ℝ} (hp : ∀ k, 0 < p k) (hT : ∀ x k, T x k = p k • x k)
    (hr : ∀ k s, p k ≤ W * p (jumpInput m s k)) (x : Lattice) :
    ‖T (harmonic m c x)‖ ≤ 2 * |c| * (1 / 3 + (m : ℝ) / 9) * W * ‖T x‖ ∧
    ‖T (adjoint (harmonic m c) x)‖ ≤ 2 * |c| * (1 / 3 + (m : ℝ) / 9) * W * ‖T x‖ := by
  rw [mul_assoc 2 |c|]
  exact ⟨weighted_rows m T p hp hT hr (by positivity) x _ (row_norm m c x),
    weighted_rows m T p hp hT hr (by positivity) x _ (adjoint_row_norm m c x)⟩

theorem harmonic_series_summable (c W : ℕ → ℝ) (hW : ∀ m, 1 ≤ W m)
    (hs : Summable (fun m => 2 * |c m| * (1 / 3 + (m : ℝ) / 9) * W m)) :
    Summable (fun m => harmonic m (c m)) := by
  refine Summable.of_norm_bounded hs fun m => (harmonic_norm m (c m)).trans ?_
  exact le_mul_of_one_le_right (by positivity) (hW m)

/-- Pass through the operator-norm sum by continuity of adjoint, evaluation and T. -/
theorem harmonic_series_weighted (c W : ℕ → ℝ) (T : Lattice →L[ℝ] Lattice) (p : Wave → ℝ)
    {E : Lattice →L[ℝ] Lattice} {η : ℝ} (hp : ∀ k, 0 < p k)
    (hT : ∀ x k, T x k = p k • x k) (hr : ∀ m k s, p k ≤ W m * p (jumpInput m s k))
    (hE : HasSum (fun m => harmonic m (c m)) E)
    (hη : HasSum (fun m => 2 * |c m| * (1 / 3 + (m : ℝ) / 9) * W m) η) (x : Lattice) :
    ‖T (E x)‖ ≤ η * ‖T x‖ ∧ ‖T (adjoint E x)‖ ≤ η * ‖T x‖ := by
  let eval := T.comp (ContinuousLinearMap.apply ℝ Lattice x)
  have each (m : ℕ) := harmonic_weighted m (c m) T p hp hT (hr m) x
  exact ⟨(hE.map eval eval.continuous).norm_le_of_bounded (hη.mul_right ‖T x‖)
      (fun m => (each m).1),
    ((hE.map adjoint adjoint.continuous).map eval eval.continuous).norm_le_of_bounded
      (hη.mul_right ‖T x‖) (fun m => (each m).2)⟩

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.harmonic_weighted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_weighted

/-- info: 'Navier.CyclicTail.Lattice.harmonic_series_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_series_summable

/-- info: 'Navier.CyclicTail.Lattice.harmonic_series_weighted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_series_weighted
