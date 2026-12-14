import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite pools from a Euclidean moment ball -/

namespace Max.LossRelative

open Set Metric
open scoped BigOperators

set_option autoImplicit false
noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def axisPoint {m : ℕ} (a : E m) (ρ : ℝ) (j : Bool × Fin m) : E m :=
  a + EuclideanSpace.single j.2 (if j.1 then ρ else -ρ)

private theorem axisPoint_mem_closedBall {m : ℕ} (a : E m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (j : Bool × Fin m) : axisPoint a ρ j ∈ closedBall a ρ := by
  rw [mem_closedBall, dist_eq_norm, axisPoint, add_sub_cancel_left, PiLp.norm_single,
    Real.norm_eq_abs]
  cases j.1 <;> simp [abs_of_nonneg hρ]

private theorem sum_abs_le_norm_mul_sqrt {m : ℕ} (v : E m) :
    (∑ i, |v i|) ≤ ‖v‖ * Real.sqrt m := by
  simpa only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
    using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun _ => (1 : ℝ))

/-- The convex hull of the `2m` signed coordinate points at radius `ρ`
contains the Euclidean ball at radius `ρ / √m`. -/
private theorem closedBall_subset_of_axisPoints {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    {a : E m} {K : Set (E m)} (hconv : Convex ℝ K) (hpoints : ∀ j, axisPoint a ρ j ∈ K) :
    closedBall a (ρ / Real.sqrt m) ⊆ K := by
  classical
  let index : Fin m := ⟨0, hm⟩
  have hcenter : a ∈ K := by
    have havg : (1 / 2 : ℝ) • axisPoint a ρ (true, index) +
        (1 / 2 : ℝ) • axisPoint a ρ (false, index) = a := by
      ext j
      by_cases hj : j = index <;> simp [axisPoint, PiLp.add_apply, PiLp.smul_apply, hj] <;> ring
    rw [← havg]
    exact hconv (hpoints (true, index)) (hpoints (false, index)) (by norm_num) (by norm_num)
      (by norm_num)
  intro x hx
  let v := x - a
  let w (i : Fin m) := |v i| / ρ
  let value (i : Fin m) := if 0 ≤ v i then ρ else -ρ
  let y (i : Fin m) := a + EuclideanSpace.single i (value i)
  have hsum : (∑ i, w i) ≤ 1 := by
    have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)
    have hx' : ‖v‖ ≤ ρ / Real.sqrt m := by simpa only [mem_closedBall, dist_eq_norm] using hx
    simp only [w, ← Finset.sum_div]
    exact (div_le_iff₀ hρ).2 (by simpa only [one_mul] using
      (sum_abs_le_norm_mul_sqrt v).trans ((le_div_iff₀ hsqrt).1 hx'))
  have hy (i : Fin m) : y i ∈ K := by
    by_cases hi : 0 ≤ v i
    · simpa only [y, value, if_pos hi, axisPoint, Bool.true_eq, if_true] using hpoints (true, i)
    · simpa only [y, value, if_neg hi, axisPoint, Bool.false_eq_true, if_false] using hpoints (false, i)
  have hcoeff (i : Fin m) : w i * value i = v i := by
    by_cases hi : 0 ≤ v i
    · simp [w, value, hi, abs_of_nonneg hi, hρ.ne']
    · simp [w, value, hi, abs_of_neg (lt_of_not_ge hi), hρ.ne']
  have hsumCoords : (∑ i, w i • EuclideanSpace.single i (value i) : E m) = v := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    calc
      _ = w j * value j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Ne.symm hij]
        · simp
      _ = _ := hcoeff j
  let weights : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, w i) w
  let points : Fin (m + 1) → E m := Fin.cons a y
  have hn (j : Fin (m + 1)) : 0 ≤ weights j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact sub_nonneg.mpr hsum
    · exact div_nonneg (abs_nonneg _) hρ.le
  have hmass : ∑ j, weights j = 1 := by
    simp only [Fin.sum_univ_succ, weights, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
  have hmem (j : Fin (m + 1)) : points j ∈ K := Fin.cases hcenter hy j
  have hmean : (∑ j, weights j • points j) = x := by
    simp only [Fin.sum_univ_succ, weights, points, Fin.cons_zero, Fin.cons_succ, y, smul_add,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul, hsumCoords, v]
    abel
  rw [← hmean]
  exact hconv.sum_mem (fun j _ => hn j) hmass (fun j _ => hmem j)

/-- A ball of radius `ρ` in the full convex hull yields a pool of at most `2m(m+1)` points
whose hull contains the concentric ball of radius `ρ / √m`. -/
theorem exists_finite_pool_of_closedBall_subset_convexHull {m : ℕ} (hm : 0 < m)
    {ρ : ℝ} (hρ : 0 < ρ) {a : EuclideanSpace ℝ (Fin m)} {S : Set (EuclideanSpace ℝ (Fin m))}
    (ball : closedBall a ρ ⊆ convexHull ℝ S) :
    ∃ pool : Finset (EuclideanSpace ℝ (Fin m)), (pool : Set (EuclideanSpace ℝ (Fin m))) ⊆ S ∧
      pool.card ≤ 2 * m * (m + 1) ∧ closedBall a (ρ / Real.sqrt m) ⊆ convexHull ℝ (pool : Set (E m)) := by
  classical
  have haxis (j : Bool × Fin m) : axisPoint a ρ j ∈ convexHull ℝ S :=
    ball (axisPoint_mem_closedBall a hρ.le j)
  let supports (j : Bool × Fin m) := Caratheodory.minCardFinsetOfMemConvexHull (haxis j)
  let pool := (Finset.univ : Finset (Bool × Fin m)).biUnion supports
  have hsupport (j : Bool × Fin m) : (supports j : Set (E m)) ⊆ S :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq (haxis j)
  have hcard (j : Bool × Fin m) : (supports j).card ≤ m + 1 := by
    have hdim := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull
      (haxis j)).card_le_finrank_succ
    have hdim' := hdim.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, finrank_euclideanSpace_fin] using hdim'
  refine ⟨pool, ?_, ?_, closedBall_subset_of_axisPoints hm hρ (convex_convexHull ℝ _) ?_⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact hsupport j hj
  · simpa only [pool, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      using Finset.card_biUnion_le_card_mul Finset.univ supports (m + 1) (fun j _ => hcard j)
  · intro j
    apply convexHull_mono (s := (supports j : Set (E m))) ?_
      (Caratheodory.mem_minCardFinsetOfMemConvexHull (haxis j))
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩

/-- The finite pool can be indexed by source parameters, even if the curve has
multiple parameters for a moment vector. -/
theorem exists_finite_parameter_pool_of_closedBall_subset_convexHull {m : ℕ} (hm : 0 < m)
    {ρ : ℝ} (hρ : 0 < ρ) {a : EuclideanSpace ℝ (Fin m)} {T : Type*} {S : Set T}
    (φ : T → EuclideanSpace ℝ (Fin m)) (ball : closedBall a ρ ⊆ convexHull ℝ (φ '' S)) :
    ∃ pool : Finset T, (pool : Set T) ⊆ S ∧ pool.card ≤ 2 * m * (m + 1) ∧
      closedBall a (ρ / Real.sqrt m) ⊆ convexHull ℝ (φ '' (pool : Set T)) := by
  classical
  obtain ⟨points, hpoints, hcard, hball⟩ := exists_finite_pool_of_closedBall_subset_convexHull hm hρ ball
  have hpreimage (point : points) : ∃ x ∈ S, φ x = (point : E m) := hpoints point.2
  choose param hparam himage using hpreimage
  let pool := Finset.univ.image param
  refine ⟨pool, ?_, ?_, hball.trans (convexHull_mono ?_)⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hparam p
  · exact (Finset.card_image_le.trans_eq (by simp)).trans hcard
  · intro x hx
    let p : points := ⟨x, hx⟩
    exact ⟨param p, Finset.mem_image_of_mem param (Finset.mem_univ p), himage p⟩

end

end Max.LossRelative
