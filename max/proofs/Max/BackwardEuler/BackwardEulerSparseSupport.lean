import Max.BackwardEuler.BackwardEulerMomentDiscovery
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Additive support queries from covered critical points -/

namespace Max.LossRelative

open Set
open scoped BigOperators Matrix Topology

set_option autoImplicit false
noncomputable section

/-- The unshifted score of a sparse moment column. -/
def sparsePowerScore {I : Type*} [Fintype I] (coeff : I → ℝ) (degree : I → ℕ) (x : ℝ) : ℝ :=
  ∑ i, coeff i * x ^ degree i

/-- The derivative of the score, with the factors the sparse root cover must use. -/
theorem sparsePowerScore_deriv {I : Type*} [Fintype I] (coeff : I → ℝ)
    (degree : I → ℕ) (x : ℝ) :
    deriv (sparsePowerScore coeff degree) x =
      ∑ i, coeff i * (degree i : ℝ) * x ^ (degree i - 1) := by
  apply HasDerivAt.deriv
  unfold sparsePowerScore
  have term (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun y : ℝ => coeff i * y ^ degree i)
        (coeff i * (degree i : ℝ) * x ^ (degree i - 1)) x := by
    simpa only [mul_assoc] using (hasDerivAt_pow (degree i) x).const_mul (coeff i)
  convert HasDerivAt.sum term using 1
  funext y
  simp only [Finset.sum_apply]

private theorem power_distance {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  have nonneg : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  have unit : max |x| |y| ≤ 1 := max_le
    (by simpa only [abs_of_nonneg hx.1] using hx.2) (by simpa only [abs_of_nonneg hy.1] using hy.2)
  calc
    _ ≤ |x - y| * (n : ℝ) * max |x| |y| ^ (n - 1) := abs_pow_sub_pow_le x y n
    _ ≤ |x - y| * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ nonneg unit)
      (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by rw [mul_one, mul_comm]

/-- The additive cost of moving a normalized sparse score's base. -/
theorem sparsePowerScore_distance {I : Type*} [Fintype I] {coeff : I → ℝ} {degree : I → ℕ}
    {D : ℕ} (degreeBound : ∀ i, degree i ≤ D) (normalized : ∑ i, |coeff i| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |sparsePowerScore coeff degree x - sparsePowerScore coeff degree y| ≤ (D : ℝ) * |x - y| := by
  unfold sparsePowerScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |coeff i * x ^ degree i - coeff i * y ^ degree i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |coeff i| * ((D : ℝ) * |x - y|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((power_distance hx hy _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeBound i)) (abs_nonneg _))) (abs_nonneg _)
    _ = (∑ i, |coeff i|) * ((D : ℝ) * |x - y|) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) normalized

/-- Project a rounded root center to the feasible base window. -/
def projectMomentBase (base x : ℝ) : ℝ := min 1 (max base x)

theorem projectMomentBase_mem {base x : ℝ} (hb : base ≤ 1) :
    projectMomentBase base x ∈ Icc base 1 :=
  ⟨le_min hb (le_max_left _ _), min_le_left _ _⟩

private theorem projected_distance {base exact : ℝ} (hx : exact ∈ Icc base 1) (x : ℝ) :
    |exact - projectMomentBase base x| ≤ |exact - x| := by
  unfold projectMomentBase
  by_cases low : x < base
  · rw [max_eq_left low.le, min_eq_right (hx.1.trans hx.2),
      abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr (low.le.trans hx.1))]
    linarith only [low]
  · rw [max_eq_right (le_of_not_gt low)]
    by_cases high : 1 < x
    · rw [min_eq_left high.le, abs_of_nonpos (sub_nonpos.mpr hx.2),
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans high.le))]
      linarith only [high]
    · rw [min_eq_right (le_of_not_gt high)]

/-- Coverage error and rounding error both enter the candidate radius. -/
theorem projected_root_cover {base exact center rounded δ : ℝ} (hx : exact ∈ Icc base 1)
    (cover : |exact - center| ≤ δ) (round : |center - rounded| ≤ δ) :
    |exact - projectMomentBase base rounded| ≤ 2 * δ := by
  have triangle := abs_add_le (exact - center) (center - rounded)
  rw [show exact - center + (center - rounded) = exact - rounded by ring] at triangle
  exact (projected_distance hx rounded).trans (by linarith only [triangle, cover, round])

/-- The checked table includes the endpoints and a feasible node near every
interior zero of the actual derivative. -/
structure SparseSupportCover {I J : Type*} [Fintype I]
    (coeff : I → ℝ) (degree : I → ℕ) (base radius : ℝ) (node : J → ℝ) : Prop where
  radius_nonneg : 0 ≤ radius
  feasible : ∀ j, node j ∈ Icc base 1
  left : ∃ j, node j = base
  right : ∃ j, node j = 1
  near_critical : ∀ x ∈ Ioo base 1,
    (∑ i, coeff i * (degree i : ℝ) * x ^ (degree i - 1)) = 0 →
      ∃ j, |x - node j| ≤ radius

/-- One of the submitted feasible nodes is within the additive support error
of the continuous maximum, regardless of ties or multiple roots. -/
theorem SparseSupportCover.good_node {I J : Type*} [Fintype I] {coeff : I → ℝ}
    {degree : I → ℕ} {base radius : ℝ} {node : J → ℝ} {D : ℕ}
    (cover : SparseSupportCover coeff degree base radius node)
    (hb : 0 ≤ base) (degreeBound : ∀ i, degree i ≤ D) (normalized : ∑ i, |coeff i| ≤ 1) :
    ∃ j, ∀ x ∈ Icc base 1, sparsePowerScore coeff degree x ≤
      sparsePowerScore coeff degree (node j) + (D : ℝ) * radius := by
  have baseLe : base ≤ 1 := by
    obtain ⟨j, eq⟩ := cover.left
    simpa only [eq] using (cover.feasible j).2
  let f := sparsePowerScore coeff degree
  have continuous : Continuous f := by unfold f sparsePowerScore; fun_prop
  obtain ⟨opt, interval, maximum⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr baseLe) continuous.continuousOn
  obtain ⟨j, near⟩ : ∃ j, |opt - node j| ≤ radius := by
    rcases eq_or_lt_of_le interval.1 with atBase | left
    · obtain ⟨j, atNode⟩ := cover.left
      refine ⟨j, ?_⟩
      simp only [← atBase, atNode, sub_self, abs_zero]
      exact cover.radius_nonneg
    · rcases eq_or_lt_of_le interval.2 with atOne | right
      · obtain ⟨j, atNode⟩ := cover.right
        refine ⟨j, ?_⟩
        simp only [atOne, atNode, sub_self, abs_zero]
        exact cover.radius_nonneg
      · have atMaximum := maximum.isLocalMax (Icc_mem_nhds left right)
        have derivative : deriv (sparsePowerScore coeff degree) opt = 0 := atMaximum.deriv_eq_zero
        rw [sparsePowerScore_deriv] at derivative
        exact cover.near_critical opt ⟨left, right⟩ derivative
  have bound := sparsePowerScore_distance degreeBound normalized
    (show opt ∈ Icc (0 : ℝ) 1 from ⟨hb.trans interval.1, interval.2⟩)
    (show node j ∈ Icc (0 : ℝ) 1 from ⟨hb.trans (cover.feasible j).1, (cover.feasible j).2⟩)
  refine ⟨j, fun x hx => (maximum hx).trans ?_⟩
  have error := bound.trans (mul_le_mul_of_nonneg_left near (Nat.cast_nonneg D))
  dsimp [f]
  linarith only [le_abs_self (sparsePowerScore coeff degree opt - sparsePowerScore coeff degree (node j)), error]

/-- A submitted greatest lower endpoint gives a feasible approximate optimizer.
A bound on every upper endpoint gives a continuous support bound. -/
theorem SparseSupportCover.checked_query {I J : Type*} [Fintype I] {coeff : I → ℝ}
    {degree : I → ℕ} {base radius : ℝ} {node : J → ℝ} {D : ℕ}
    (cover : SparseSupportCover coeff degree base radius node) (hb : 0 ≤ base)
    (degreeBound : ∀ i, degree i ≤ D) (normalized : ∑ i, |coeff i| ≤ 1)
    (lo hi : J → ℝ) (encloses : ∀ j, sparsePowerScore coeff degree (node j) ∈ Icc (lo j) (hi j))
    (selected : J) (best : ∀ j, lo j ≤ lo selected) {width upper : ℝ}
    (narrow : ∀ j, hi j - lo j ≤ width) (top : ∀ j, hi j ≤ upper) :
    (∀ x ∈ Icc base 1, sparsePowerScore coeff degree x ≤
        sparsePowerScore coeff degree (node selected) + ((D : ℝ) * radius + width)) ∧
      (∀ x ∈ Icc base 1, sparsePowerScore coeff degree x ≤ upper + (D : ℝ) * radius) := by
  obtain ⟨j, good⟩ := cover.good_node hb degreeBound normalized
  constructor
  · intro x hx
    linarith only [good x hx, (encloses j).2, (encloses selected).1, best j, narrow j]
  · intro x hx
    exact (good x hx).trans (add_le_add ((encloses j).2.trans (top j)) le_rfl)

/-- The selected score satisfies the normalized oracle premise of a discovery
cut at the given nonzero center. -/
theorem SparseSupportCover.moment_query {m : ℕ} {J : Type*} {u : Fin m → ℝ} (nonzero : u ≠ 0)
    {degree : Fin m → ℕ} {base radius : ℝ} {node : J → ℝ} {D : ℕ}
    (cover : SparseSupportCover (momentQueryDirection u) degree base radius node)
    (hb : 0 ≤ base) (degreeBound : ∀ i, degree i ≤ D)
    (lo hi : J → ℝ)
    (encloses : ∀ j, sparsePowerScore (momentQueryDirection u) degree (node j) ∈ Icc (lo j) (hi j))
    (selected : J) (best : ∀ j, lo j ≤ lo selected) {width upper : ℝ}
    (narrow : ∀ j, hi j - lo j ≤ width) (top : ∀ j, hi j ≤ upper) :
    ∀ x : Icc base 1, momentQueryDirection u ⬝ᵥ (fun i => (x : ℝ) ^ degree i) ≤
      momentQueryDirection u ⬝ᵥ (fun i => node selected ^ degree i) + ((D : ℝ) * radius + width) := by
  have unit : ∑ i, |momentQueryDirection u i| ≤ 1 := (momentQueryDirection_unit nonzero).le
  have query := (cover.checked_query hb degreeBound unit lo hi encloses selected best narrow top).1
  intro x
  exact query x x.property

/-- Sign-aligned scores have exact endpoint optimizers, including a constant score. -/
theorem sparsePowerScore_monotoneOn {I : Type*} [Fintype I] {coeff : I → ℝ} (degree : I → ℕ)
    (nonneg : ∀ i, 0 ≤ coeff i) : MonotoneOn (sparsePowerScore coeff degree) (Ici 0) := by
  intro x hx y _ ordered
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ordered (degree i)) (nonneg i)

theorem sparsePowerScore_antitoneOn {I : Type*} [Fintype I] {coeff : I → ℝ} (degree : I → ℕ)
    (nonpos : ∀ i, coeff i ≤ 0) : AntitoneOn (sparsePowerScore coeff degree) (Ici 0) := by
  intro x hx y _ ordered
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx ordered (degree i)) (nonpos i)

/-- Even exact endpoint scores need a coverage premise to bound an interior maximum. -/
theorem endpoint_scores_miss_interior :
    ∃ coeff : Fin 2 → ℝ, ∃ degree : Fin 2 → ℕ,
      (∑ i, |coeff i| ≤ 1) ∧
      sparsePowerScore coeff degree 0 = 0 ∧ sparsePowerScore coeff degree 1 = 0 ∧
      sparsePowerScore coeff degree (1 / 2) = 1 / 8 := by
  refine ⟨![1 / 2, -1 / 2], ![1, 2], ?_⟩
  norm_num [sparsePowerScore, Fin.sum_univ_two]

/-- info: 'Max.LossRelative.SparseSupportCover.checked_query' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseSupportCover.checked_query

end

end Max.LossRelative
