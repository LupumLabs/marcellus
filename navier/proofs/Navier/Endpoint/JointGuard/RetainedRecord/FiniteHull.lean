import Navier.Endpoint.JointGuard.Isolation
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Closed conditional inequalities on finite joint observations. The first coordinate
is the centered leading guard. The second is the gap left after errors and reserve. -/

namespace Navier.Endpoint.JointGuard.RetainedRecord

open Set
open scoped NNReal

/-- The producer's multiplier must be nonnegative. Zero slack at the cutoff is allowed. -/
def MultiplierValid (points : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ x ∈ points, 0 ≤ x.2 + s * x.1

theorem MultiplierValid.onHull {points : Set (ℝ × ℝ)} {s : ℝ}
    (valid : MultiplierValid points s) : MultiplierValid (convexHull ℝ points) s := by
  let halfspace : Set (ℝ × ℝ) := {x | 0 ≤ x.2 + s * x.1}
  have convex : Convex ℝ halfspace := by
    intro x hx y hy a b aNonneg bNonneg _
    change 0 ≤ x.2 + s * x.1 at hx
    change 0 ≤ y.2 + s * y.1 at hy
    change 0 ≤ (a * x.2 + b * y.2) + s * (a * x.1 + b * y.1)
    nlinarith only [mul_nonneg aNonneg hx, mul_nonneg bNonneg hy]
  exact ⟨valid.1, fun _ inHull => convexHull_min valid.2 convex inHull⟩

theorem MultiplierValid.safe {points : Set (ℝ × ℝ)} {s : ℝ}
    (valid : MultiplierValid points s) {x : ℝ × ℝ} (inHull : x ∈ convexHull ℝ points)
    (antecedent : x.1 ≤ 0) : 0 ≤ x.2 :=
  (valid.onHull.2 x inHull).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos valid.1 antecedent))

private theorem pair_compatible {points : Set (ℝ × ℝ)}
    (safe : ∀ x ∈ convexHull ℝ points, x.1 ≤ 0 → 0 ≤ x.2)
    {x y : ℝ × ℝ} (hx : x ∈ points) (hy : y ∈ points) (neg : x.1 < 0) (pos : 0 < y.1) :
    -y.2 / y.1 ≤ x.2 / -x.1 := by
  let d := y.1 - x.1
  have dPos : 0 < d := sub_pos.mpr (neg.trans pos)
  let a := y.1 / d
  let b := -x.1 / d
  have mass : a + b = 1 := by
    change y.1 / d + -x.1 / d = 1
    rw [← add_div, ← sub_eq_add_neg]
    exact div_self dPos.ne'
  have inHull : a • x + b • y ∈ convexHull ℝ points :=
    convex_convexHull ℝ points (subset_convexHull ℝ points hx) (subset_convexHull ℝ points hy)
      (div_nonneg pos.le dPos.le) (div_nonneg (neg_nonneg.mpr neg.le) dPos.le) mass
  have left : (a • x + b • y).1 = 0 := by
    change a * x.1 + b * y.1 = 0
    dsimp [a, b]
    field_simp [dPos.ne']
    ring
  have right := safe _ inHull left.le
  change 0 ≤ a * x.2 + b * y.2 at right
  have numerator : 0 ≤ y.1 * x.2 + -x.1 * y.2 := by
    have equal : (y.1 * x.2 + -x.1 * y.2) / d = a * x.2 + b * y.2 := by
      unfold a b
      ring
    have quotient : (0 : ℝ) ≤ (y.1 * x.2 + -x.1 * y.2) / d := by rwa [equal]
    simpa using (le_div_iff₀ dPos).mp quotient
  apply (div_le_div_iff₀ pos (neg_pos.mpr neg)).mpr
  nlinarith only [numerator]

/-- On finitely many vertices, a closed implication is equivalent to a single
nonnegative multiplier. The maximum includes zero for an empty or one-sided hull. -/
theorem finite_hull_safe_iff {m : ℕ} (vertex : Fin m → ℝ × ℝ) :
    (∀ x ∈ convexHull ℝ (range vertex), x.1 ≤ 0 → 0 ≤ x.2) ↔
      ∃ s, MultiplierValid (range vertex) s := by
  classical
  refine ⟨?_, fun ⟨_, checked⟩ _ inHull antecedent => checked.safe inHull antecedent⟩
  intro safe
  let lower : Option (Fin m) → ℝ :=
    fun k => k.elim 0 (fun i => if 0 < (vertex i).1 then -(vertex i).2 / (vertex i).1 else 0)
  obtain ⟨k, _, maximal⟩ := (Finset.univ : Finset (Option (Fin m))).exists_max_image lower (by simp)
  let s := lower k
  have nonneg : 0 ≤ s := maximal none (Finset.mem_univ _)
  refine ⟨s, nonneg, ?_⟩
  rintro x ⟨i, rfl⟩
  rcases lt_trichotomy (vertex i).1 0 with negative | zero | positive
  · have bound : s ≤ (vertex i).2 / -(vertex i).1 := by
      have slack := safe (vertex i) (subset_convexHull ℝ (range vertex) (mem_range_self i)) negative.le
      cases k with
      | none => exact div_nonneg slack (neg_nonneg.mpr negative.le)
      | some j =>
        change (if 0 < (vertex j).1 then -(vertex j).2 / (vertex j).1 else 0) ≤ (vertex i).2 / -(vertex i).1
        split_ifs with pos
        · exact pair_compatible safe (mem_range_self i) (mem_range_self j) negative pos
        · exact div_nonneg slack (neg_nonneg.mpr negative.le)
    have product := (le_div_iff₀ (neg_pos.mpr negative)).mp bound
    linarith only [product, mul_neg s (vertex i).1]
  · rw [zero, mul_zero, add_zero]
    exact safe _ (subset_convexHull ℝ (range vertex) (mem_range_self i)) zero.le
  · have bound := maximal (some i) (Finset.mem_univ _)
    change (if 0 < (vertex i).1 then -(vertex i).2 / (vertex i).1 else 0) ≤ s at bound
    rw [if_pos positive] at bound
    have product := (div_le_iff₀ positive).mp bound
    linarith only [product]

/-- Reuse the same physical row for every companion. The checker validates only the
projected hull inequalities, while the admitted relation supplies row coverage. -/
theorem isolation_of_vertex_multipliers {History Label : Type*} {reference : History}
    {family : ReferenceFamily History reference} {guard : History → ℝ → Label → ℝ} {k : Label}
    {n : ℕ} {lower upper : ℝ} {cover : ClosedCover n lower upper} {reserve : Fin n → Label → ℝ}
    (Row : Fin n → Type*) (storedK : (c : Fin n) → Row c → ℝ)
    (storedGap : (c : Fin n) → Row c → Label → ℝ) (etaK : Fin n → ℝ≥0) (etaGap : Fin n → Label → ℝ≥0)
    (positive : ∀ c i, i ≠ k → 0 < reserve c i)
    (interpreted : ∀ c, ∀ h ∈ family.members, ∀ t ∈ Icc (cover.left c) (cover.right c),
      ∃ row : Row c, |guard h t k - storedK c row| ≤ etaK c ∧
        ∀ i, i ≠ k → storedGap c row i - etaGap c i ≤ guard h t k - guard h t i)
    (count : Fin n → ℕ) (vertex : (c : Fin n) → Label → Fin (count c) → ℝ × ℝ)
    (s : Fin n → Label → ℝ)
    (covered : ∀ c (row : Row c) i, i ≠ k →
      (storedK c row - etaK c, storedGap c row i - etaGap c i - reserve c i) ∈
        convexHull ℝ (range (vertex c i)))
    (valid : ∀ c i, i ≠ k → MultiplierValid (range (vertex c i)) (s c i)) :
    ConditionalIsolation family guard k cover reserve := by
  refine (StoredGapCertificate.mk Row storedK storedGap etaK etaGap positive interpreted ?_).isolates
  intro c row antecedent i different
  have slack := (valid c i different).safe (covered c row i different) (sub_nonpos.mpr antecedent)
  linarith only [slack]

namespace Controls

private def crossing : Fin 2 → ℝ × ℝ := ![(-1, 1), (1, -3)]

/-- Both vertices pass a conditional test, while their intersection with the
closed antecedent fails. Testing only feasible input vertices misses the cut. -/
theorem feasible_vertices_miss_crossing :
    (∀ i, (crossing i).1 ≤ 0 → 0 ≤ (crossing i).2) ∧
      ∃ x ∈ convexHull ℝ (range crossing), x.1 = 0 ∧ x.2 < 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [crossing]
  · let x := (1 / 2 : ℝ) • crossing 0 + (1 / 2 : ℝ) • crossing 1
    refine ⟨x, convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self 0))
      (subset_convexHull ℝ _ (mem_range_self 1)) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
    · change (1 / 2 : ℝ) * (crossing 0).1 + (1 / 2 : ℝ) * (crossing 1).1 = 0
      norm_num [crossing]
    · change (1 / 2 : ℝ) * (crossing 0).2 + (1 / 2 : ℝ) * (crossing 1).2 < 0
      norm_num [crossing]

/-- The parabolic boundary reaches the cutoff with unbounded supporting slope. -/
def tangentRelation : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 1 ∧ x.2 ≤ 0 ∧ x.2 ^ 2 ≤ x.1}

theorem tangent_relation_convex : Convex ℝ tangentRelation := by
  intro x hx y hy a b ha hb mass
  obtain ⟨⟨xmin, xmax⟩, xneg, xsq⟩ := hx
  obtain ⟨⟨ymin, ymax⟩, yneg, ysq⟩ := hy
  have square : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 =
      a * b * (x.2 - y.2) ^ 2 := by
    linear_combination -(a * x.2 ^ 2 + b * y.2 ^ 2) * mass
  change (a * x.1 + b * y.1) ∈ Icc 0 1 ∧
    a * x.2 + b * y.2 ≤ 0 ∧ (a * x.2 + b * y.2) ^ 2 ≤ a * x.1 + b * y.1
  refine ⟨⟨add_nonneg (mul_nonneg ha xmin) (mul_nonneg hb ymin), ?_⟩,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha xneg) (mul_nonpos_of_nonneg_of_nonpos hb yneg), ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left xmax ha, mul_le_mul_of_nonneg_left ymax hb, mass]
  · linarith only [square, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2)),
      mul_le_mul_of_nonneg_left xsq ha, mul_le_mul_of_nonneg_left ysq hb]

theorem tangent_relation_compact : IsCompact tangentRelation := by
  have closed : IsClosed tangentRelation :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_snd continuous_const).inter (isClosed_le (continuous_snd.pow 2) continuous_fst))
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 : ℝ)) 0)).of_isClosed_subset closed
  rintro x ⟨first, second, square⟩
  refine ⟨first, ?_, second⟩
  by_contra! below
  have above : 1 < (-x.2) ^ 2 := by
    have nonneg : 0 ≤ -x.2 := neg_nonneg.mpr second
    simpa using (sq_lt_sq₀ zero_le_one nonneg).mpr (by linarith only [below])
  nlinarith only [above, square, first.2]

theorem tangent_relation_safe : ∀ x ∈ tangentRelation, x.1 ≤ 0 → 0 ≤ x.2 := by
  intro x ⟨_, _, square⟩ antecedent
  by_contra! negative
  exact ((sq_pos_of_ne_zero negative.ne).trans_le (square.trans antecedent)).false

theorem tangent_relation_no_multiplier : ¬ ∃ s, MultiplierValid tangentRelation s := by
  rintro ⟨s, nonneg, valid⟩
  have denominator : 0 < s + 1 := by linarith only [nonneg]
  let t : ℝ := 1 / (s + 1)
  have positive : 0 < t := div_pos zero_lt_one denominator
  have upper : t ≤ 1 := (div_le_iff₀ denominator).mpr (by linarith only [nonneg])
  have product : s * t < 1 := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ denominator]
    linarith
  have covered : (t ^ 2, -t) ∈ tangentRelation := by
    refine ⟨⟨sq_nonneg _, ?_⟩, neg_nonpos.mpr positive.le, by simp⟩
    nlinarith only [mul_le_mul upper upper positive.le (by norm_num : (0 : ℝ) ≤ 1)]
  have inequality := valid (t ^ 2, -t) covered
  change 0 ≤ -t + s * t ^ 2 at inequality
  nlinarith only [inequality, mul_lt_mul_of_pos_left product positive]

end Controls

end Navier.Endpoint.JointGuard.RetainedRecord
