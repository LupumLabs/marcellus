import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive coordinates supply rational orbit covers and finite anchor weights. -/

namespace Max.RationalBoxOrbit

open Matrix
open scoped BigOperators

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of each corner choose either zero or their upper bound. -/
def corners (upper : ι → ℚ) : Set (ι → ℚ) :=
  Set.range fun select : ι → Bool => fun i => if select i then upper i else 0

omit [DecidableEq ι] in
theorem corners_finite (upper : ι → ℚ) : (corners upper).Finite :=
  Set.finite_range _

omit [DecidableEq ι] in
theorem hull_corners {upper : ι → ℚ} (nonneg : 0 ≤ upper) :
    convexHull ℚ (corners upper) = Set.Icc 0 upper := by
  have vertices : corners upper = Set.univ.pi (fun i => ({0, upper i} : Set ℚ)) := by
    ext x
    constructor
    · rintro ⟨select, rfl⟩ i _
      cases choose : select i <;> simp [choose]
    · intro h
      refine ⟨fun i => decide (x i ≠ 0), ?_⟩
      funext i
      have member := h i (Set.mem_univ i)
      by_cases zero : x i = 0
      · simp [zero]
      · have high : x i = upper i := by simpa [zero] using member
        change (if decide (x i ≠ 0) = true then upper i else 0) = x i
        rw [if_pos (decide_eq_true zero)]
        exact high.symm
  have interval (i : ι) : convexHull ℚ {0, upper i} = Set.Icc 0 (upper i) :=
    (convexHull_pair 0 (upper i)).trans (segment_eq_Icc (nonneg i))
  rw [vertices, convexHull_pi]
  simp_rw [interval]
  ext x
  simp [Set.mem_pi, Set.mem_Icc, Pi.le_def, forall_and]

/-- These rational checks suffice for an invariant box and a common retained
anchor weight. The diagonal check makes the residual map nonnegative. -/
structure Certificate (step : Matrix ι ι ℚ) (upper : ι → ℚ) where
  weight : ℚ
  weight_pos : 0 < weight
  weight_lt_one : weight < 1
  upper_nonneg : 0 ≤ upper
  entry_nonneg : ∀ i j, 0 ≤ step i j
  diagonal : ∀ i, weight ≤ step i i
  upper_step : step *ᵥ upper ≤ upper

omit [DecidableEq ι] in
private theorem mulVec_mono {step : Matrix ι ι ℚ}
    (nonneg : ∀ i j, 0 ≤ step i j) {x y : ι → ℚ} (le : x ≤ y) :
    step *ᵥ x ≤ step *ᵥ y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nonneg i j)

omit [DecidableEq ι] in
theorem Certificate.step_mem_box {step : Matrix ι ι ℚ} {upper : ι → ℚ}
    (cert : Certificate step upper) {x : ι → ℚ} (point : x ∈ Set.Icc 0 upper) :
    step *ᵥ x ∈ Set.Icc 0 upper := by
  refine ⟨?_, (mulVec_mono cert.entry_nonneg point.2).trans cert.upper_step⟩
  simpa using mulVec_mono cert.entry_nonneg point.1

theorem Certificate.orbit_mem_box {step : Matrix ι ι ℚ} {upper anchor : ι → ℚ}
    (cert : Certificate step upper) (inside : anchor ∈ Set.Icc 0 upper) (n : ℕ) :
    step ^ n *ᵥ anchor ∈ Set.Icc 0 upper := by
  classical
  induction n with
  | zero => simpa using inside
  | succ n covered =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact cert.step_mem_box covered

theorem Certificate.residual_mem_box {step : Matrix ι ι ℚ} {upper : ι → ℚ}
    (cert : Certificate step upper) {x : ι → ℚ} (point : x ∈ Set.Icc 0 upper) :
    ∃ y ∈ Set.Icc 0 upper, step *ᵥ x = cert.weight • x + (1 - cert.weight) • y := by
  let residual : Matrix ι ι ℚ := step - cert.weight • 1
  have residual_nonneg (i j : ι) : 0 ≤ residual i j := by
    by_cases same : i = j
    · subst j
      simpa [residual] using sub_nonneg.mpr (cert.diagonal i)
    · simpa [residual, Matrix.one_apply, same] using cert.entry_nonneg i j
  have sub_mul (z : ι → ℚ) : residual *ᵥ z = step *ᵥ z - cert.weight • z := by
    simp [residual, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have lt : 0 < 1 - cert.weight := sub_pos.mpr cert.weight_lt_one
  refine ⟨fun i => (residual *ᵥ x) i / (1 - cert.weight), ⟨?_, ?_⟩, ?_⟩
  · intro i
    have lb : 0 ≤ residual *ᵥ x := by
      simpa using mulVec_mono residual_nonneg point.1
    exact div_nonneg (lb i) lt.le
  · intro i
    apply (div_le_iff₀ lt).mpr
    have hb := mulVec_mono residual_nonneg point.2 i
    rw [sub_mul upper] at hb
    have limit := cert.upper_step i
    change (residual *ᵥ x) i ≤ (step *ᵥ upper) i - cert.weight * upper i at hb
    linarith only [hb, limit]
  · funext i
    have h := congrFun (sub_mul x) i
    change (residual *ᵥ x) i = (step *ᵥ x) i - cert.weight * x i at h
    change (step *ᵥ x) i = cert.weight * x i +
      (1 - cert.weight) * ((residual *ᵥ x) i / (1 - cert.weight))
    rw [mul_div_cancel₀ _ lt.ne', h]
    ring

/-- Each finite iterate retains at least the corresponding power of the
weight at the anchor, with the remaining mass on the rational box corners. -/
theorem Certificate.retainedAnchor {step : Matrix ι ι ℚ} {upper anchor : ι → ℚ}
    (cert : Certificate step upper) (inside : anchor ∈ Set.Icc 0 upper) (n : ℕ) :
    ∃ tail ∈ convexHull ℚ (corners upper),
      step ^ n *ᵥ anchor = cert.weight ^ n • anchor + (1 - cert.weight ^ n) • tail := by
  rw [hull_corners cert.upper_nonneg]
  obtain ⟨first, first_inside, first_eq⟩ := cert.residual_mem_box inside
  induction n with
  | zero => exact ⟨anchor, inside, by simp⟩
  | succ n ih =>
    obtain ⟨y, yi, eq⟩ := ih
    let q := cert.weight ^ n
    let c := 1 - q * cert.weight
    have q0 : 0 ≤ q := pow_nonneg cert.weight_pos.le _
    have q1 : q ≤ 1 := pow_le_one₀ cert.weight_pos.le cert.weight_lt_one.le
    have c0 : 0 < c :=
      sub_pos.mpr ((mul_le_of_le_one_left cert.weight_pos.le q1).trans_lt cert.weight_lt_one)
    let l := q * (1 - cert.weight) / c
    let r := (1 - q) / c
    have l0 : 0 ≤ l := div_nonneg (mul_nonneg q0 (sub_nonneg.mpr cert.weight_lt_one.le)) c0.le
    have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr q1) c0.le
    have sum : l + r = 1 := by
      dsimp only [l, r]
      rw [← add_div, div_eq_iff c0.ne']
      dsimp only [c]
      ring
    have next_inside := cert.step_mem_box yi
    refine ⟨l • first + r • (step *ᵥ y), ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg l0 (first_inside.1 i)) (mul_nonneg r0 (next_inside.1 i))
    · intro i
      change l * first i + r * (step *ᵥ y) i ≤ upper i
      calc
        _ ≤ l * upper i + r * upper i :=
          add_le_add (mul_le_mul_of_nonneg_left (first_inside.2 i) l0)
            (mul_le_mul_of_nonneg_left (next_inside.2 i) r0)
        _ = upper i := by rw [← add_mul, sum, one_mul]
    rw [pow_succ' step n, ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, first_eq, pow_succ cert.weight]
    funext i
    change q * (cert.weight * anchor i + (1 - cert.weight) * first i) +
      (1 - q) * (step *ᵥ y) i =
        q * cert.weight * anchor i + c * (l * first i + r * (step *ᵥ y) i)
    dsimp only [l, r]
    field_simp [c0.ne']
    ring

end
end Max.RationalBoxOrbit

/-- info: 'Max.RationalBoxOrbit.Certificate.retainedAnchor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RationalBoxOrbit.Certificate.retainedAnchor
