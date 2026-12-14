import Max.Remeshing.MovingPlanarEventCover
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact distinct-real-root counts in degree at most two

Completing the square gives a rational center and squared radius for either sign of
the leading coefficient. For a positive squared radius, both open-interval tests use
only rational signs and strict square comparisons. Real square roots occur only in
the proof relating those tests to the finite sets used by the sign cover.
-/

namespace Max.MovingPlanar.QuadraticRootCount

open Polynomial BranchHeatRootCover

set_option autoImplicit false

private inductive Shape where
  | empty
  | point (center : ℚ)
  | pair (center radiusSq : ℚ) (positive : 0 < radiusSq)

private def ofSquare (center radiusSq : ℚ) : Shape :=
  if h : 0 < radiusSq then .pair center radiusSq h
  else if radiusSq = 0 then .point center else .empty

private def classify (p : ℚ[X]) : Shape :=
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  if a = 0 then
    if b = 0 then .empty else .point (-c / b)
  else
    let center := -b / (2 * a)
    ofSquare center (center ^ 2 - c / a)

private def Shape.total : Shape → ℕ
  | .empty => 0
  | .point _ => 1
  | .pair _ _ _ => 2

/-- Test strict bounds on a positive square root with exact rational arithmetic. -/
private def positiveInOpen (radiusSq lo hi : ℚ) : ℕ :=
  if (lo < 0 ∨ lo ^ 2 < radiusSq) ∧ 0 < hi ∧ radiusSq < hi ^ 2 then 1 else 0

private def Shape.inOpen (s : Shape) (lo hi : ℚ) : ℕ :=
  match s with
  | .empty => 0
  | .point center => if lo < center ∧ center < hi then 1 else 0
  | .pair center radiusSq _ =>
      positiveInOpen radiusSq (center - hi) (center - lo) +
      positiveInOpen radiusSq (lo - center) (hi - center)

/-- Global distinct-real-root count for nonzero polynomials of degree at most two. -/
def total (p : ℚ[X]) : ℕ := (classify p).total

/-- Distinct roots strictly between rational endpoints, on the same supported domain. -/
def inOpen (p : ℚ[X]) (lo hi : ℚ) : ℕ := (classify p).inOpen lo hi

theorem realEval_eq_coeffs {p : ℚ[X]} (hd : p.natDegree ≤ 2) (x : ℝ) :
    realEval p x = (p.coeff 0 : ℝ) + (p.coeff 1 : ℝ) * x + (p.coeff 2 : ℝ) * x ^ 2 := by
  have h := congrArg (fun f : ℚ[X] => realEval f x) (p.as_sum_range' 3 (by omega))
  simpa [Finset.sum_range_succ, realEval] using h

private noncomputable def Shape.roots : Shape → Finset ℝ
  | .empty => ∅
  | .point center => {(center : ℝ)}
  | .pair center radiusSq _ =>
      {(center : ℝ) - Real.sqrt radiusSq, (center : ℝ) + Real.sqrt radiusSq}

private theorem mem_ofSquare (center radiusSq : ℚ) (x : ℝ) :
    x ∈ (ofSquare center radiusSq).roots ↔ (x - center) ^ 2 = (radiusSq : ℝ) := by
  rcases lt_trichotomy radiusSq 0 with hn | rfl | hp
  · have hn' : (radiusSq : ℝ) < 0 := by exact_mod_cast hn
    simp only [ofSquare, dif_neg hn.not_gt, if_neg hn.ne, Shape.roots, Finset.notMem_empty,
      false_iff]
    exact ne_of_gt (hn'.trans_le (sq_nonneg _))
  · simp [ofSquare, Shape.roots, sub_eq_zero]
  · have hp' : (0 : ℝ) < radiusSq := by exact_mod_cast hp
    simp only [ofSquare, dif_pos hp, Shape.roots, Finset.mem_insert, Finset.mem_singleton]
    conv_rhs => rw [← Real.sq_sqrt hp'.le, sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith

private theorem completeSquare {a : ℚ} (b c : ℚ) (ha : a ≠ 0) (x : ℝ) :
    (c : ℝ) + b * x + a * x ^ 2 = 0 ↔
      (x - ((-b / (2 * a) : ℚ) : ℝ)) ^ 2 = (((-b / (2 * a)) ^ 2 - c / a : ℚ) : ℝ) := by
  push_cast
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have factor : (c : ℝ) + b * x + a * x ^ 2 =
      a * ((x - -b / (2 * a)) ^ 2 - ((-b / (2 * a)) ^ 2 - c / a)) := by
    field_simp
    ring
  rw [factor, mul_eq_zero, or_iff_right ha', sub_eq_zero]

private theorem classified_roots {p : ℚ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 2) :
    realRoots p = (classify p).roots := by
  ext x
  rw [mem_realRoots hp, realEval_eq_coeffs hd]
  by_cases ha : p.coeff 2 = 0
  · by_cases hb : p.coeff 1 = 0
    · have hc : p.coeff 0 ≠ 0 := by
        intro hc
        apply hp
        simpa [Finset.sum_range_succ, ha, hb, hc] using p.as_sum_range' 3 (by omega)
      simp [classify, Shape.roots, ha, hb, hc]
    · have hb' : (p.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast hb
      simp [classify, ha, hb, Shape.roots]
      rw [eq_div_iff hb']
      constructor <;> intro h <;> linarith only [h]
  · simp only [classify, if_neg ha, mem_ofSquare]
    exact completeSquare _ _ ha x

private theorem pair_ne (m d : ℚ) (hd : 0 < d) :
    (m : ℝ) - Real.sqrt d ≠ (m : ℝ) + Real.sqrt d := by
  have h := Real.sqrt_pos.mpr (show (0 : ℝ) < d by exact_mod_cast hd)
  linarith

theorem total_correct {p : ℚ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 2) :
    total p = (realRoots p).card := by
  rw [total, classified_roots hp hd]
  cases classify p with
  | empty => rfl
  | point m => simp [Shape.total, Shape.roots]
  | pair m d h => exact (Finset.card_pair (pair_ne m d h)).symm

private theorem rat_lt_sqrt (x d : ℚ) :
    (x : ℝ) < Real.sqrt d ↔ x < 0 ∨ x ^ 2 < d := by
  by_cases hx : x < 0
  · exact iff_of_true ((show (x : ℝ) < 0 by exact_mod_cast hx).trans_le (Real.sqrt_nonneg _))
      (.inl hx)
  · rw [Real.lt_sqrt (show (0 : ℝ) ≤ x by exact_mod_cast le_of_not_gt hx)]
    simp only [hx, false_or]
    norm_cast

private theorem sqrt_lt_rat (d x : ℚ) :
    Real.sqrt d < (x : ℝ) ↔ 0 < x ∧ d < x ^ 2 := by
  by_cases hx : 0 < x
  · rw [Real.sqrt_lt' (show (0 : ℝ) < x by exact_mod_cast hx)]
    simp only [hx, true_and]
    norm_cast
  · have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hx
    simp [hx, not_lt_of_ge (hx'.trans (Real.sqrt_nonneg _))]

private theorem positiveInOpen_eq (d lo hi : ℚ) :
    positiveInOpen d lo hi =
      if (lo : ℝ) < Real.sqrt d ∧ Real.sqrt d < (hi : ℝ) then 1 else 0 := by
  simp only [positiveInOpen, rat_lt_sqrt, sqrt_lt_rat]

private theorem card_filter_pair (a b : ℝ) (h : a ≠ b) (P : ℝ → Prop) [DecidablePred P] :
    (({a, b} : Finset ℝ).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) := by
  by_cases ha : P a <;> by_cases hb : P b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, h]

private theorem Shape.inOpen_eq (s : Shape) (lo hi : ℚ) :
    s.inOpen lo hi = (s.roots.filter (fun x => (lo : ℝ) < x ∧ x < (hi : ℝ))).card := by
  cases s with
  | empty => rfl
  | point m =>
      by_cases h : lo < m ∧ m < hi <;>
        simp [Shape.inOpen, Shape.roots, Finset.filter_singleton, h]
  | pair m d h =>
      simp only [Shape.inOpen, Shape.roots, positiveInOpen_eq, Rat.cast_sub,
        card_filter_pair _ _ (pair_ne m d h)]
      have lower : ((m : ℝ) - hi < Real.sqrt d ∧ Real.sqrt d < m - lo) ↔
          (lo : ℝ) < m - Real.sqrt d ∧ m - Real.sqrt d < hi := by
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      have upper : ((lo : ℝ) - m < Real.sqrt d ∧ Real.sqrt d < hi - m) ↔
          (lo : ℝ) < m + Real.sqrt d ∧ m + Real.sqrt d < hi := by
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      simp only [lower, upper]

theorem inOpen_correct {k : ℕ} {p : ℚ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 2)
    (r : Isolator k) : inOpen p r.lo r.hi = (intervalRoots p r).card := by
  rw [inOpen, Shape.inOpen_eq, intervalRoots, classified_roots hp hd]
  congr 1
  ext x
  simp [Isolator.interval]

namespace Controls

private def poly (constant linear quadratic : ℚ) : ℚ[X] :=
  (Quadratic.mk constant linear quadratic).toPolynomial

theorem constantAndAffine :
    let p := poly 1 (-2) 0
    total (poly (-3) 0 0) = 0 ∧ inOpen (poly (-3) 0 0) (-1) 1 = 0 ∧
      total p = 1 ∧ inOpen p 0 1 = 1 ∧
      inOpen p 0 (1 / 2) = 0 ∧ inOpen p (1 / 2) 1 = 0 := by
  decide +kernel

theorem negativeAndZeroDiscriminants :
    let repeated := poly (-1) 4 (-4)
    total (poly 1 0 1) = 0 ∧ inOpen (poly 1 0 1) (-10) 10 = 0 ∧
      total repeated = 1 ∧ inOpen repeated 0 1 = 1 ∧
      inOpen repeated 0 (1 / 2) = 0 ∧ inOpen repeated (1 / 2) 1 = 0 := by
  decide +kernel

theorem distinctRationalEndpoints :
    let p := poly 0 (-3 / 2) 1
    total p = 2 ∧ inOpen p 0 (3 / 2) = 0 ∧
      inOpen p (-1) (3 / 2) = 1 ∧ inOpen p 0 2 = 1 ∧ inOpen p (-1) 2 = 2 := by
  decide +kernel

/-- The roots of the downward-opening polynomial are (1 - √2) and (1 + √2). -/
theorem irrationalPair :
    let p := poly 1 2 (-1)
    total p = 2 ∧ inOpen p (-1 / 2) (-2 / 5) = 1 ∧ inOpen p (12 / 5) (5 / 2) = 1 ∧
      inOpen p (-2 / 5) (12 / 5) = 0 ∧ inOpen p (-1) 3 = 2 ∧ inOpen p 3 (-1) = 0 := by
  decide +kernel

end Controls

end Max.MovingPlanar.QuadraticRootCount
