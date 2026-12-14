import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncommuting Full-Rank Irrational Pair: Relational Triangle Repair (Benchmark C1)

Mechanizes the refutation of independent unit-box invariants on Benchmark C1
(`X = 1/8 * [[5,1],[1,3]]`, `V = diag(1/2, 1/4)`, slack `-1/1024` at
`(0, 1/8, 1/2, 1/4)`) and the positive uniform repair across coalescing
irrational eigenvalues (`0 < e <= 1/8`) via the relational invariant triangle
`0 <= 2y <= x <= 5/8` and the 9-corner convex variance theorem.
-/

namespace Max.Hypotheses.CoupledDynamics.NoncommutingIrrationalPair

set_option autoImplicit false

noncomputable section

/-- Exact quadratic slack `v^T H_1(W) v` for Benchmark C1 (`G = I_2`, `f = e_1`,
`k = 1`, `W = diag(a, b) * [[x, y], [y, x - 2y]]`). -/
def c1Slack (x y a b v0 v1 : ℝ) : ℝ :=
  let p := a * x
  let q := a * y
  let r := b * y
  let w := b * (x - 2 * y)
  (2 * p - 2 * p ^ 2 - r ^ 2) * v0 ^ 2 +
    2 * (q - 2 * p * q - r * w) * v0 * v1 +
    (1 - 2 * q ^ 2 - w ^ 2) * v1 ^ 2

/-- H1 counterexample: the admitted unit-box corner `(x, y) = (0, 1/8)` paired
with the actual second-run anchor `(a, b) = (1/2, 1/4)` gives negative slack. -/
theorem c1_unit_box_counterexample :
    c1Slack 0 (1 / 8) (1 / 2) (1 / 4) 1 0 = -(1 / 1024) := by
  unfold c1Slack
  norm_num

/-- Physical coordinate update for `X_e = [[1/2 + e, e], [e, 1/2 - e]]`. -/
def c1StepX (e x y : ℝ) : ℝ := (1 / 2 + e) * x + e * y
def c1StepY (e x y : ℝ) : ℝ := e * x + (1 / 2 - e) * y

/-- Relational invariant triangle `0 <= 2y <= x <= 5/8` for `X_e`. -/
def InC1Triangle (x y : ℝ) : Prop :=
  0 ≤ y ∧ 2 * y ≤ x ∧ x ≤ 5 / 8

/-- Relational invariant triangle `0 <= 2b <= a <= 1/2` for `V = diag(1/2, 1/4)`. -/
def InVTriangle (a b : ℝ) : Prop :=
  0 ≤ b ∧ 2 * b ≤ a ∧ a ≤ 1 / 2

/-- Positive repair for H1: the relational triangle `InC1Triangle` contains the
anchor `(1/2 + e, e)` and is preserved by `X_e` uniformly for all `0 < e <= 1/8`. -/
theorem c1_anchor_in_triangle {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 8) :
    InC1Triangle (1 / 2 + e) e := by
  refine ⟨by linarith, by linarith, by linarith⟩

theorem c1_coalescing_triangle_step {e x y : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 8)
    (h : InC1Triangle x y) : InC1Triangle (c1StepX e x y) (c1StepY e x y) := by
  rcases h with ⟨hy, h2y, hx⟩
  unfold InC1Triangle c1StepX c1StepY
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · -- x' - 2y' = (1/2 - e)(x - 2y) + e*y >= 0
    nlinarith
  · -- x' <= (1/2 + 3e/2) * x <= (11/16) * (5/8) < 5/8
    nlinarith

theorem c1_v_anchor_in_triangle : InVTriangle (1 / 2) (1 / 4) := by
  unfold InVTriangle
  norm_num

theorem c1_v_triangle_step {a b : ℝ} (h : InVTriangle a b) :
    InVTriangle (a / 2) (b / 4) := by
  rcases h with ⟨hb, h2b, ha⟩
  unfold InVTriangle
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Auxiliary 2x2 PSD criterion via exact square completion. -/
private lemma quad2_nonneg {A B C v0 v1 : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hDet : B ^ 2 ≤ A * C) : 0 ≤ A * v0 ^ 2 + 2 * B * v0 * v1 + C * v1 ^ 2 := by
  by_cases hA0 : A = 0
  · subst hA0
    have hB0 : B = 0 := by nlinarith
    subst hB0
    nlinarith [sq_nonneg v1]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmul : 0 ≤ A * (A * v0 ^ 2 + 2 * B * v0 * v1 + C * v1 ^ 2) := by
      have hrewrite :
          A * (A * v0 ^ 2 + 2 * B * v0 * v1 + C * v1 ^ 2) =
            (A * v0 + B * v1) ^ 2 + (A * C - B ^ 2) * v1 ^ 2 := by ring
      rw [hrewrite]
      nlinarith [sq_nonneg (A * v0 + B * v1), sq_nonneg v1]
    nlinarith

/-- Convex combination of C1 slack is bounded below by the weighted average of
corner slacks (since `C = I_2 + e_1 e_1^T >= 0` makes `-c1Slack` convex in `W`). -/
private lemma c1Slack_convex_step
    {t p1 q1 r1 w1 p2 q2 r2 w2 v0 v1 : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let quad := fun p q r w =>
      (2 * p - 2 * p ^ 2 - r ^ 2) * v0 ^ 2 +
        2 * (q - 2 * p * q - r * w) * v0 * v1 +
        (1 - 2 * q ^ 2 - w ^ 2) * v1 ^ 2
    t * quad p1 q1 r1 w1 + (1 - t) * quad p2 q2 r2 w2 ≤
      quad (t * p1 + (1 - t) * p2) (t * q1 + (1 - t) * q2)
           (t * r1 + (1 - t) * r2) (t * w1 + (1 - t) * w2) := by
  intro quad
  have hdiff :
      quad (t * p1 + (1 - t) * p2) (t * q1 + (1 - t) * q2)
           (t * r1 + (1 - t) * r2) (t * w1 + (1 - t) * w2) -
        (t * quad p1 q1 r1 w1 + (1 - t) * quad p2 q2 r2 w2) =
      t * (1 - t) *
        (2 * ((p1 - p2) * v0 + (q1 - q2) * v1) ^ 2 +
          ((r1 - r2) * v0 + (w1 - w2) * v1) ^ 2) := by
    dsimp [quad]
    ring
  have hnonneg :
      0 ≤ t * (1 - t) *
        (2 * ((p1 - p2) * v0 + (q1 - q2) * v1) ^ 2 +
          ((r1 - r2) * v0 + (w1 - w2) * v1) ^ 2) := by
    have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    nlinarith [sq_nonneg ((p1 - p2) * v0 + (q1 - q2) * v1),
      sq_nonneg ((r1 - r2) * v0 + (w1 - w2) * v1)]
  linarith

/-- All 9 extreme-point pairs of `InC1Triangle × InVTriangle` have PSD slack. -/
private lemma c1_corner_00 (a b v0 v1 : ℝ) : 0 ≤ c1Slack 0 0 a b v0 v1 := by
  unfold c1Slack
  nlinarith [sq_nonneg v1]

private lemma c1_corner_v00 (x y v0 v1 : ℝ) : 0 ≤ c1Slack x y 0 0 v0 v1 := by
  unfold c1Slack
  nlinarith [sq_nonneg v1]

private lemma c1_corner_11 (v0 v1 : ℝ) : 0 ≤ c1Slack (5 / 8) 0 (1 / 2) 0 v0 v1 := by
  unfold c1Slack
  apply quad2_nonneg <;> norm_num

private lemma c1_corner_12 (v0 v1 : ℝ) : 0 ≤ c1Slack (5 / 8) 0 (1 / 2) (1 / 4) v0 v1 := by
  unfold c1Slack
  apply quad2_nonneg <;> norm_num

private lemma c1_corner_21 (v0 v1 : ℝ) : 0 ≤ c1Slack (5 / 8) (5 / 16) (1 / 2) 0 v0 v1 := by
  unfold c1Slack
  apply quad2_nonneg <;> norm_num

private lemma c1_corner_22 (v0 v1 : ℝ) : 0 ≤ c1Slack (5 / 8) (5 / 16) (1 / 2) (1 / 4) v0 v1 := by
  unfold c1Slack
  apply quad2_nonneg <;> norm_num

/-- Convexity along the `(x, y)` triangle at a fixed `(a, b)`. -/
private lemma c1_on_x_triangle {a b x y v0 v1 : ℝ}
    (h0 : 0 ≤ c1Slack 0 0 a b v0 v1)
    (h1 : 0 ≤ c1Slack (5 / 8) 0 a b v0 v1)
    (h2 : 0 ≤ c1Slack (5 / 8) (5 / 16) a b v0 v1)
    (hT : InC1Triangle x y) : 0 ≤ c1Slack x y a b v0 v1 := by
  rcases hT with ⟨hy, h2y, hx⟩
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := by linarith
    simpa [hx0, hy0] using h0
  · have hxpos : 0 < x := lt_of_le_of_ne (by linarith) (Ne.symm hx0)
    -- Step 1: convex combination on the upper edge `x = 5/8` at `s = 2y / x ∈ [0, 1]`.
    set s : ℝ := 2 * y / x
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hxpos.le
    have hs1 : s ≤ 1 := (div_le_one hxpos).2 h2y
    have hedge : 0 ≤ c1Slack (5 / 8) (s * (5 / 16)) a b v0 v1 := by
      have hconv := c1Slack_convex_step
        (t := s)
        (p1 := a * (5 / 8)) (q1 := a * (5 / 16)) (r1 := b * (5 / 16)) (w1 := b * (5 / 8 - 2 * (5 / 16)))
        (p2 := a * (5 / 8)) (q2 := a * 0) (r2 := b * 0) (w2 := b * (5 / 8 - 2 * 0))
        (v0 := v0) (v1 := v1) hs0 hs1
      have hcomb : 0 ≤ s * c1Slack (5 / 8) (5 / 16) a b v0 v1 +
          (1 - s) * c1Slack (5 / 8) 0 a b v0 v1 := by nlinarith
      have hmatch :
          c1Slack (5 / 8) (s * (5 / 16)) a b v0 v1 =
            (2 * (s * (a * (5 / 8)) + (1 - s) * (a * (5 / 8))) -
                2 * (s * (a * (5 / 8)) + (1 - s) * (a * (5 / 8))) ^ 2 -
                (s * (b * (5 / 16)) + (1 - s) * (b * 0)) ^ 2) * v0 ^ 2 +
              2 * ((s * (a * (5 / 16)) + (1 - s) * (a * 0)) -
                2 * (s * (a * (5 / 8)) + (1 - s) * (a * (5 / 8))) *
                  (s * (a * (5 / 16)) + (1 - s) * (a * 0)) -
                (s * (b * (5 / 16)) + (1 - s) * (b * 0)) *
                  (s * (b * (5 / 8 - 2 * (5 / 16))) + (1 - s) * (b * (5 / 8 - 2 * 0)))) * v0 * v1 +
              (1 - 2 * (s * (a * (5 / 16)) + (1 - s) * (a * 0)) ^ 2 -
                (s * (b * (5 / 8 - 2 * (5 / 16))) + (1 - s) * (b * (5 / 8 - 2 * 0))) ^ 2) * v1 ^ 2 := by
        unfold c1Slack
        ring
      rw [hmatch]
      dsimp only [c1Slack] at hcomb hconv
      linarith
    -- Step 2: convex combination from `(0, 0)` to `(5/8, s * 5/16)` at `t = 8x / 5 ∈ [0, 1]`.
    set t : ℝ := 8 * x / 5
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have htx : t * (5 / 8) = x := by dsimp [t]; ring
    have hty : t * (s * (5 / 16)) = y := by
      dsimp [t, s]
      field_simp [hx0]
      ring
    have hconv2 := c1Slack_convex_step
      (t := t)
      (p1 := a * (5 / 8)) (q1 := a * (s * (5 / 16))) (r1 := b * (s * (5 / 16)))
      (w1 := b * (5 / 8 - 2 * (s * (5 / 16))))
      (p2 := a * 0) (q2 := a * 0) (r2 := b * 0) (w2 := b * (0 - 2 * 0))
      (v0 := v0) (v1 := v1) ht0 ht1
    have hcomb2 : 0 ≤ t * c1Slack (5 / 8) (s * (5 / 16)) a b v0 v1 +
        (1 - t) * c1Slack 0 0 a b v0 v1 := by nlinarith
    have hmatch2 :
        c1Slack x y a b v0 v1 =
          (2 * (t * (a * (5 / 8)) + (1 - t) * (a * 0)) -
              2 * (t * (a * (5 / 8)) + (1 - t) * (a * 0)) ^ 2 -
              (t * (b * (s * (5 / 16))) + (1 - t) * (b * 0)) ^ 2) * v0 ^ 2 +
            2 * ((t * (a * (s * (5 / 16))) + (1 - t) * (a * 0)) -
              2 * (t * (a * (5 / 8)) + (1 - t) * (a * 0)) *
                (t * (a * (s * (5 / 16))) + (1 - t) * (a * 0)) -
              (t * (b * (s * (5 / 16))) + (1 - t) * (b * 0)) *
                (t * (b * (5 / 8 - 2 * (s * (5 / 16)))) + (1 - t) * (b * (0 - 2 * 0)))) * v0 * v1 +
            (1 - 2 * (t * (a * (s * (5 / 16))) + (1 - t) * (a * 0)) ^ 2 -
              (t * (b * (5 / 8 - 2 * (s * (5 / 16)))) + (1 - t) * (b * (0 - 2 * 0))) ^ 2) * v1 ^ 2 := by
      unfold c1Slack
      rw [← htx, ← hty]
      ring
    rw [hmatch2]
    dsimp only [c1Slack] at hcomb2 hconv2
    linarith

/-- Convexity along the `(a, b)` triangle at a fixed `(x, y)`. -/
private lemma c1_on_v_triangle {x y a b v0 v1 : ℝ}
    (h0 : 0 ≤ c1Slack x y 0 0 v0 v1)
    (h1 : 0 ≤ c1Slack x y (1 / 2) 0 v0 v1)
    (h2 : 0 ≤ c1Slack x y (1 / 2) (1 / 4) v0 v1)
    (hV : InVTriangle a b) : 0 ≤ c1Slack x y a b v0 v1 := by
  rcases hV with ⟨hb, h2b, ha⟩
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by linarith
    simpa [ha0, hb0] using h0
  · have hapos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
    set s : ℝ := 2 * b / a
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hapos.le
    have hs1 : s ≤ 1 := (div_le_one hapos).2 h2b
    have hedge : 0 ≤ c1Slack x y (1 / 2) (s * (1 / 4)) v0 v1 := by
      have hconv := c1Slack_convex_step
        (t := s)
        (p1 := (1 / 2) * x) (q1 := (1 / 2) * y) (r1 := (1 / 4) * y) (w1 := (1 / 4) * (x - 2 * y))
        (p2 := (1 / 2) * x) (q2 := (1 / 2) * y) (r2 := 0 * y) (w2 := 0 * (x - 2 * y))
        (v0 := v0) (v1 := v1) hs0 hs1
      have hcomb : 0 ≤ s * c1Slack x y (1 / 2) (1 / 4) v0 v1 +
          (1 - s) * c1Slack x y (1 / 2) 0 v0 v1 := by nlinarith
      have hmatch :
          c1Slack x y (1 / 2) (s * (1 / 4)) v0 v1 =
            (2 * (s * ((1 / 2) * x) + (1 - s) * ((1 / 2) * x)) -
                2 * (s * ((1 / 2) * x) + (1 - s) * ((1 / 2) * x)) ^ 2 -
                (s * ((1 / 4) * y) + (1 - s) * (0 * y)) ^ 2) * v0 ^ 2 +
              2 * ((s * ((1 / 2) * y) + (1 - s) * ((1 / 2) * y)) -
                2 * (s * ((1 / 2) * x) + (1 - s) * ((1 / 2) * x)) *
                  (s * ((1 / 2) * y) + (1 - s) * ((1 / 2) * y)) -
                (s * ((1 / 4) * y) + (1 - s) * (0 * y)) *
                  (s * ((1 / 4) * (x - 2 * y)) + (1 - s) * (0 * (x - 2 * y)))) * v0 * v1 +
              (1 - 2 * (s * ((1 / 2) * y) + (1 - s) * ((1 / 2) * y)) ^ 2 -
                (s * ((1 / 4) * (x - 2 * y)) + (1 - s) * (0 * (x - 2 * y))) ^ 2) * v1 ^ 2 := by
        unfold c1Slack
        ring
      rw [hmatch]
      dsimp only [c1Slack] at hcomb hconv
      linarith
    set t : ℝ := 2 * a
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hta : t * (1 / 2) = a := by dsimp [t]; ring
    have htb : t * (s * (1 / 4)) = b := by
      dsimp [t, s]
      field_simp [ha0]
      ring
    have hconv2 := c1Slack_convex_step
      (t := t)
      (p1 := (1 / 2) * x) (q1 := (1 / 2) * y) (r1 := (s * (1 / 4)) * y)
      (w1 := (s * (1 / 4)) * (x - 2 * y))
      (p2 := 0 * x) (q2 := 0 * y) (r2 := 0 * y) (w2 := 0 * (x - 2 * y))
      (v0 := v0) (v1 := v1) ht0 ht1
    have hcomb2 : 0 ≤ t * c1Slack x y (1 / 2) (s * (1 / 4)) v0 v1 +
        (1 - t) * c1Slack x y 0 0 v0 v1 := by nlinarith
    have hmatch2 :
        c1Slack x y a b v0 v1 =
          (2 * (t * ((1 / 2) * x) + (1 - t) * (0 * x)) -
              2 * (t * ((1 / 2) * x) + (1 - t) * (0 * x)) ^ 2 -
              (t * (s * (1 / 4) * y) + (1 - t) * (0 * y)) ^ 2) * v0 ^ 2 +
            2 * ((t * ((1 / 2) * y) + (1 - t) * (0 * y)) -
              2 * (t * ((1 / 2) * x) + (1 - t) * (0 * x)) *
                (t * ((1 / 2) * y) + (1 - t) * (0 * y)) -
              (t * (s * (1 / 4) * y) + (1 - t) * (0 * y)) *
                (t * (s * (1 / 4) * (x - 2 * y)) + (1 - t) * (0 * (x - 2 * y)))) * v0 * v1 +
            (1 - 2 * (t * ((1 / 2) * y) + (1 - t) * (0 * y)) ^ 2 -
              (t * (s * (1 / 4) * (x - 2 * y)) + (1 - t) * (0 * (x - 2 * y))) ^ 2) * v1 ^ 2 := by
      unfold c1Slack
      rw [← hta, ← htb]
      ring
    rw [hmatch2]
    dsimp only [c1Slack] at hcomb2 hconv2
    linarith

/-- Positive theorem for H1 repair: every `(x, y) ∈ P_C` and `(a, b) ∈ P_V`
satisfies `v^T H_1(W) v >= 0`, certifying Benchmark C1 across all depths and
uniformly through root coalescence `0 < e <= 1/8`. -/
theorem c1_triangle_product_nonneg {x y a b : ℝ}
    (hT : InC1Triangle x y) (hV : InVTriangle a b) (v0 v1 : ℝ) :
    0 ≤ c1Slack x y a b v0 v1 := by
  apply c1_on_v_triangle _ _ _ hV
  · exact c1_corner_v00 x y v0 v1
  · exact c1_on_x_triangle (c1_corner_00 (1 / 2) 0 v0 v1)
      (c1_corner_11 v0 v1) (c1_corner_21 v0 v1) hT
  · exact c1_on_x_triangle (c1_corner_00 (1 / 2) (1 / 4) v0 v1)
      (c1_corner_12 v0 v1) (c1_corner_22 v0 v1) hT

end

end Max.Hypotheses.CoupledDynamics.NoncommutingIrrationalPair
