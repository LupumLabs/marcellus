import Navier.Semantics.PascalConversion

/-! Midpoint row updates and the polynomial meaning of their two edge vectors. -/

namespace Navier.Semantics.CasteljauSubdivision

open Finset BernsteinEnclosure

noncomputable section

def blend (t : ℝ) (values : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - t) * values k + t * values (k + 1)

def ascending : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, values => values
  | count + 1, values =>
      let row := ascending count values
      Function.update row count ((row count + row (count + 1)) / 2)

theorem skip_equal_midpoint (a b : ℝ) :
    (if a = b then a else (a + b) / 2) = (a + b) / 2 := by
  split_ifs with h
  · rw [h]; ring
  · rfl

theorem ascending_value (count : ℕ) (values : ℕ → ℝ) (k : ℕ) :
    ascending count values k = if k < count then blend (1 / 2) values k else values k := by
  induction count generalizing k with
  | zero => simp [ascending]
  | succ count ih =>
    rw [ascending]
    by_cases hk : k = count
    · subst k
      simp only [Function.update_self, ih, lt_self_iff_false, if_false,
        show ¬ count + 1 < count by omega, show count < count + 1 by omega, if_true, blend]
      ring
    · rw [Function.update_of_ne hk, ih]
      have h : (k < count + 1) = (k < count) := propext (by omega)
      simp only [h]

def rows (t : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, values => values
  | count + 1, values => rows t count (blend t values)

theorem blend_commute (s t : ℝ) (values : ℕ → ℝ) :
    blend s (blend t values) = blend t (blend s values) := by
  funext k
  simp only [blend]
  ring

theorem rows_blend (s t : ℝ) (count : ℕ) (values : ℕ → ℝ) :
    rows s count (blend t values) = blend t (rows s count values) := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih => rw [rows, blend_commute, ih]; rfl

theorem rows_congr (t : ℝ) (count k : ℕ) (a b : ℕ → ℝ)
    (h : ∀ i, i ≤ k + count → a i = b i) : rows t count a k = rows t count b k := by
  induction count generalizing a b with
  | zero => exact h k (by omega)
  | succ count ih =>
    apply ih
    intro i hi
    simp only [blend, h i (by omega), h (i + 1) (by omega)]

def triangle (degree : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, values => values
  | steps + 1, values => ascending (degree - steps) (triangle degree steps values)

theorem triangle_value (degree steps k : ℕ) (values : ℕ → ℝ)
    (h : k + steps ≤ degree) :
    triangle degree steps values k = rows (1 / 2) steps values k := by
  induction steps generalizing k with
  | zero => rfl
  | succ steps ih =>
    rw [triangle, ascending_value, if_pos (by omega : k < degree - steps)]
    simp only [blend, ih k (by omega), ih (k + 1) (by omega)]
    rw [rows, rows_blend]
    rfl

def curve (degree : ℕ) (values : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (degree + 1), values k * weight degree k x

theorem curve_step (degree : ℕ) (values : ℕ → ℝ) (x : ℝ) :
    curve (degree + 1) values x = curve degree (blend x values) x := by
  have h := sum_choose_succ_mul (fun i j => values i * x ^ i * (1 - x) ^ j) degree
  unfold curve
  simp_rw [weight_formula]
  calc
    _ = ∑ i ∈ range (degree + 2), ((degree + 1).choose i : ℝ) *
        (values i * x ^ i * (1 - x) ^ (degree + 1 - i)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := h
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have he : degree + 1 - i = (degree - i) + 1 := by simp only [mem_range] at hi; omega
      rw [he, pow_succ, pow_succ]
      unfold blend
      ring

theorem rows_curve (degree : ℕ) (values : ℕ → ℝ) (x : ℝ) :
    rows x degree values 0 = curve degree values x := by
  induction degree generalizing values with
  | zero => simp [rows, curve, weight_formula]
  | succ degree ih => rw [rows, ih, ← curve_step]

def left (t : ℝ) (values : ℕ → ℝ) (k : ℕ) : ℝ := rows t k values 0

def right (t : ℝ) (degree : ℕ) (values : ℕ → ℝ) (k : ℕ) : ℝ :=
  rows t (degree - k) values k

def reverse (degree : ℕ) (values : ℕ → ℝ) (k : ℕ) : ℝ := values (degree - k)

theorem left_blend (s t : ℝ) (values : ℕ → ℝ) :
    blend t (left s values) = left s (blend (s * t) values) := by
  funext k
  simp only [blend, left, rows, rows_blend]
  ring

theorem left_curve (degree : ℕ) (values : ℕ → ℝ) (s t : ℝ) :
    curve degree (left s values) t = curve degree values (s * t) := by
  simp only [← rows_curve]
  induction degree generalizing values with
  | zero => rfl
  | succ degree ih => rw [rows, left_blend, ih]; rfl

theorem rows_reverse (steps degree k : ℕ) (values : ℕ → ℝ) (t : ℝ)
    (h : k + steps ≤ degree) :
    rows t steps (reverse degree values) k =
      rows (1 - t) steps values (degree - steps - k) := by
  induction steps generalizing degree values with
  | zero => simp [rows, reverse]
  | succ steps ih =>
    rw [rows]
    have he : rows t steps (blend t (reverse degree values)) k =
        rows t steps (reverse (degree - 1) (blend (1 - t) values)) k := by
      apply rows_congr
      intro i hi
      have ha : degree - i = degree - 1 - i + 1 := by omega
      have hb : degree - (i + 1) = degree - 1 - i := by omega
      simp only [blend, reverse, ha, hb]
      ring
    rw [he, ih _ _ (by omega)]
    have hk : degree - 1 - steps - k = degree - (steps + 1) - k := by omega
    rw [hk]
    rfl

theorem reverse_curve (degree : ℕ) (values : ℕ → ℝ) (t : ℝ) :
    curve degree (reverse degree values) t = curve degree values (1 - t) := by
  simp only [← rows_curve]
  simpa using rows_reverse degree degree 0 values t (by omega)

theorem right_reverse (degree k : ℕ) (values : ℕ → ℝ) (t : ℝ) (hk : k ≤ degree) :
    right t degree values k = reverse degree (left (1 - t) (reverse degree values)) k := by
  simp only [right, reverse, left]
  have h := rows_reverse (degree - k) degree 0 values (1 - t) (by omega)
  simpa [reverse, Nat.sub_sub_self hk] using h.symm

theorem curve_congr (degree : ℕ) (a b : ℕ → ℝ) (t : ℝ)
    (h : ∀ k, k ≤ degree → a k = b k) : curve degree a t = curve degree b t := by
  apply sum_congr rfl
  intro k hk
  rw [h k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem right_curve (degree : ℕ) (values : ℕ → ℝ) (s t : ℝ) :
    curve degree (right s degree values) t = curve degree values (s + (1 - s) * t) := by
  calc
    _ = curve degree (reverse degree (left (1 - s) (reverse degree values))) t :=
      curve_congr degree _ _ t (fun k hk => right_reverse degree k values s hk)
    _ = _ := by
      rw [reverse_curve, left_curve, reverse_curve]
      congr 1
      ring

end
end Navier.Semantics.CasteljauSubdivision

/-- info: 'Navier.Semantics.CasteljauSubdivision.ascending_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.CasteljauSubdivision.ascending_value

/-- info: 'Navier.Semantics.CasteljauSubdivision.triangle_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.CasteljauSubdivision.triangle_value

/-- info: 'Navier.Semantics.CasteljauSubdivision.left_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.CasteljauSubdivision.left_curve

/-- info: 'Navier.Semantics.CasteljauSubdivision.right_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.CasteljauSubdivision.right_curve
