import Navier.Analysis.ShearHill
import Mathlib.Analysis.Real.Sqrt

/-!
#. The two edges that control long-box growth

Use the physical streamwise frequency, which need not be integral. At
spanwise label zero, a vertical drift at height zero couples to both
streamwise sidebands at height one. Charge the drift half to each.
Solenoidality identifies the two products on the next edge in ratio
one to two, so that the first sideband need only spend vertical energy
there. This leaves its entire streamwise energy for the drift.
-/

namespace Navier.Shear.LongBox

set_option autoImplicit false
noncomputable section

/-- Positive root of c(c+1) = 18. -/
def sharp : ℝ := (Real.sqrt 73 - 1) / 2

theorem sharp_eq : sharp * (sharp + 1) = 18 := by
  unfold sharp
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73)]

theorem sharp_lower : 15 / 4 < sharp := by
  unfold sharp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73), Real.sqrt_nonneg 73]

theorem mass_nonneg (x : Mode) : 0 ≤ x.mass := by unfold Mode.mass; positivity

/-- Pay both convection orders on each undirected vertical edge. -/
def edge (x y : Mode) : ℝ := -6 * (x.u * y.w + y.u * x.w)

/-- Two prices allow a quantitative test of the vertical drift fraction. -/
structure Prices where
  s : ℝ
  d : ℝ
  lo : 7 / 2 ≤ s
  hi : s ≤ 9 / 2
  link : d * (s + 1) = 18

def drift (b n : ℤ) (x : Mode) : ℝ := if b = 0 ∧ n = 0 then x.w^2 else 0

theorem drift_bounds (b n : ℤ) (x : Mode) : 0 ≤ drift b n x ∧ drift b n x ≤ x.mass := by
  unfold drift Mode.mass
  split <;> constructor <;> nlinarith

variable (p : Prices)

/-- Row allowance after setting aside streamwise dissipation. -/
def allowance (b n : ℤ) (x : Mode) : ℝ :=
  ((if b = 0 then p.s else 9 / 2) + (n : ℝ)^2) * x.mass + (p.d - p.s) * drift b n x

/-- Part of the allowance spent towards increasing absolute height. -/
def outward (b n : ℤ) (x : Mode) : ℝ :=
  if n = 0 then allowance p b n x / 2
  else if |n| = 1 then
    if b = 0 then 9 / 2 * x.w^2 else 3 / 2 * x.mass
  else if |n| = 2 ∧ b ≠ 0 then 5 / 2 * x.mass
  else 3 * x.mass

/-- Spend towards the next higher signed label. -/
def upCost (b n : ℤ) (x : Mode) : ℝ :=
  if n < 0 then allowance p b n x - outward p b n x else outward p b n x

private theorem allowance_bounds (b n : ℤ) (x : Mode) :
    0 ≤ allowance p b n x ∧ allowance p b n x ≤ (9 / 2 + (n : ℝ)^2) * x.mass := by
  have hm := mass_nonneg x
  obtain ⟨hd,hx⟩ := drift_bounds b n x
  have hv := sub_nonneg.mpr hx
  have h1 : 0 ≤ p.d := by nlinarith [p.link, p.lo]
  have h2 : p.d ≤ 9/2 := by nlinarith [p.link, p.lo]
  unfold allowance
  split
  · constructor <;> linarith only [mul_nonneg (sq_nonneg (n:ℝ)) hm, mul_nonneg h1 hd, hv,
      mul_le_mul_of_nonneg_right h2 hd, mul_le_mul_of_nonneg_right p.lo hv,
      mul_le_mul_of_nonneg_right p.hi hv]
  next hb => simp [drift, hb]; positivity

theorem upCost_bound (b n : ℤ) (x : Mode) :
    |upCost p b n x| ≤ (9 + (n : ℝ)^2) * x.mass := by
  have hm := mass_nonneg x
  have hw : x.w^2 ≤ x.mass := by unfold Mode.mass; nlinarith
  obtain ⟨hl,hu⟩ := allowance_bounds p b n x
  rw [abs_le]
  unfold upCost outward
  split_ifs <;> constructor <;> linarith only [hm, hw, hl, hu, sq_nonneg x.w,
    mul_nonneg (sq_nonneg (n:ℝ)) hm]

private theorem general_edge (x y : Mode) :
    edge x y ≤ 3 * x.mass + 3 * y.mass := by
  unfold edge Mode.mass
  linarith only [sq_nonneg (x.u + y.w), sq_nonneg (x.w + y.u), sq_nonneg x.v, sq_nonneg y.v]

private theorem drift_edge (x y : Mode) (hx : x.u = 0) :
    edge x y ≤ p.d / 2 * x.w^2 + (p.s + 1) * y.u^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < p.s + 1 by linarith [p.lo])
  unfold edge
  rw [hx]
  linarith only [congrArg (fun t => t * x.w^2) p.link,
    sq_nonneg (3 * x.w + (p.s + 1) * y.u)]

private theorem next_edge (x y : Mode) {a : ℝ}
    (hx : a * x.u + x.w = 0) (hy : a * y.u + 2 * y.w = 0) :
    edge x y ≤ 9 / 2 * x.w^2 + 9 / 2 * y.mass := by
  have h : 2 * x.u * y.w = y.u * x.w := by linear_combination x.u * hy - y.u * hx
  unfold edge Mode.mass
  linarith only [h, sq_nonneg (x.w + y.u), sq_nonneg y.v, sq_nonneg y.w]

private theorem positive_edge (a : ℝ) (b n : ℤ) (hn : 0 ≤ n) (x y : Mode)
    (hzero : n = 0 → b = 0 → x.u = 0)
    (hx : a * x.u + b * x.v + n * x.w = 0)
    (hy : a * y.u + b * y.v + ((n + 1 : ℤ) : ℝ) * y.w = 0) :
    edge x y ≤ outward p b n x + (allowance p b (n+1) y - outward p b (n+1) y) := by
  have hm := mass_nonneg y
  have hs := mul_le_mul_of_nonneg_right p.lo hm
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
  · subst n
    by_cases hb : b = 0
    · subst b
      norm_num [outward, allowance, drift]
      have h := drift_edge p x y (hzero rfl rfl)
      unfold Mode.mass at *
      linarith only [h, mul_nonneg (show 0 ≤ p.s by linarith [p.lo]) (sq_nonneg x.u),
        mul_nonneg (show 0 ≤ p.s by linarith [p.lo]) (sq_nonneg x.v), mul_le_mul_of_nonneg_right p.lo (sq_nonneg y.w),
        mul_le_mul_of_nonneg_right p.lo (sq_nonneg y.v), sq_nonneg y.w, sq_nonneg y.v]
    norm_num [outward, allowance, drift, hb, edge, Mode.mass]
    linarith only [sq_nonneg (3 * x.u + 4 * y.w), sq_nonneg (3 * x.w + 4 * y.u),
      sq_nonneg x.v, sq_nonneg y.v]
  · subst n
    by_cases hb : b = 0
    · subst b
      norm_num [outward, allowance, drift] at hx hy ⊢
      linarith only [next_edge x y hx hy, hs, hm]
    norm_num [outward, allowance, drift, hb, edge, Mode.mass]
    linarith only [sq_nonneg (x.u + 2 * y.w), sq_nonneg (x.w + 2 * y.u),
      sq_nonneg x.v, sq_nonneg y.v]
  · subst n
    by_cases hb : b = 0
    · norm_num [outward, allowance, drift, hb]
      linarith only [general_edge x y, hs, hm]
    norm_num [outward, allowance, drift, hb, edge, Mode.mass]
    linarith only [sq_nonneg (5 * x.u + 6 * y.w), sq_nonneg (5 * x.w + 6 * y.u),
      sq_nonneg x.v, sq_nonneg y.v, sq_nonneg y.u, sq_nonneg y.w]
  have hl : (9 : ℝ) ≤ ((n + 1 : ℤ) : ℝ)^2 := by
    exact_mod_cast (show 9 ≤ (n+1)^2 by nlinarith)
  simp only [outward, allowance, drift, if_neg (show ¬(b = 0 ∧ n = 0) by omega),
    if_neg (show ¬(b = 0 ∧ n+1 = 0) by omega), if_neg (show n ≠ 0 by omega), if_neg (show n+1 ≠ 0 by omega),
    abs_of_nonneg hn, abs_of_nonneg (show 0 ≤ n+1 by omega),
    if_neg (show n ≠ 1 by omega), if_neg (show n+1 ≠ 1 by omega),
    if_neg (show ¬(n = 2 ∧ b ≠ 0) by omega), if_neg (show ¬(n+1 = 2 ∧ b ≠ 0) by omega)]
  split <;> linarith only [general_edge x y, hs, hm, mul_le_mul_of_nonneg_right hl hm]

theorem reflect_cost (b n : ℤ) (x : Mode) :
    upCost p b (-n) x = allowance p b n x - upCost p b n x := by
  rcases lt_trichotomy n 0 with h | h | h
  · simp [upCost, outward, allowance, drift, h, h.not_gt]
  · subst n
    simp [upCost, outward]
    ring
  simp [upCost, outward, allowance, drift, h.not_gt, h]

theorem edge_bound (a : ℝ) (b n : ℤ) (x y : Mode)
    (hx0 : n = 0 → b = 0 → x.u = 0)
    (hy0 : n+1 = 0 → b = 0 → y.u = 0)
    (hx : a * x.u + b * x.v + n * x.w = 0)
    (hy : a * y.u + b * y.v + ((n + 1 : ℤ) : ℝ) * y.w = 0) :
    edge x y ≤ upCost p b n x + (allowance p b (n+1) y - upCost p b (n+1) y) := by
  by_cases hn : 0 ≤ n
  · simpa only [upCost, if_neg hn.not_gt, if_neg (show ¬n+1 < 0 by omega)] using
      positive_edge p a b n hn x y hx0 hx hy
  -- Reflect all labels instead, keeping the signed shear production fixed.
  have h := positive_edge p (-a) (-b) (-(n+1)) (by omega) y x
    (fun h₁ h₂ => hy0 (by omega) (by omega))
    (by push_cast; push_cast at hy; linarith)
    (by push_cast; linarith)
  rw [show -(n+1)+1 = -n by omega] at h
  have e : edge y x = edge x y := by unfold edge; ring
  rw [e] at h
  have h' : upCost p b (-(n+1)) y + (allowance p b (-n) x - upCost p b (-n) x) =
      outward p (-b) (-(n+1)) y + (allowance p (-b) (-n) x - outward p (-b) (-n) x) := by
    simp only [upCost, if_neg (show ¬ -(n+1) < 0 by omega), if_neg (show ¬ -n < 0 by omega)]
    simp [outward, allowance, drift]
  rw [← h', reflect_cost, reflect_cost, show allowance p b (-n) x = allowance p b n x by
    simp [allowance, drift]] at h
  linarith only [h]

end
end Navier.Shear.LongBox

/-- info: 'Navier.Shear.LongBox.edge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.edge_bound
