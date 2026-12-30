import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUnique

/-! # Bisected configurations of every size with a prescribed maximum

The two marks (±3,0) have strength −5, and the near pole (0,14) has strength
1. Each far charge is at (0,4−D) with D at least ten. Write its strength as
D² times a positive number. It suffices for these numbers to sum to 33/100.
Then (0,4) is a genuine maximum and total charge is at least 24. The exact
family with equally spaced heights has rational input for every size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSeed

open Electrostatics Challenge Ridge RidgeBoxPlane Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {h : ℕ}

/-- Distinct distances below the observation and their respective field magnitudes. -/
structure Seed (h : ℕ) where
  D : Fin h → ℝ
  w : Fin h → ℝ
  ten : ∀ j, 10 ≤ D j
  inj : Function.Injective D
  pos : ∀ j, 0 < w j
  sum : ∑ j, w j = 33 / 100

/-- One explicit choice with any positive number of far sources. -/
def model (h : ℕ) : Seed (h + 1) where
  D j := 10 + (j.val : ℝ)
  w _ := 33 / 100 / (h + 1 : ℝ)
  ten j := le_add_of_nonneg_right (by positivity)
  inj := by
    intro j k he
    exact Fin.ext (by exact_mod_cast add_left_cancel he)
  pos _ := by positivity
  sum := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp

/-- The two marked labels, followed by the near pole and the far sites. -/
def row (a b c : ℝ) (f : Fin h → ℝ) : Fin (h + 3) → ℝ :=
  Fin.cons a (Fin.cons b (Fin.cons c f))

abbrev first (h : ℕ) := (0 : Fin (h + 3))
def second (h : ℕ) := (0 : Fin (h + 2)).succ
def pole (h : ℕ) := (0 : Fin (h + 1)).succ.succ
abbrev far (j : Fin h) := j.succ.succ.succ

@[simp] theorem row_first (a b c : ℝ) (f : Fin h → ℝ) : row a b c f (first h) = a := rfl

@[simp] theorem row_second (a b c : ℝ) (f : Fin h → ℝ) : row a b c f (second h) = b := rfl

@[simp] theorem row_pole (a b c : ℝ) (f : Fin h → ℝ) : row a b c f (pole h) = c := rfl

@[simp] theorem row_far (a b c : ℝ) (f : Fin h → ℝ) (j : Fin h) : row a b c f (far j) = f j := rfl

theorem cases (k : Fin (h + 3)) :
    k = first h ∨ k = second h ∨ k = pole h ∨ ∃ j, k = far j := by
  cases k using Fin.cases with
  | zero => exact .inl rfl
  | succ k =>
    cases k using Fin.cases with
    | zero => exact .inr (.inl rfl)
    | succ k =>
      cases k using Fin.cases with
      | zero => exact .inr (.inr (.inl rfl))
      | succ j => exact .inr (.inr (.inr ⟨j,rfl⟩))

theorem sum_row (f : Fin (h + 3) → ℝ) :
    ∑ k, f k = f (first h) + f (second h) + f (pole h) + ∑ j, f (far j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [first, second, pole, far, add_assoc]

/-- Horizontal site coordinates. -/
def a (h : ℕ) := row 3 (-3) 0 (fun _ : Fin h => 0)

variable (s : Seed h)

/-- Vertical site coordinates. -/
def c := row 0 0 14 (fun j => 4 - s.D j)

/-- Physical sites and strengths. -/
def p := sites (a h) (c s)

def q := row (-5) (-5) 1 (fun j => s.D j ^ 2 * s.w j)

/-- The fixed maximum, on the strict side of the near pole. -/
def X := pt 0 4

private def W := row (-(1 / 25)) (-(1 / 25)) (1 / 1000) (fun j => s.w j / s.D j)

private theorem radius (k : Fin (h + 3)) :
    dist X (p s k) = row 5 5 10 s.D k := by
  have nonneg : 0 ≤ row 5 5 10 s.D k := by
    rcases cases k with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
      norm_num
    exact (show (0 : ℝ) ≤ 10 by norm_num).trans (s.ten j)
  apply (sq_eq_sq₀ dist_nonneg nonneg).mp
  rw [X, p, sites, dist_sq, sep]
  rcases cases k with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
    norm_num [a, c]

private theorem weight_eq (k : Fin (h + 3)) : weight (p s) (q s) X k = W s k := by
  rw [weight, radius]
  rcases cases k with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
    norm_num [W, q]
  have hd : 0 < s.D j := by linarith [s.ten j]
  field_simp

theorem away (k : Fin (h + 3)) : X ≠ p s k := by
  apply dist_pos.mp
  rw [radius]
  rcases cases k with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
    norm_num
  linarith [s.ten j]

private theorem fx : component (a h) (W s) 0 = 0 := by
  rw [component, sum_row]
  norm_num [W, a]

private theorem fy : component (c s) (W s) 4 = 0 := by
  rw [component, sum_row]
  have eq (j : Fin h) : W s (far j) * (4 - c s (far j)) = s.w j := by
    have hd : 0 < s.D j := by linarith [s.ten j]
    simp [W, c, hd.ne']
  simp only [eq, s.sum]
  norm_num [W, c]

private theorem cross : mixed (a h) (c s) (W s) 0 4 = 0 := by
  rw [mixed, sum_row]
  norm_num [W, a, c, sep]

private theorem xx : diagonal (a h) (c s) (W s) 0 4 < 0 := by
  rw [diagonal, sum_row]
  apply add_neg_of_neg_of_nonpos
  · norm_num [W, a, c, sep]
  apply sum_nonpos
  intro j _
  have hd : 0 < s.D j := by linarith [s.ten j]
  simpa [W, a, c, sep] using neg_nonpos.mpr (div_pos (s.pos j) hd).le

private theorem yy : diagonal (c s) (a h) (W s) 4 0 < 0 := by
  rw [diagonal, sum_row]
  have far_le : (∑ j, W s (far j) *
      (3 * (4 - c s (far j)) ^ 2 / sep 4 0 (c s (far j)) (a h (far j)) - 1)) ≤
      (∑ j, s.w j) / 5 := by
    rw [Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    have hd : 0 < s.D j := by linarith [s.ten j]
    simp [W, a, c, sep, hd.ne']
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (s.ten j) (s.pos j).le]
  refine lt_of_le_of_lt (add_le_add_right far_le _) ?_
  rw [s.sum]
  norm_num [W, a, c, sep]

/-- The two field components vanish and the Hessian is negative definite. -/
theorem maximum : Maximum (p s) (q s) normal 0 X := by
  refine maximum_of_jets (away s) (weight_eq s) (fx s) (fy s) (xx s) ?_
  rw [cross, zero_pow (by decide : 2 ≠ 0)]
  exact mul_pos_of_neg_of_neg (xx s) (yy s)

/-- Uniform separation of total charge from zero. -/
theorem total : 24 ≤ ∑ k, q s k := by
  have lo : 100 * (∑ j, s.w j) ≤ ∑ j, q s (far j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [q, row_far]
    exact mul_le_mul_of_nonneg_right (by nlinarith [s.ten j]) (s.pos j).le
  rw [s.sum] at lo
  rw [sum_row]
  refine le_trans ?_ (add_le_add_right lo _)
  norm_num [q]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSeed
