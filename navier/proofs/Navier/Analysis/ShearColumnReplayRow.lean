import Navier.Analysis.ShearColumnBranchPath

/-!
# Velocity cell replay in stream coordinates

A row stores integer coefficients in increasing powers of the cell fraction.
The derivative is with respect to that fraction. The second polynomial
stores the signed curl forcing less heat, still in squared ticks. Both
divisions round outwards, including when either numerator is negative.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Replay

open Set

set_option autoImplicit false

def scale : ℤ := 100000000000000
def first : ℤ := 64829497290000
def last : ℤ := 64829497291000

/-- Bounds on the duration of one of the 120 equal cells. -/
def Clock (h : ℝ) : Prop :=
  h ∈ Icc ((first : ℝ) / (120 * scale)) ((last : ℝ) / (120 * scale))

theorem Clock.of_peak {T : ℝ} (ht : T ∈ Icc 0.64829497290 0.64829497291) :
    Clock (T/120) := by
  unfold Clock
  norm_num [first, last, scale, Set.mem_Icc] at ht ⊢
  constructor <;> linarith only [ht.1, ht.2]

theorem Clock.pos {h : ℝ} (hh : Clock h) : 0 < h :=
  lt_of_lt_of_le (by norm_num [first, scale]) hh.1

abbrev Row := List ℤ

noncomputable def eval (x : ℝ) : Row → ℝ
  | [] => 0
  | a :: p => a + x * eval x p

def diff (n : ℤ) : Row → Row
  | [] => []
  | a :: p => (n*a) :: diff (n+1) p

def slope (p : Row) : Row := diff 1 p.tail

def times (n : ℤ) (p : Row) : Row := p.map (n * ·)

def plus : Row → Row → Row
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def conv : Row → Row → Row
  | [], _ => []
  | a :: p, q => plus (times a q) (0 :: conv p q)

variable (x : ℝ)

private theorem diff_step (p : Row) (n : ℤ) :
    eval x (diff (n+1) p) = eval x p + eval x (diff n p) := by
  induction p generalizing n with
  | nil => simp [diff, eval]
  | cons a p ih =>
    simp only [diff, eval, ih (n+1)]
    push_cast
    ring

theorem derivative (p : Row) : HasDerivAt (fun t => eval t p) (eval x (slope p)) x := by
  induction p with
  | nil => simpa [eval, slope, diff] using (hasDerivAt_const x (0 : ℝ))
  | cons a p ih =>
    have eq : eval x (slope (a :: p)) = 1 * eval x p + x * eval x (slope p) := by
      cases p with
      | nil => simp [eval, slope, diff]
      | cons b q =>
        simp only [slope, List.tail_cons, diff, eval, diff_step x q 1, one_mul, mul_add, add_assoc]
    rw [eq]
    exact ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)

theorem eval_times (n : ℤ) (p : Row) : eval x (times n p) = n * eval x p := by
  induction p with
  | nil => simp [eval, times]
  | cons a p ih =>
    change eval x (n*a :: times n p) = _
    rw [eval, ih, eval, Int.cast_mul]
    ring

theorem eval_plus (p q : Row) : eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [eval, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [eval, plus]
    | cons b q =>
      rw [plus, eval, ih, eval, eval, Int.cast_add]
      ring

theorem eval_conv (p q : Row) : eval x (conv p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [eval, conv]
  | cons a p ih =>
    rw [conv, eval_plus, eval_times, eval, ih, eval, Int.cast_zero]
    ring

def lower (m n : ℤ) : ℤ :=
  let a := n / (scale*m)
  min (a*first) (a*last) / (120*scale)

def upper (m n : ℤ) : ℤ := -lower m (-n)

def error (m d n : ℤ) : ℤ := max (d - lower m n) (upper m n - d)

def cost (m : ℤ) (p : Row) : Row → ℤ
  | [] => 0
  | n :: q => error m (p.headD 0) n + cost m p.tail q

variable {h : ℝ} {m : ℤ}

private theorem round_down (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem lower_le (hh : Clock h) (hm : 0 < m) (n : ℤ) :
    (lower m n : ℝ) ≤ h * (n / ((scale : ℝ)*m)) := by
  let a := n / (scale*m)
  have hs : 0 < scale := by decide
  have r := round_down n (scale*m) (mul_pos hs hm)
  rw [Int.cast_mul] at r
  refine le_trans (round_down _ _ (mul_pos (by decide : (0 : ℤ) < 120) hs)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r hh.pos.le)
  change (↑(min (a*first) (a*last)) : ℝ) / ↑((120:ℤ)*scale) ≤ h * (a:ℝ)
  push_cast
  rw [← min_div_div_right (by norm_num [scale])]
  rcases le_total (0 : ℝ) a with ha | ha
  · exact (min_le_left _ _).trans ((by ring : (a:ℝ)*first / (120*scale) =
      first / (120*(scale:ℝ)) * a).trans_le (mul_le_mul_of_nonneg_right hh.1 ha))
  · exact (min_le_right _ _).trans ((by ring : (a:ℝ)*last / (120*scale) =
      last / (120*(scale:ℝ)) * a).trans_le (mul_le_mul_of_nonpos_right hh.2 ha))

theorem error_le (hh : Clock h) (hm : 0 < m) (d n : ℤ) :
    |(d:ℝ) - h * (n / ((scale : ℝ)*m))| ≤ error m d n := by
  have neg := lower_le hh hm (-n)
  rw [Int.cast_neg, neg_div, mul_neg] at neg
  simp only [error, upper, Int.cast_max, Int.cast_sub, Int.cast_neg, abs_le]
  constructor
  · linarith only [neg, le_max_right ((d:ℝ) - lower m n) (-(lower m (-n):ℝ) - d)]
  exact (sub_le_sub_left (lower_le hh hm n) _).trans (le_max_left _ _)

theorem eval_cost (hh : Clock h) (hm : 0 < m) (hx : x ∈ Icc (0:ℝ) 1)
    (p q : Row) (len : p.length ≤ q.length) :
    |eval x p - h * (eval x q / ((scale : ℝ)*m))| ≤ cost m p q := by
  induction q generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at len
    simp [len, cost, eval]
  | cons n q ih =>
    have eq : eval x p = p.headD 0 + x * eval x p.tail := by cases p <;> simp [eval]
    have small := ih p.tail (by simp only [List.length_tail, List.length_cons] at *; omega)
    rw [eq, eval, cost, Int.cast_add, show ((p.headD 0:ℤ) : ℝ) + x * eval x p.tail -
        h * ((n + x * eval x q) / ((scale : ℝ)*m)) =
        (p.headD 0 - h * (n / ((scale : ℝ)*m))) +
        x * (eval x p.tail - h * (eval x q / ((scale : ℝ)*m))) by ring]
    refine (abs_add_le _ _).trans (add_le_add (error_le hh hm _ _) ?_)
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans small

end Navier.Shear.Nonlinear.Column.LaunchTail.Replay

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.derivative

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.eval_conv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.eval_conv

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.eval_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.eval_cost

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Clock.of_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Clock.of_peak
