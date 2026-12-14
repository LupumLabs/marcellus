import Navier.Analysis.HallRadius442

/-!
# Dyadic residual blocks for the radius 442 Hall trial

Keep the two linear diagonal expressions in millionths while combining
the gain endpoints. Subtract a bound on the quadratic penalty before the
last division, which rounds each lower bound down to a multiple of 2⁻³⁰.
The two off-diagonal terms share a bound because q - b = 31 A / 10000.
All operations in the checker are on natural numbers.
-/

namespace Navier.Analysis.Hall.BlockCheck

open Radius

set_option autoImplicit false

/-- Both diagonal lower bounds and the absolute off-diagonal upper bound
have denominator 2³⁰. -/
structure Words where
  x : ℕ
  y : ℕ
  r : ℕ

def Words.ok (w : Words) : Bool := decide (w.r * w.r < w.x * w.y)

/-- Coefficients in the test g ≤ cap s². The first two samples need
a larger bound on u and z. -/
private def cap (sl : ℕ) : ℕ := if 3 * 2 ^ 80 ≤ 200 * sl then 7200 else 36720

private def cost (sl : ℕ) : ℕ := if 3 * 2 ^ 80 ≤ 200 * sl then 100 else 2450

private def down (p n : ℕ) : ℕ := (p - n) / (1000000 * 2 ^ 30)

def left (sl al au bl _bu : ℕ) : Words :=
  ⟨down (2 * (510000 * al + 490000 * bl)) (1002600 * au + (1000000 + cost sl) * 2 ^ 60),
    down (1399999 * 2 ^ 60) (999500 * au), 1288491⟩

def right (sl al au _bl bu : ℕ) : Words :=
  ⟨down (1002600 * al) ((1000000 + cost sl) * 2 ^ 60),
    down (1399999 * 2 ^ 60 + 999500 * al) (2 * (510000 * au + 490000 * bu)), 1288491⟩

private def guards (sl su au bu : ℕ) : Bool :=
  decide (2 ^ 80 ≤ 200 * sl) && decide (100 * su ≤ 101 * 2 ^ 80) &&
  decide (5 * au ≤ 7 * 2 ^ 60) &&
  decide ((51 * au + 49 * bu) * 2 ^ 160 ≤ 100 * cap sl * sl ^ 2 * 2 ^ 60)

/-- The symbol endpoints use 80 fractional bits and the gain endpoints 60. -/
def check (sl su al au bl bu : ℕ) : Bool :=
  guards sl su au bu && (left sl al au bl bu).ok && (right sl al au bl bu).ok

def Words.Bounds (w : Words) (x y r : ℝ) : Prop :=
  (w.x : ℝ) / 2 ^ 30 ≤ x ∧ (w.y : ℝ) / 2 ^ 30 ≤ y ∧ |r| ≤ (w.r : ℝ) / 2 ^ 30

def Enclosed (lft rgt : Words) (s A B : ℝ) : Prop :=
  let g := 51 / 100 * A + 49 / 100 * B
  let q := 5013 / 5000 * A
  let b := 1999 / 2000 * A
  let c := q / (4 * 720000 * s)
  let u := g / (2 * 720000 * s ^ 2)
  let z := u - (q + b) / (8 * 720000)
  let f := -b / (4 * 720000 * s)
  lft.Bounds (a14 g q u) (b14 b f) (r14 s q b u f) ∧
    rgt.Bounds (a23 q z) (b23 g b f) (r23 s q b z f) ∧
    |c| ≤ 1 / 20 ∧ |u| ≤ 1 / 20 ∧ |z| ≤ 1 / 20 ∧ |f| ≤ 1 / 20

private theorem operands {w : Words} (h : w.ok = true) : 0 < w.x ∧ 0 < w.y := by
  have hw : 0 < w.x * w.y := lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true h)
  exact ⟨Nat.pos_of_mul_pos_right hw, Nat.pos_of_mul_pos_left hw⟩

/-- Positivity rules out truncation in the natural subtraction. -/
private theorem down_le {p n : ℕ} (h : 0 < down p n) :
    (down p n : ℝ) * (1000000 * 2 ^ 30) + n ≤ p := by
  have le : n ≤ p := by
    by_contra! lt
    simp [down, Nat.sub_eq_zero_of_le lt.le] at h
  have h' := (Nat.le_sub_iff_add_le le).mp (Nat.div_mul_le_self (p - n) (1000000 * 2 ^ 30))
  unfold down
  exact_mod_cast h'

private theorem block_pos {w : Words} {x y r : ℝ} (h : w.ok = true)
    (b : w.Bounds x y r) : 0 < x ∧ 0 < x * y - r ^ 2 := by
  obtain ⟨hx, hy, hr⟩ := b
  have px := (operands h).1
  have xpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have less : (w.r : ℝ) * w.r < (w.x : ℝ) * w.y := by
    exact_mod_cast (of_decide_eq_true h : w.r * w.r < w.x * w.y)
  refine ⟨xpos, sub_pos.mpr ?_⟩
  calc
    r ^ 2 ≤ ((w.r : ℝ) / 2 ^ 30) ^ 2 := sq_le_sq.mpr (hr.trans (le_abs_self _))
    _ < ((w.x : ℝ) / 2 ^ 30) * ((w.y : ℝ) / 2 ^ 30) := by linarith only [less]
    _ ≤ x * y := mul_le_mul hx hy (by positivity) xpos.le

private theorem guard_bounds {sl su au bu : ℕ} {s A B : ℝ}
    (hs : (sl : ℝ) / 2 ^ 80 ≤ s ∧ s ≤ (su : ℝ) / 2 ^ 80)
    (ha : A ≤ (au : ℝ) / 2 ^ 60) (hb : B ≤ (bu : ℝ) / 2 ^ 60)
    (h : guards sl su au bu = true) :
    1 / 200 ≤ s ∧ s ≤ 101 / 100 ∧ A ≤ 7 / 5 ∧
      51 / 100 * A + 49 / 100 * B ≤ (cap sl : ℝ) * s ^ 2 := by
  simp only [guards, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨lo, hi⟩, small⟩, g⟩ := h
  have lo' : (2 : ℝ) ^ 80 ≤ 200 * sl := by exact_mod_cast lo
  have hi' : (100 : ℝ) * su ≤ 101 * 2 ^ 80 := by exact_mod_cast hi
  have small' : (5 : ℝ) * au ≤ 7 * 2 ^ 60 := by exact_mod_cast small
  have g' : ((51 : ℝ) * au + 49 * bu) * 2 ^ 160 ≤ 100 * cap sl * (sl : ℝ) ^ 2 * 2 ^ 60 := by
    exact_mod_cast g
  refine ⟨by linarith only [lo', hs.1], by linarith only [hi', hs.2],
    by linarith only [small', ha], ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs.1 2)
    (Nat.cast_nonneg (cap sl)))
  linarith only [ha, hb, g']

private theorem penalties {sl : ℕ} {s g q b : ℝ}
    (hs : 0 < s) (hg : 0 ≤ g) (hu : g ≤ (cap sl : ℝ) * s ^ 2)
    (hqb : 0 ≤ q + b ∧ q + b ≤ 3) :
    let u := g / (2 * 720000 * s ^ 2)
    let z := u - (q + b) / (8 * 720000)
    |u| ≤ 1 / 20 ∧ |z| ≤ 1 / 20 ∧
      15 / 4 * u ^ 2 ≤ (cost sl : ℝ) / 1000000 ∧
      15 / 4 * z ^ 2 ≤ (cost sl : ℝ) / 1000000 := by
  let u := g / (2 * 720000 * s ^ 2)
  have range : 7200 ≤ (cap sl : ℝ) ∧ (cap sl : ℝ) ≤ 36720 ∧
      15 / 4 * ((cap sl : ℝ) / 1440000) ^ 2 ≤ (cost sl : ℝ) / 1000000 := by
    unfold cap cost
    split <;> norm_num
  have hu₀ : 0 ≤ u := by unfold u; positivity
  have hu₁ : u ≤ (cap sl : ℝ) / 1440000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hu]
  have ua : |u| ≤ (cap sl : ℝ) / 1440000 := by rwa [abs_of_nonneg hu₀]
  have za : |u - (q + b) / (8 * 720000)| ≤ (cap sl : ℝ) / 1440000 := by
    apply abs_le.mpr
    constructor
    · linarith only [hu₀, hqb.2, range.1]
    linarith only [hu₁, hqb.1]
  have low : (cap sl : ℝ) / 1440000 ≤ 1 / 20 := by linarith only [range.2.1]
  have pen : ∀ x : ℝ, |x| ≤ (cap sl : ℝ) / 1440000 →
      15 / 4 * x ^ 2 ≤ (cost sl : ℝ) / 1000000 := by
    intro x hx
    exact le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hx.trans (le_abs_self _)))
      (by norm_num : (0 : ℝ) ≤ 15 / 4)) range.2.2
  exact ⟨ua.trans low, za.trans low, pen _ ua, pen _ za⟩

private theorem small_entry {s q : ℝ} (hs : 1 / 200 ≤ s) (hq : |q| ≤ 36 / 25) :
    |q / (4 * 720000 * s)| ≤ 1 / 10000 := by
  have pos : 0 < s := by linarith only [hs]
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * 720000 * s), div_le_iff₀ (by positivity)]
  linarith only [hq, hs]

private theorem cross {s q b u z f : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 101 / 100)
    (hqb : 0 ≤ q - b ∧ q - b ≤ 217 / 50000)
    (hu : |u| ≤ 1 / 20) (hz : |z| ≤ 1 / 20) (hf : |f| ≤ 1 / 10000) :
    |r14 s q b u f| ≤ 1288491 / 2 ^ 30 ∧ |r23 s q b z f| ≤ 1288491 / 2 ^ 30 := by
  have lin : |s * (q - b) / 4| ≤ (101 / 100 * (217 / 50000)) / 4 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs hqb.1) (by norm_num))]
    exact div_le_div_of_nonneg_right (mul_le_mul hs' hqb.2 hqb.1 (by norm_num)) (by norm_num)
  have term : ∀ x : ℝ, |x| ≤ 1 / 20 → |15 / 4 * x * f| ≤ 15 / 4 * (1 / 20) * (1 / 10000) := by
    intro x hx
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hf (abs_nonneg _) (by norm_num)
  unfold r14 r23
  constructor
  · exact (abs_sub _ _).trans ((add_le_add lin (term u hu)).trans (by norm_num))
  apply (abs_sub _ _).trans
  rw [abs_neg]
  exact (add_le_add lin (term z hz)).trans (by norm_num)

variable {sl su al au bl bu : ℕ} {s A B : ℝ}

private theorem diagonal_bounds
    (ha : (al : ℝ) / 2 ^ 60 ≤ A ∧ A ≤ (au : ℝ) / 2 ^ 60)
    (hb : (bl : ℝ) / 2 ^ 60 ≤ B ∧ B ≤ (bu : ℝ) / 2 ^ 60)
    (hl : (left sl al au bl bu).ok = true) (hr : (right sl al au bl bu).ok = true)
    {u z f : ℝ}
    (hu : 15 / 4 * u ^ 2 ≤ (cost sl : ℝ) / 1000000)
    (hz : 15 / 4 * z ^ 2 ≤ (cost sl : ℝ) / 1000000)
    (hf : |f| ≤ 1 / 10000) :
    let g := 51 / 100 * A + 49 / 100 * B
    let q := 5013 / 5000 * A
    let b := 1999 / 2000 * A
    ((left sl al au bl bu).x : ℝ) / 2 ^ 30 ≤ a14 g q u ∧
    ((left sl al au bl bu).y : ℝ) / 2 ^ 30 ≤ b14 b f ∧
    ((right sl al au bl bu).x : ℝ) / 2 ^ 30 ≤ a23 q z ∧
    ((right sl al au bl bu).y : ℝ) / 2 ^ 30 ≤ b23 g b f := by
  obtain ⟨lx, ly⟩ := operands hl
  obtain ⟨rx, ry⟩ := operands hr
  have hf' := sq_le_sq.mpr (hf.trans (le_abs_self _))
  dsimp only [left, right, a14, b14, a23, b23] at lx ly rx ry ⊢
  have x := down_le lx
  have y := down_le ly
  have v := down_le rx
  have w := down_le ry
  push_cast at x y v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [x, hu, ha.1, ha.2, hb.1]
  · linarith only [y, hf', ha.2]
  · linarith only [v, hz, ha.1]
  linarith only [w, hf', ha.1, ha.2, hb.2]

/-- The rounded operands enclose the real residual blocks. -/
theorem enclose (hs : (sl : ℝ) / 2 ^ 80 ≤ s ∧ s ≤ (su : ℝ) / 2 ^ 80)
    (ha : (al : ℝ) / 2 ^ 60 ≤ A ∧ A ≤ (au : ℝ) / 2 ^ 60)
    (hb : (bl : ℝ) / 2 ^ 60 ≤ B ∧ B ≤ (bu : ℝ) / 2 ^ 60)
    (ok : check sl su al au bl bu = true) :
    Enclosed (left sl al au bl bu) (right sl al au bl bu) s A B := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨guard, hl⟩, hr⟩ := ok
  obtain ⟨lo, hi, small, gu⟩ := guard_bounds hs ha.2 hb.2 guard
  have pos : 0 < s := by linarith only [lo]
  have ap : 0 ≤ A := le_trans (by positivity) ha.1
  have bp : 0 ≤ B := le_trans (by positivity) hb.1
  let q := 5013 / 5000 * A
  let b := 1999 / 2000 * A
  have hqb : 0 ≤ q + b ∧ q + b ≤ 3 := by
    unfold q b
    constructor <;> linarith only [ap, small]
  have gap : 0 ≤ q - b ∧ q - b ≤ 217 / 50000 := by
    unfold q b
    constructor <;> linarith only [ap, small]
  have qc : |q| ≤ 36 / 25 := by
    unfold q
    apply abs_le.mpr
    constructor <;> linarith only [ap, small]
  have bf : |-b| ≤ 36 / 25 := by
    unfold b
    apply abs_le.mpr
    constructor <;> linarith only [ap, small]
  have hc := small_entry lo qc
  have hf := small_entry lo bf
  obtain ⟨us, zs, hu, hz⟩ := penalties pos (by positivity) gu hqb
  obtain ⟨lc, rc⟩ := cross pos.le hi gap us zs hf
  obtain ⟨lx, ly, rx, ry⟩ := diagonal_bounds ha hb hl hr hu hz hf
  exact ⟨⟨lx, ly, lc⟩, ⟨rx, ry, rc⟩, hc.trans (by norm_num), us, zs, hf.trans (by norm_num)⟩

/-- The two strict natural comparisons give the real Hall row test. -/
theorem sound (hs : (sl : ℝ) / 2 ^ 80 ≤ s ∧ s ≤ (su : ℝ) / 2 ^ 80)
    (ha : (al : ℝ) / 2 ^ 60 ≤ A ∧ A ≤ (au : ℝ) / 2 ^ 60)
    (hb : (bl : ℝ) / 2 ^ 60 ≤ B ∧ B ≤ (bu : ℝ) / 2 ^ 60)
    (ok : check sl su al au bl bu = true) : Radius.Row442 s A B := by
  obtain ⟨l, r, window⟩ := enclose hs ha hb ok
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨lx, ld⟩ := block_pos ok.1.2 l
  obtain ⟨rx, rd⟩ := block_pos ok.2 r
  exact ⟨lx, ld, rx, rd, window⟩

end Navier.Analysis.Hall.BlockCheck

/-- info: 'Navier.Analysis.Hall.BlockCheck.enclose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.BlockCheck.enclose

/-- info: 'Navier.Analysis.Hall.BlockCheck.sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.BlockCheck.sound
