import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive parts of a sparse exponential polynomial

Split by sign before bounding a box. Coordinates default to nine decimal
places. Values use ten places independently of coordinate precision.
Each monomial pays one final floor,
regardless of the size of its exact intermediate products.
-/

namespace Navier.Shear.Nonlinear.Polynomial

open Real Set

set_option autoImplicit false

structure Term where
  decay : ℕ
  degree : ℕ
  num : ℕ
  den : ℕ+

def Term.floor (m : Term) (x y : ℕ) (digits : ℕ := 9) :=
  m.num * x ^ m.decay * y ^ m.degree * 10^10 /
    (m.den.val * (10^digits) ^ m.decay * (10^digits) ^ m.degree)

def Term.cost (m : Term) := (m.num / m.den.val + 1) * (m.decay + m.degree)

def floorSum (ms : List Term) (x y : ℕ) (digits : ℕ := 9) :=
  (ms.map fun m => m.floor x y digits).sum

def cost (ms : List Term) := (ms.map Term.cost).sum

noncomputable section

def Term.eval (m : Term) (x y : ℝ) := (m.num : ℝ) / m.den.val * x ^ m.decay * y ^ m.degree

def eval (ms : List Term) (x y : ℝ) := (ms.map fun m => m.eval x y).sum

private theorem rounded (a b : ℕ) (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ↑(a / b) + 1 := by
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem Term.enclose (m : Term) (x y digits : ℕ) :
    let v := m.eval (x / 10^digits) (y / 10^digits) * 10^10
    ↑(m.floor x y digits) ≤ v ∧ v ≤ ↑(m.floor x y digits) + (1 : ℝ) := by
  have hd := m.den.pos
  have h := rounded (m.num * x ^ m.decay * y ^ m.degree * 10^10)
    (m.den.val * (10^digits) ^ m.decay * (10^digits) ^ m.degree) (by positivity)
  push_cast at h
  have eq : m.eval (x / 10^digits) (y / 10^digits) * 10^10 =
      (m.num : ℝ) * x ^ m.decay * y ^ m.degree * 10^10 /
      (m.den.val * ((10 : ℝ)^digits) ^ m.decay * (10^digits) ^ m.degree) := by
    rw [eval, div_pow, div_pow]
    field_simp
  dsimp only
  rw [eq]
  norm_num [Term.floor] at *
  exact h

theorem enclose (ms : List Term) (x y : ℕ) (digits : ℕ := 9) :
    let v := eval ms (x / 10^digits) (y / 10^digits) * 10^10
    ↑(floorSum ms x y digits) ≤ v ∧ v ≤ ↑(floorSum ms x y digits) + (ms.length : ℝ) := by
  induction ms with
  | nil => simp [eval, floorSum]
  | cons m ms ih =>
    have h := m.enclose x y digits
    simp only [eval, floorSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    constructor <;> linarith only [h.1, h.2, ih.1, ih.2]

theorem mono (ms : List Term) {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xu : x ≤ u) (yv : y ≤ v) : eval ms x y ≤ eval ms u v := by
  induction ms with
  | nil => exact le_rfl
  | cons m ms ih =>
    simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
    exact add_le_add (by have := hx.trans xu; unfold Term.eval; gcongr) ih

/-- Componentwise enclosure on a positive box, in units of 10⁻¹⁰. -/
theorem enclose_box_at (digits : ℕ) {t : ℝ} {x y X Y : ℕ}
    (hx : exp (-t) ∈ Icc (x / 10^digits : ℝ) (X / 10^digits))
    (hy : t ∈ Icc (y / 10^digits : ℝ) (Y / 10^digits)) (ms : List Term) :
    (floorSum ms x y digits : ℝ) ≤ eval ms (exp (-t)) t * 10^10 ∧
    eval ms (exp (-t)) t * 10^10 ≤ (floorSum ms X Y digits : ℝ) + ms.length := by
  have ht : 0 ≤ t := le_trans (by positivity) hy.1
  exact ⟨(enclose ms x y digits).1.trans
    (mul_le_mul_of_nonneg_right (mono ms (by positivity) (by positivity) hx.1 hy.1)
      (by positivity)),
    (mul_le_mul_of_nonneg_right (mono ms (exp_pos _).le ht hx.2 hy.2)
      (by positivity)).trans (enclose ms X Y digits).2⟩

theorem enclose_box {t : ℝ} {x y X Y : ℕ}
    (hx : exp (-t) ∈ Icc (x / 10^9 : ℝ) (X / 10^9))
    (hy : t ∈ Icc (y / 10^9 : ℝ) (Y / 10^9)) (ms : List Term) :
    (floorSum ms x y : ℝ) ≤ eval ms (exp (-t)) t * 10^10 ∧
    eval ms (exp (-t)) t * 10^10 ≤ (floorSum ms X Y : ℝ) + ms.length :=
  enclose_box_at 9 hx hy ms

private theorem mul_diff {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg ha.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

private theorem pow_diff {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) : |a^n - b^n| ≤ n * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_diff ⟨pow_nonneg ha.1 n, pow_le_one₀ ha.1 ha.2⟩ hb).trans
      (add_le_add_left ih _)

private theorem decay_diff {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |exp (-t) - exp (-u)| ≤ |t - u| := by
  suffices aux : ∀ a b : ℝ, 0 ≤ a → exp (-a) - exp (-b) ≤ |a - b| from
    abs_sub_le_iff.mpr ⟨aux t u ht, by rw [abs_sub_comm]; exact aux u t hu⟩
  intro a b ha
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos (-a)).le
  rw [← exp_add, show -a + (a - b) = -b by ring] at h
  calc
    _ ≤ exp (-a) * (b - a) := by linarith only [h]
    _ ≤ exp (-a) * |a - b| := by rw [abs_sub_comm]; gcongr; exact le_abs_self _
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ha))

variable {t u : ℝ}

private theorem Term.lip (m : Term) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |m.eval (exp (-t)) t - m.eval (exp (-u)) u| ≤ m.cost * |t - u| := by
  have mem : ∀ r : ℝ, 0 ≤ r → exp (-r) ∈ Icc (0 : ℝ) 1 :=
    fun r hr => ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩
  have a := mem t ht.1
  have b := mem u hu.1
  rw [eval, eval, mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (m.num : ℝ) / m.den.val), cost, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_add, mul_assoc, add_mul (m.decay : ℝ)]
  refine mul_le_mul (rounded _ _ m.den.pos).2 ?_ (abs_nonneg _) (by positivity)
  refine (mul_diff ⟨pow_nonneg a.1 _, pow_le_one₀ a.1 a.2⟩
    ⟨pow_nonneg hu.1 _, pow_le_one₀ hu.1 hu.2⟩).trans ?_
  exact add_le_add ((pow_diff a b _).trans
    (mul_le_mul_of_nonneg_left (decay_diff ht.1 hu.1) (by positivity))) (pow_diff ht hu _)

theorem lip (ms : List Term) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |eval ms (exp (-t)) t - eval ms (exp (-u)) u| ≤ cost ms * |t - u| := by
  induction ms with
  | nil => simp [eval, cost]
  | cons m ms ih =>
    simp only [eval, cost, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (m.lip ht hu) ih)

end
end Navier.Shear.Nonlinear.Polynomial
