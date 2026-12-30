import Max.Hypotheses.PolyMax.Sheet.Relative.Graph
import Mathlib.Data.Nat.Log

/-! # A logarithmic moment separates one orthant

The signed ratio yᵢ has magnitude d / dᵢ. The site distances supply
both sides of the triangle inequality. On the positive orthant the
ordered pair test costs at most twice the larger ratio in magnitude.
A negative ratio paired with a positive one produces at least three
times the positive ratio. A high even moment detects this gap.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {y : Fin n → ℝ} {d : ℝ} {R : Fin n → Fin n → ℝ}

/-- Degree parameter used in the signed count. -/
def order (n : ℕ) := 2 * (3 * (Nat.log 2 n + 1) + 2)

/-- Round up to an odd exponent for the first test. -/
def exponent (n : ℕ) := 2 * ((3 * (Nat.log 2 n + 1) + 1) / 2) + 1

theorem odd (n : ℕ) : Odd (exponent n) := ⟨_,rfl⟩

theorem exponent_le (n : ℕ) : 2 * exponent n ≤ order n := by
  unfold exponent order
  omega

theorem gap (n : ℕ) : 2 * (n : ℝ)^3 * 2^(2 * exponent n) < 3^(2 * exponent n) := by
  let k := exponent n
  have h : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have g : 2 * n^3 < 2^k := by
    have le : 1 + (Nat.log 2 n + 1) * 3 ≤ k := by unfold k exponent; omega
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) (by decide)
  have l : 2 * n^3 * 2^(2*k) < 3^(2*k) := by
    rw [pow_mul,pow_mul]
    refine (Nat.mul_lt_mul_of_pos_right g (by positivity : 0 < (2^2)^k)).trans_le ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact_mod_cast l

def total (y : Fin n → ℝ) : ℝ := ∑ i, y i ^ exponent n

def test (R : Fin n → Fin n → ℝ) (d : ℝ) (y : Fin n → ℝ) (i j : Fin n) :=
  d * (2 * y j - y i) - R i j * y i * y j

def margin (R : Fin n → Fin n → ℝ) (d : ℝ) (y : Fin n → ℝ) : ℝ :=
  2 * (n : ℝ)^2 * (2*d)^(2 * exponent n) * total y ^ 2 -
    ∑ i, ∑ j, test R d y i j ^ (2 * exponent n)

/-- Homogeneous inequalities supplied by the site metric. -/
structure Triangle (R : Fin n → Fin n → ℝ) (d : ℝ) (y : Fin n → ℝ) : Prop where
  pos : 0 < d
  nz : ∀ i, y i ≠ 0
  nonneg : ∀ i j, 0 ≤ R i j
  upper : ∀ i j, R i j * |y i| * |y j| ≤ d * (|y i| + |y j|)
  lower : ∀ i j, d * |y j| ≤ d * |y i| + R i j * |y i| * |y j|

theorem positive [NeZero n] (h : Triangle R d y) (hy : ∀ i, 0 < y i) :
    0 < total y ∧ 0 < margin R d y := by
  have hd := h.pos
  have tt : 0 < total y := sum_pos (fun i _ => pow_pos (hy i) _) univ_nonempty
  have term (i : Fin n) : y i ^ exponent n ≤ total y :=
    single_le_sum (f := fun i => y i ^ exponent n) (fun j _ => (pow_pos (hy j) _).le) (mem_univ i)
  have unit (i j) : test R d y i j ^ (2 * exponent n) ≤ (2*d)^(2 * exponent n) * total y^2 := by
    have up := h.upper i j
    rw [abs_of_pos (hy i),abs_of_pos (hy j)] at up
    have bound : |test R d y i j| ≤ 2*d*max (y i) (y j) := by
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (y i) (y j)) hd.le
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (y i) (y j)) hd.le
      have rn := h.nonneg i j
      unfold test
      apply abs_le.mpr
      constructor <;> nlinarith [mul_pos hd (hy i),mul_pos hd (hy j),
        mul_nonneg (mul_nonneg rn (hy i).le) (hy j).le]
    rw [← (even_two_mul (exponent n)).pow_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) bound _).trans
    rw [mul_pow,mul_comm 2 (exponent n),pow_mul,pow_mul (max _ _)]
    have aux : max (y i) (y j) ^ exponent n ≤ total y := by
      rcases le_total (y i) (y j) with le|le
      · rw [max_eq_right le]; exact term j
      rw [max_eq_left le]; exact term i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg ((hy i).le.trans (le_max_left _ _)) _) aux 2) (by positivity)
  have sum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => unit i j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  refine ⟨tt,sub_pos.mpr (sum.trans_lt ?_)⟩
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have t : 0 < (n : ℝ)^2 * (2*d)^(2 * exponent n) * total y^2 := by positivity
  linarith


theorem negative (h : Triangle R d y) (tt : 0 < total y) (mixed : ¬∀ i, 0 < y i) :
    margin R d y < 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp mixed
  have yi := lt_of_le_of_ne (le_of_not_gt hi) (h.nz i)
  have hd := h.pos
  let k := exponent n
  let b (j : Fin n) := max (y j) 0 ^ k
  have le : total y ≤ ∑ j, b j := by
    exact sum_le_sum fun j _ => (odd n).strictMono_pow.monotone (le_max_left _ _)
  have cs : total y ^ 2 ≤ (n : ℝ) * ∑ j, b j ^ 2 := by
    apply (pow_le_pow_left₀ tt.le le _).trans
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) b
  have term (j : Fin n) : (3*d)^(2*k) * b j ^ 2 ≤ test R d y i j ^ (2*k) := by
    by_cases pos : 0 < y j
    · have low := h.lower i j
      rw [abs_of_neg yi,abs_of_pos pos] at low
      have single : 3*d*y j ≤ test R d y i j := by unfold test; linarith
      have base := pow_le_pow_left₀ (by positivity : 0 ≤ 3*d*y j) single (2*k)
      rw [mul_pow,mul_comm 2 k,pow_mul (y j)] at base
      unfold b
      rw [max_eq_left pos.le,mul_comm 2 k]; exact base
    have kp : k ≠ 0 := by unfold k exponent; omega
    simp only [b,max_eq_right (le_of_not_gt pos),zero_pow kp,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    exact (even_two_mul _).pow_nonneg _
  have row : (3*d)^(2*k) * (∑ j, b j ^ 2) ≤
      ∑ i, ∑ j, test R d y i j ^ (2*k) := by
    rw [mul_sum]
    exact (sum_le_sum (fun j _ => term j)).trans
      (single_le_sum (f := fun i => ∑ j, test R d y i j ^ (2*k))
        (fun i _ => sum_nonneg fun j _ => (even_two_mul _).pow_nonneg _) (mem_univ i))
  have hn : 0 < n := Fin.pos i
  apply sub_neg.mpr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n by positivity)
  calc
    _ = (2 * (n : ℝ)^3 * 2^(2*k)) * (d^(2*k) * total y^2) := by
      unfold k; rw [mul_pow]; ring
    _ < 3^(2*k) * (d^(2*k) * total y^2) :=
      mul_lt_mul_of_pos_right (gap n) (by positivity)
    _ = (3*d)^(2*k) * total y^2 := by rw [mul_pow,mul_assoc]
    _ ≤ (3*d)^(2*k) * ((n : ℝ) * ∑ j, b j ^ 2) :=
      mul_le_mul_of_nonneg_left cs (by positivity)
    _ = (n : ℝ) * ((3*d)^(2*k) * ∑ j, b j ^ 2) := mul_left_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left row (by positivity)

end
end Max.Hypotheses.PolyMax.Sheet.Orthant
