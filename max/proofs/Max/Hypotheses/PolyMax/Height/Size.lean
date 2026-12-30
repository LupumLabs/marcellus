import Max.Hypotheses.PolyMax.Height.Size.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A double exponential bound for the sampling denominator

The discriminant degree has a linear logarithm. It enters the second
radius as a base, raised to a quadratic exponent. The larger coefficient
estimate enters only as a multiplicative factor, so a cubic inner
exponent suffices for the entire denominator.
-/

namespace Max.Hypotheses.PolyMax.Height

set_option autoImplicit false

/-- All three parameters give monotone budgets for the sampling grid. -/
theorem gridSize_mono {m d b m' d' b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    gridSize m d b ≤ gridSize m' d' b' := by
  unfold gridSize radius
  gcongr <;> omega

namespace Size

variable {n : ℕ}

/-- The last exponential in the grid denominator dominates the other factors. -/
private theorem grid_le (m d b : ℕ) :
    gridSize m d b ≤ 2 ^ (4 * ((b + d + 8) * radius (m + 1) d ^ 2)) := by
  let r := radius (m + 1) d
  have hr : (m + 1) * d + 2 ≤ r := Nat.le_self_pow (by positivity) _
  have hr' : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  let e := (b + d + 8) * r ^ 2
  have h₁ : m * d ≤ e := calc
    m * d ≤ (m + 1) * d + 2 := by rw [add_mul, one_mul]; omega
    _ ≤ r := hr
    _ ≤ r ^ 2 := Nat.le_self_pow (by decide) _
    _ ≤ e := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : b + d + 8 ≤ e := Nat.le_mul_of_pos_right _ hr'
  change m * d * 2 ^ b * 2 ^ e + 1 ≤ 2 ^ (4 * e)
  calc
    _ ≤ 2 ^ e * 2 ^ e * 2 ^ e + 1 := by
      have a : m * d ≤ 2 ^ e := h₁.trans Nat.lt_two_pow_self.le
      have c : b ≤ e := by omega
      gcongr
      decide
    _ ≤ 2 ^ e * 2 ^ e * 2 ^ e * 2 := by
      have t : 0 < 2 ^ e * 2 ^ e * 2 ^ e := by positivity
      omega
    _ = 2 ^ (e + e + e + 1) := by rw [pow_succ, pow_add, pow_add]
    _ ≤ 2 ^ (4 * e) := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first radius covers even the product over all signings. Reserve one
factor for the polynomial terms and another `n` factors for `2 ^ n`. -/
private theorem first_lower (hn : 0 < n) :
    n * n + 9 * n + 8 + n * 2 ^ n ≤ radius (4 * n) (10 * n) := by
  let t := 4 * n * (10 * n) + 2
  have h : n * n + 9 * n + 8 + n ≤ t := by
    dsimp [t]
    nlinarith [Nat.le_self_pow (n := 2) (by decide) n]
  have he : 2 ^ n ≤ t ^ n := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (n * n + 9 * n + 8 + n) * 2 ^ n := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)) _
    _ ≤ t * t ^ n := Nat.mul_le_mul h he
    _ = t ^ (n + 1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem site_log (hn : 0 < n) : n ≤ 2 ^ (n - 1) := by
  simpa [Nat.sub_add_cancel hn] using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n - 1))

/-- The simplex bound, with the polynomial and signed-mass terms included. -/
theorem degree_bound (hn : 0 < n) : D n ≤ 2 ^ (26*n) := by
  let t := 24^(4*n)
  have sq : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h : 2^n ≤ t :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 24) n).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have rise : n^2 ≤ n^2*t := Nat.le_mul_of_pos_right _ (by unfold t; positivity)
  have high : 2^n ≤ n^2*t := h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have max : t ≤ (2^19)^n := by
    unfold t
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 128 * n^2 * t := by
      rw [D,Dependence.Simplex.side]
      change 2 * (4 * n * (10 * n * t)) + n * n + 9 * n + 1 + 2 ^ n ≤ _
      linarith
    _ ≤ 2^7 * (2^(n-1))^2 * (2^19)^n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (site_log hn) _)) max
    _ = 2^(7 + (n-1)*2 + 19*n) := by rw [pow_add,pow_add,pow_mul,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem degree_le (hn : 0 < n) : D n ≤ radius (4*n) (10*n) := by
  calc
    _ ≤ 2^(26*n) := degree_bound hn
    _ ≤ (2^2)^(4*n*(4*n+1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _

private theorem factor_le (hn : 0 < n) :
    B n + D n + 8 ≤ 128 * n ^ 3 * radius (4 * n) (10 * n) ^ 2 := by
  let r := radius (4 * n) (10 * n)
  have low : n * n + 9 * n + 8 + n * 2 ^ n ≤ r := first_lower hn
  have cube : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have sq : r ≤ r ^ 2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (72 * n ^ 3) * r ^ 2 + (r + 3 * r) := by
      rw [B]
      have hd : D n ≤ r := degree_le hn
      have h : (64*n^3+8) * Dependence.Simplex.width (4*n) (10*n)^2 ≤ 72*n^3*r^2 :=
        Nat.mul_le_mul (show 64 * n ^ 3 + 8 ≤ 72 * n ^ 3 by omega)
          (Nat.pow_le_pow_left (Dependence.Simplex.width_le (4*n) (10*n)) 2)
      change (64 * n ^ 3 + 8) * Dependence.Simplex.width (4*n) (10*n) ^ 2 + n * n + 5 * n +
        n * 2 ^ n + D n + 8 ≤ _
      omega
    _ ≤ 128 * n ^ 3 * r ^ 2 := by
      nlinarith [Nat.le_mul_of_pos_left (r ^ 2) cube]

variable {k : ℕ}

private theorem first_upper (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    radius (4 * n) (10 * n) ≤ 2 ^ (120 * n ^ 2 * (k + 1)) := by
  have base : 4 * n * (10 * n) + 2 ≤ 2 ^ (6 * (k + 1)) := calc
    _ ≤ 64 * n ^ 2 := by nlinarith
    _ ≤ 2 ^ 6 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = 2 ^ (6 + k * 2) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have power : 4 * n * (4 * n + 1) ≤ 20 * n ^ 2 := by nlinarith
  calc
    _ ≤ (2 ^ (6 * (k + 1))) ^ (20 * n ^ 2) :=
      (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by positivity) power)
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- Number of bits sufficient to index the regions counted by
`Height.label_bound` in the Maxwell parameter space. -/
def bits (n : ℕ) := 108 * n ^ 2

theorem labels (hn : 0 < n) : (2 * D n) ^ (4*n) ≤ 2 ^ bits n := by
  calc
    _ ≤ (2 * 2^(26*n))^(4*n) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (degree_bound hn)) _
    _ = 2^((26*n+1)*(4*n)) := by rw [← pow_succ',← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold bits; nlinarith)

private theorem second_upper (hn : 0 < n) :
    radius (4 * n + 1) (D n) ^ 2 ≤ 2 ^ (1740 * n ^ 3) := by
  have h : 0 < D n := by unfold D; positivity
  have base : (4*n+1) * D n + 2 ≤ 2^(29*n) := calc
    _ ≤ 8*n * D n := by nlinarith
    _ ≤ 2^3 * 2^(n-1) * 2^(26*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (site_log hn)) (degree_bound hn)
    _ = 2^(3 + (n-1) + 26*n) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have power : (4*n+1) * (4*n+1+1) ≤ 30*n^2 := by nlinarith
  calc
    _ ≤ ((2^(29*n))^(30*n^2))^2 :=
      Nat.pow_le_pow_left
        ((Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by positivity) power)) _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring

private theorem factor_upper (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    B n + D n + 8 ≤ 2 ^ (247 * n ^ 2 * (k + 1)) := by
  have h : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  calc
    _ ≤ _ := factor_le hn
    _ ≤ 2 ^ 7 * (2 ^ k) ^ 3 * (2 ^ (120 * n ^ 2 * (k + 1))) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
        (Nat.pow_le_pow_left (first_upper hn hk) _)
    _ = 2 ^ (7 + k * 3 + 120 * n ^ 2 * (k + 1) * 2) := by
      rw [pow_add, pow_add, pow_mul 2 k 3, pow_mul 2 _ 2]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.le_mul_of_pos_left (k + 1) h])

private theorem combined (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    gridSize (4*n) (D n) (B n) ≤ 2^(2^(2 + (247*n^2*(k+1) + 1740*n^3))) := by
  refine (grid_le _ _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (factor_upper hn hk) (second_upper hn))

/-- A cubic inner exponent suffices, including the cost of all signings. -/
theorem bound_cubic (hn : 0 < n) :
    gridSize (4*n) (D n) (B n) ≤ 2^(2^(2000*n^3)) := by
  refine (combined hn (site_log hn)).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) ?_))
  rw [Nat.sub_add_cancel hn, mul_assoc 247, ← pow_succ, show 2 + 1 = (3 : ℕ) from rfl]
  have : 0 < n^3 := by positivity
  omega

/-- Retain the earlier estimate for callers with an explicit bit budget. -/
theorem bound_pow (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    gridSize (4 * n) (D n) (B n) ≤ 2 ^ (2 ^ (7700 * n ^ 4 * (k + 1))) := by
  refine (combined hn hk).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) ?_))
  have h : n ^ 2 * (k + 1) ≤ n ^ 4 * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by decide))
  have g : n^3 ≤ n^4 * (k+1) :=
    (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have t : 0 < n^4 * (k+1) := by positivity
  linarith

/-- The logarithmic estimate for the grid denominator. -/
theorem bound_log (hn : 0 < n) :
    gridSize (4 * n) (D n) (B n) ≤ 2 ^ (2 ^ (7700 * n ^ 4 * (Nat.clog 2 n + 1))) :=
  bound_pow hn (Nat.le_pow_clog (by decide) _)

/-- A polynomial inner exponent for every positive site count. -/
theorem bound (hn : 0 < n) :
    gridSize (4 * n) (D n) (B n) ≤ 2 ^ (2 ^ (7700 * n ^ 5)) := by
  simpa only [Nat.sub_add_cancel hn, mul_assoc, ← pow_succ] using bound_pow hn (site_log hn)

/-- The same estimate applies to smaller budgets, including a discriminant
that omits the product of signed masses. -/
theorem bound_of_le (hn : 0 < n) {m d b : ℕ}
    (hm : m ≤ 4 * n) (hd : d ≤ D n) (hb : b ≤ B n) :
    gridSize m d b ≤ 2 ^ (2 ^ (7700 * n ^ 5)) :=
  (gridSize_mono hm hd hb).trans (bound hn)

end Size
end Max.Hypotheses.PolyMax.Height
