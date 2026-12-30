import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDyadic

/-! # A uniform surplus for the additive deletion fee

The slight difference between 69.31 and 69.305 supplies the
polynomial error even when its degree equals the majorant degree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSurplus

open JointPolynomialPrice JointMixedDyadic

set_option autoImplicit false
noncomputable section

variable {A C d n h w x y : ℕ}

def coefficient (n A : ℕ) : ℝ := A + 69305/1000 * (n / depth n)

theorem compare {u v a b t : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (sl : (t+u)*b ≤ t*a) (room : v*(t+u) ≤ t*u) :
    t*b + v*a ≤ t*a := by
  apply le_of_mul_le_mul_left _ (show 0 < t+u by positivity)
  linear_combination t * sl + a * room

theorem room (hn : 2 ≤ n) (ha : A ≤ h) (big : 1000*(h+140)^2 ≤ n) :
    coefficient n A < n ∧ (n:ℝ)*major (n-1) h +
      (coefficient n A + 1/1000)*major n h ≤ n*major n h := by
  let u := (h:ℝ) + rate * (n/depth n)
  let v := coefficient n A + 1/1000
  have np : 0 < (n:ℝ) := by positivity
  have dp := pos n
  have rp := rate_pos
  have up : 0 ≤ u := by unfold u; positivity
  obtain ⟨r1,r2⟩ := ratio (by omega : 0 < n)
  have gap : v + 1/1000 ≤ u := by
    unfold v u coefficient rate
    linarith only [r1, (Nat.cast_le.mpr ha : (A:ℝ) ≤ h)]
  have low : u ≤ h + 140 := by unfold u rate; linarith only [r2]
  have large : 1000*((h:ℝ)+140)^2 ≤ n := by exact_mod_cast big
  have slack : v*u ≤ n*(1/1000:ℝ) := by
    have l := mul_le_mul (show v ≤ h+140 by linarith only [low,gap]) low up (by positivity)
    linarith only [l,large]
  constructor
  · have easy : h + 140 ≤ n := by nlinarith
    unfold v at gap
    have real : (h:ℝ) + 140 ≤ n := by exact_mod_cast easy
    linarith only [low,gap,real]
  have budget : v*((n:ℝ)+u) ≤ n*u := by
    linear_combination (n:ℝ)*gap + slack
  exact compare np up (by unfold major weight; positivity) (slope hn h) budget

theorem read
    (inc : 1000*linear n*n*(x-y) ≤ (1000*linear n*A+69305*n)*x + C*linear n*n^d) :
    (n:ℝ)*x ≤ n*(y:ℝ) + coefficient n A*x + C*(n:ℝ)^d/1000 := by
  have le := Nat.mul_le_mul_left (1000*linear n*n) (show x ≤ y+(x-y) by omega)
  rw [Nat.mul_add] at le
  have step : 1000*depth n*n*x ≤ 1000*depth n*n*y +
      ((1000*depth n*A+69305*n)*x + C*depth n*(n:ℝ)^d) := by
    unfold depth
    exact_mod_cast le.trans (Nat.add_le_add_left inc _)
  have dp := pos n
  unfold coefficient
  field_simp
  linarith only [step]

theorem step (hn : 2 ≤ n) (ha : A ≤ h) (big : 1000*(h+140)^2 ≤ n) (hd : d ≤ h+100)
    (fee : C*2^100 ≤ w) (old : (y:ℝ) ≤ w * major (n-1) h)
    (inc : 1000*linear n*n*(x-y) ≤ (1000*linear n*A+69305*n)*x + C*linear n*n^d) :
    (x:ℝ) ≤ w * major n h := by
  obtain ⟨less,slack⟩ := room hn ha big
  have prev := read inc
  have dp := pos n
  have price : C*(n:ℝ)^d ≤ w*major n h := by
    have l := (pow_le_pow_right₀ (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) hd).trans
      (lower (by omega) h)
    apply (mul_le_mul_of_nonneg_left l (show 0 ≤ (C:ℝ) by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fee) (by unfold major weight; positivity)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr less)
  linear_combination prev + (n:ℝ)*old + price/1000 + (w:ℝ)*slack

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSurplus
