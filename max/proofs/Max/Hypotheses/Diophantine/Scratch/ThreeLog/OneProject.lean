import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneUnit
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneClear

/-! # The rational product along its p-adic exponent line

The primitive exponent pair is denoted by b. If its second component has
inverse u at p, the normalized abscissa of column (r,t) is r - u b₁ t.
The error at every nonnegative multiplicative exponent retains the original
congruence of the signed product.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneProject

open scoped Padic
open OneGrid OneUnit Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

def form (b : Pair) (α β : ℚ) : ℚ := α ^ b.1 * β ^ b.2

variable {p s V : ℕ} [Fact p.Prime] {α β : ℚ} {a d u : ℤ_[p]} {b : Pair}

def along (hs : 0 < s) (a d : ℤ_[p]) (b : Pair) (z : ℤ_[p]) : ℤ_[p] :=
  principalPower hs a (z * b.1) * principalPower hs d (z * b.2)

theorem at_one (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d) (b : Pair) :
    ((along hs a d b 1 - 1 : ℤ_[p]) : ℚ_[p]) = ↑(form b α β - 1) := by
  rw [along, one_mul, one_mul, PadicInt.coe_sub, PadicInt.coe_mul, signed hs ha,
    signed hs hd, PadicInt.coe_one, form, Rat.cast_sub, Rat.cast_mul, Rat.cast_one]

theorem extend (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d) (hne : form b α β ≠ 1)
    (hV : (V : ℤ) ≤ padicValRat p (form b α β - 1)) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ V ∣ along hs a d b z - 1 := by
  have hc : Continuous (along hs a d b) :=
    ((Power.continuous hs a).comp (continuous_id.mul continuous_const)).mul
      ((Power.continuous hs d).comp (continuous_id.mul continuous_const))
  refine Power.extend hc ?_ ?_
    ((divisibility (at_one hs ha hd b) (sub_ne_zero.mpr hne)).mpr hV) z
  · simp [along, Power.zero]
  intro x y
  simp only [along, add_mul, Power.add]
  ring

def x (u : ℤ_[p]) (b : Pair) (j : Index) : ℤ_[p] := j.1 - u * j.2 * b.1

theorem coord_cast (hu : (b.2 : ℤ_[p]) * u = 1) (j : Index) :
    (coord b j : ℤ_[p]) = b.2 * x u b j := by
  simp only [coord, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination j.2 * (b.1 : ℤ_[p]) * hu

def ordinate (hs : 0 < s) (a d : ℤ_[p]) (j : Index) (l : ℕ) : ℤ_[p] :=
  principalPower hs a (l * (j.1 : ℤ_[p])) * principalPower hs d (l * (j.2 : ℤ_[p]))

theorem ordinate_cast (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d) (j : Index) (l : ℕ) :
    (ordinate hs a d j l : ℚ_[p]) = ↑((α ^ j.1 * β ^ j.2) ^ l) := by
  rw [ordinate, PadicInt.coe_mul, ← Nat.cast_mul, ← Nat.cast_mul, natural hs ha, natural hs hd,
    mul_pow, ← pow_mul, ← pow_mul, Rat.cast_mul]
  rw [mul_comm l, mul_comm l]

theorem factor (hs : 0 < s) (a d : ℤ_[p]) (hu : (b.2 : ℤ_[p]) * u = 1)
    (j : Index) (l : ℕ) :
    ordinate hs a d j l = principalPower hs a (l * x u b j) *
      along hs a d b (l * u * j.2) := by
  rw [ordinate, along, ← mul_assoc, ← Power.add]
  congr 2
  · unfold x
    ring
  · linear_combination -(l * (j.2 : ℤ_[p])) * hu

theorem error (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d)
    (hu : (b.2 : ℤ_[p]) * u = 1) (hne : form b α β ≠ 1)
    (hV : (V : ℤ) ≤ padicValRat p (form b α β - 1)) (j : Index) (l : ℕ) :
    (p : ℤ_[p]) ^ V ∣ ordinate hs a d j l - principalPower hs a (l * x u b j) := by
  rw [factor hs a d hu, ← mul_sub_one]
  exact dvd_mul_of_dvd_right (extend hs ha hd hne hV _) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneProject
