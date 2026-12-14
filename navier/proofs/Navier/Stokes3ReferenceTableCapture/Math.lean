import Mathlib.Tactic

/-! Signed directed rounding with a retained fractional remainder. -/

namespace Navier.Stokes3ReferenceTableCapture.Math

set_option autoImplicit false

def signed (negative : Bool) (x : ℚ) : ℚ := if negative then -x else x

def Remainder (sticky : Bool) (f : ℚ) : Prop :=
  0 ≤ f ∧ f < 1 ∧ (sticky = false → f = 0)

def Directed (upward : Bool) (input rounded : ℚ) : Prop :=
  if upward then input ≤ rounded else rounded ≤ input

def bump (negative upward sticky : Bool) (n : Nat) : Nat :=
  if sticky && (upward != negative) then n+1 else n

theorem bump_outward (negative upward sticky : Bool) (n : Nat) (f : ℚ)
    (fraction : Remainder sticky f) :
    Directed upward (signed negative ((n : ℚ)+f)) (signed negative (bump negative upward sticky n)) := by
  obtain ⟨nonnegative,small,zero⟩ := fraction
  cases sticky <;> cases upward <;> cases negative <;>
    simp_all [Directed,signed,bump] <;> linarith

theorem directed_scale (upward : Bool) (x y scale : ℚ) (positive : 0 ≤ scale)
    (bound : Directed upward x y) : Directed upward (x*scale) (y*scale) := by
  cases upward
  · exact mul_le_mul_of_nonneg_right bound positive
  · exact mul_le_mul_of_nonneg_right bound positive

theorem directed_real (upward : Bool) (x y : ℚ) (bound : Directed upward x y) :
    if upward then (x : ℝ) ≤ y else (y : ℝ) ≤ x := by
  cases upward <;> exact_mod_cast bound

theorem normalize_value (n k : Nat) (exponent : Int) :
    ((n * 2^k : Nat) : ℚ) * (2 : ℚ)^(exponent-(k : Int)) = (n : ℚ)*2^exponent := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),zpow_natCast]
  field_simp

theorem split_remainder (n k : Nat) (sticky : Bool) (f : ℚ) (fraction : Remainder sticky f) :
    let g : ℚ := ((n % 2^k : Nat) + f) / (2:ℚ)^k
    0 ≤ g ∧ g < 1 ∧ ((n / 2^k : Nat) + g) * (2:ℚ)^k = (n : ℚ)+f := by
  dsimp only
  have positive : 0 < (2:ℚ)^k := by positivity
  have remainder : ((n % 2^k : Nat) : ℚ) < (2:ℚ)^k := by exact_mod_cast Nat.mod_lt n (by positivity : 0 < 2^k)
  have remainderStep : ((n % 2^k : Nat) : ℚ)+1 ≤ (2:ℚ)^k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt n (by positivity : 0 < 2^k))
  have whole : (n : ℚ) = (n % 2^k : Nat) + (2:ℚ)^k * (n / 2^k : Nat) := by
    exact_mod_cast (Nat.mod_add_div n (2^k)).symm
  have nonnegative := fraction.1
  refine ⟨div_nonneg (by positivity) positive.le,(div_lt_one positive).mpr (by linarith [fraction.2.1]),?_⟩
  field_simp
  linarith

theorem quotient_scaled_small (n d bn bd k : Nat) (positive : 0<d) (db : 0<bd)
    (upper : n<2^bn) (lower : 2^(bd-1)≤d) (scale : bn+k=120+bd) :
    (n*2^k)/d<2^121 := by
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  have multiplied := Nat.mul_lt_mul_of_pos_right upper (by positivity : 0<2^k)
  have exponents : bn+k=121+(bd-1) := by omega
  rw [←pow_add,exponents,pow_add] at multiplied
  exact multiplied.trans_le (Nat.mul_le_mul_left _ lower)

theorem quotient_divisor_scaled_small (n d bn bd k : Nat) (positive : 0<d) (db : 0<bd)
    (upper : n<2^bn) (lower : 2^(bd-1)≤d) (scale : 120+bd+k=bn) :
    n/(d*2^k)<2^121 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<d*2^k)).mpr
  have exponents : bn=121+(bd-1)+k := by omega
  rw [exponents,pow_add,pow_add] at upper
  have monotone := Nat.mul_le_mul_left (2^121) (Nat.mul_le_mul_right (2^k) lower)
  exact upper.trans_le (by simpa only [Nat.mul_assoc] using monotone)

theorem quotient_remainder (n d : Nat) (sticky : Bool) (positive : 0<d)
    (exactWhenClear : sticky=false → n/d*d=n) :
    Remainder sticky (((n%d : Nat) : ℚ)/(d:ℚ)) ∧
      (n/d : Nat) + (((n%d : Nat) : ℚ)/(d:ℚ)) = (n:ℚ)/d := by
  have den : (0:ℚ)<d := by exact_mod_cast positive
  have small : ((n%d : Nat) : ℚ)<d := by exact_mod_cast Nat.mod_lt n positive
  have whole : ((n/d : Nat) : ℚ)*(d:ℚ)+(n%d : Nat)=n := by exact_mod_cast (show n/d*d+n%d=n by simpa only [Nat.mul_comm] using Nat.div_add_mod n d)
  refine ⟨⟨div_nonneg (by positivity) den.le,(div_lt_one den).mpr small,?_⟩,?_⟩
  · intro clear
    have zero : n%d=0 := by
      have h:=exactWhenClear clear
      have balance : n/d*d+n%d=n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n d
      omega
    simp only [zero,Nat.cast_zero,zero_div]
  · field_simp
    exact whole

end Navier.Stokes3ReferenceTableCapture.Math
