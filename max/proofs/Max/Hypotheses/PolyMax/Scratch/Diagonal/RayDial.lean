import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLengths

/-! # A bounded affine reading for each intrinsic length

Let z be the positive magnitude of the largest Cartesian displacement,
with the sign chosen out of a fixed two-element list. The reading
z/(z+d) detects a logarithmic radial change with coefficient
zd/(z+d)². This controls the two-sided ratio at the true radius.
The formula includes d=0, when the coefficient and tail vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDial

open RayAdjugate RayCrossover RayRatio
set_option autoImplicit false
noncomputable section

def gain (z d : ℝ) := z*d/(z+d)^2

variable {z r d : ℝ} {b : Bool} {c x : Space} {k : Fin 3}

theorem nonneg (zp : 0 ≤ z) (dp : 0 ≤ d) : 0 ≤ gain z d := by
  unfold gain
  positivity

theorem bound (zp : 0 < z) (dp : 0 ≤ d) (lo : z ≤ r) (hi : r ≤ 2*z) :
    tail r d ≤ 8 * gain z d := by
  have rp := zp.trans_le lo
  rw [gain,← mul_div_assoc]
  rcases le_total d r with le|le
  · rw [small rp dp le,div_le_div_iff₀ rp (by positivity),show (8:ℝ) * (z*d) = 8*z*d by ring]
    have a : (z+d)^2 ≤ 8 * z * r := by
      linarith only [pow_le_pow_left₀ (add_nonneg zp.le dp) (add_le_add lo le) 2,
        mul_le_mul_of_nonneg_right hi rp.le]
    linarith only [mul_le_mul_of_nonneg_left a dp]
  have pos := rp.trans_le le
  rw [← RayCrossover.flip,small pos rp.le le,div_le_div_iff₀ pos (by positivity)]
  have a : (z+d)^2 ≤ 4 * d^2 := by
    linarith only [pow_le_pow_left₀ (add_nonneg zp.le dp)
      (add_le_add (lo.trans le) (le_refl d)) 2]
  linarith only [mul_le_mul_of_nonneg_left a rp.le,mul_le_mul_of_nonneg_right hi (sq_nonneg d)]

def sign (b : Bool) : ℝ := if b then 1 else -1

def slot (z : ℝ) := decide (0 ≤ z)

theorem signed (z : ℝ) : sign (slot z) * z = |z| := by
  simp only [sign,slot,decide_eq_true_eq]
  split
  · rwa [one_mul,abs_of_nonneg]
  rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]

def measure (c : Space) (k : Fin 3) (b : Bool) (d : ℝ) : Frac :=
  ⟨sign b • EuclideanSpace.proj k,sign b • EuclideanSpace.proj k,
   c,c - (sign b * d) • basis k⟩

theorem den_eq (c x : Space) (k : Fin 3) (b : Bool) (d : ℝ) :
    den (measure c k b d) x = sign b * (x-c) k + d := by
  change sign b * (x-(c-(sign b * d) • basis k)) k = _
  cases b <;> simp [basis,sign] <;> ring

theorem legal (pos : 0 < sign b * (x-c) k) (dp : 0 ≤ d) :
    Valid (measure c k b d) x := by
  have a := add_pos_of_pos_of_nonneg pos dp
  rw [Valid,RayRatio.read,den_eq,abs_div,abs_of_pos a]
  refine ⟨a.ne',?_⟩
  change |sign b * (x-c) k| / _ ≤ 1
  rw [abs_of_pos pos,div_le_one a]
  exact le_add_of_nonneg_right dp

theorem derivative (pos : 0 < sign b * (x-c) k) (dp : 0 ≤ d) (v : Space) :
    fderiv ℝ (read (measure c k b d)) x v =
      gain (sign b * (x-c) k) d * (v k / (x-c) k) := by
  have a := add_pos_of_pos_of_nonneg pos dp
  have nz := (mul_ne_zero_iff.mp pos.ne').2
  have e := differential (legal pos dp).1 v
  rw [RayRatio.read,den_eq] at e
  change (sign b * (x-c) k + d) * _ =
    sign b * v k - sign b * (x-c) k / (sign b * (x-c) k + d) * (sign b * v k) at e
  apply mul_left_cancel₀ a.ne'
  rw [e,gain]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDial
