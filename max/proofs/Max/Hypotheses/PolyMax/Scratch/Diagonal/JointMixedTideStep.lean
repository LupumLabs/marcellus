import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTide

/-! # A first-order spatial step for one tidal matrix entry -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTideStep

open Electrostatics SignSpread EventModel JointMixedTide
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem product {d t a b e f h : ℝ} (pos : 0 < d) (ht : 0 ≤ t)
    (val : |a| ≤ 4*d^2) (step : |b-a| ≤ 10*d^2*t) (err : |b-a-e| ≤ 4*d^2*t^2)
    (size : |f| ≤ 32) (change : |f-1| ≤ 1024*t) (quad : |f-1+h| ≤ 8192*t^2) :
    |f*b-a| ≤ 8192*d^2*t ∧ |f*b-a-(e-h*a)| ≤ 65536*d^2*t^2 := by
  constructor
  · rw [show f*b-a = (f-1)*a + f*(b-a) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1024*t*(4*d^2) + 32*(10*d^2*t) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ d^2*t by positivity]
  rw [show f*b-a-(e-h*a) = (f-1+h)*a + (f-1)*(b-a) + (b-a-e) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 8192*t^2*(4*d^2) + 1024*t*(10*d^2*t) + 4*d^2*t^2 := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ d^2*t^2 by positivity]

def term (x a : Space) (q : ℝ) (i j : Axis) :=
  q * (dist x a ^ 5)⁻¹ * tidal x a i j

def jet (x a v : Space) (q : ℝ) (i j : Axis) :=
  q * (dist x a ^ 5)⁻¹ * (variation x a v i j -
    (5 * ⟪x-a,v⟫ / dist x a ^ 2) * tidal x a i j)

theorem single (x y a : Space) (q : ℝ) (i j : Axis)
    (hd : 0 < dist x a) (close : dist x y ≤ dist x a / 2) :
    |term y a q i j - term x a q i j| ≤
        |q|/dist x a^3 * (8192 * (dist x y / dist x a)) ∧
    |term y a q i j - term x a q i j - jet x a (y-x) q i j| ≤
        |q|/dist x a^3 * (65536 * (dist x y / dist x a)^2) := by
  let d := dist x a
  let t := dist x y / d
  let u := dist y a / d
  let f := 1/u^5
  let h := 5 * ⟪x-a,y-x⟫ / dist x a^2
  have ht : t ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hu : |u-1| ≤ t := by
    unfold u t d
    rw [div_sub_one hd.ne',abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hd.le
  have lo : 1/2 ≤ u := by linarith [(abs_le.mp hu).1]
  have pos : 0 < u := by linarith
  have size : |f| ≤ 32 := by
    unfold f
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) lo 5]
  have lin : (5/2)*(u^2-1-t^2) = h := by
    unfold h t u d
    rw [div_pow,squared x y a]
    field_simp
    ring
  have ch := radial ht hu
  rw [lin] at ch
  have st : |tidal y a i j - tidal x a i j| ≤ 10*d^2*t := by
    refine (variation_bound x y a i j close).trans_eq ?_
    unfold t d
    field_simp
  have rem : |tidal y a i j - tidal x a i j - variation x a (y-x) i j| ≤ 4*d^2*t^2 := by
    refine (tidal_remainder x y a i j).trans_eq ?_
    unfold t d
    field_simp
  obtain ⟨b,e⟩ := product hd (by unfold t; positivity) (EventBounds.tide x a i j)
    st rem size ch.1 ch.2
  have nz : 0 < dist y a := by linarith [dist_triangle x y a]
  have eq : q * (dist y a ^ 5)⁻¹ = q * (dist x a^5)⁻¹ * f := by
    unfold f u d
    field_simp
  unfold term jet
  rw [eq,mul_assoc (q * (dist x a ^ 5)⁻¹),← mul_sub,← mul_sub]
  rw [abs_mul,abs_mul (q * (dist x a^5)⁻¹)]
  rw [abs_mul,abs_inv,abs_of_pos (pow_pos hd 5)]
  constructor
  · refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
    unfold t d
    field_simp
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq ?_
  unfold t d
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTideStep
