import Mathlib.Analysis.Complex.Norm

/-! Componentwise error for one fixed-point radix-two butterfly. -/

namespace Mhd.Certificates.FFT

/-- Rotate the second input, rounding each component down once. -/
def butterfly (u : ℤ) (t a b : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let r := (t.1*b.1 - t.2*b.2) / u
  let i := (t.2*b.1 + t.1*b.2) / u
  ((a.1 + r, a.2 + i), (a.1 - r, a.2 - i))

/-- Both integer components approximate the corresponding scaled values. -/
def Near (u E : ℤ) (z : ℂ) (v : ℤ × ℤ) : Prop :=
  |(u : ℝ)*z.re - (v.1 : ℝ)| ≤ (E : ℝ) ∧ |(u : ℝ)*z.im - (v.2 : ℝ)| ≤ (E : ℝ)

private theorem add_error {u E F x y : ℝ} {a b : ℤ}
    (hx : |u*x - a| ≤ E) (hy : |u*y - b| ≤ F) :
    |u*(x+y) - ((a+b : ℤ) : ℝ)| ≤ E+F := by
  rw [Int.cast_add, mul_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem sub_error {u E F x y : ℝ} {a b : ℤ}
    (hx : |u*x - a| ≤ E) (hy : |u*y - b| ≤ F) :
    |u*(x-y) - ((a-b : ℤ) : ℝ)| ≤ E+F := by
  rw [Int.cast_sub, mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem product_error {u E w S t b : ℤ} {z y : ℝ}
    (ht : |t| ≤ u) (hz : |(u : ℝ)*z - t| ≤ (w : ℝ))
    (hb : |(u : ℝ)*y - b| ≤ (E : ℝ)) (hy : |y| ≤ (S : ℝ)) :
    |(u : ℝ)*u*(z*y) - ((t*b : ℤ) : ℝ)| ≤ (u : ℝ)*(E + (w : ℝ)*S) := by
  have ht' : |(t : ℝ)| ≤ (u : ℝ) := by exact_mod_cast ht
  have hu := (abs_nonneg _).trans ht'
  have hw := (abs_nonneg _).trans hz
  calc
    _ = |(t : ℝ)*(u*y-b) + u*((u*z-t)*y)| := by rw [Int.cast_mul]; congr 1; ring
    _ ≤ |(t : ℝ)*(u*y-b)| + |(u : ℝ)*((u*z-t)*y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul (u : ℝ), abs_mul _ y, abs_of_nonneg hu, mul_add]
      exact add_le_add (mul_le_mul ht' hb (abs_nonneg _) hu)
        (mul_le_mul_of_nonneg_left (mul_le_mul hz hy (abs_nonneg _) hw) hu)

private theorem round_error {u n : ℤ} {x F : ℝ} (hu : 0 < u)
    (hx : |(u : ℝ)*u*x - n| ≤ u*F + u*F) :
    |(u : ℝ)*x - ((n/u : ℤ) : ℝ)| ≤ F+F+1 := by
  have hp : (0 : ℝ) < u := Int.cast_pos.mpr hu
  have hr : |n % u| ≤ u := by
    rw [abs_of_nonneg (Int.emod_nonneg n hu.ne')]
    exact (Int.emod_lt_of_pos n hu).le
  rw [Int.emod_def] at hr
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, ← mul_assoc, mul_add, mul_add, mul_one]
  exact (abs_sub_le _ (n : ℝ) _).trans (add_le_add hx (by exact_mod_cast hr))

/-- The same error budget covers the sum and difference outputs. -/
theorem butterfly_spec {u E w S : ℤ} {t a b : ℤ × ℤ} {z x y : ℂ}
    (hu : 0 < u) (ht₁ : |t.1| ≤ u) (ht₂ : |t.2| ≤ u)
    (ht : Near u w z t) (ha : Near u E x a) (hb : Near u E y b) (hy : ‖y‖ ≤ (S : ℝ)) :
    Near u (3*E + 2*w*S + 1) (x+z*y) (butterfly u t a b).1 ∧
    Near u (3*E + 2*w*S + 1) (x-z*y) (butterfly u t a b).2 := by
  have yr := (Complex.abs_re_le_norm y).trans hy
  have yi := (Complex.abs_im_le_norm y).trans hy
  have hr := round_error hu (sub_error (product_error ht₁ ht.1 hb.1 yr)
    (product_error ht₂ ht.2 hb.2 yi))
  have hi := round_error hu (add_error (product_error ht₂ ht.2 hb.1 yr)
    (product_error ht₁ ht.1 hb.2 yi))
  rw [add_comm (z.im*y.re)] at hi
  unfold Near
  rw [show ((3*E + 2*w*S + 1 : ℤ) : ℝ) =
    E + ((E + (w : ℝ)*S) + (E + (w : ℝ)*S) + 1) by push_cast; ring]
  exact ⟨⟨add_error ha.1 hr, add_error ha.2 hi⟩, ⟨sub_error ha.1 hr, sub_error ha.2 hi⟩⟩

end Mhd.Certificates.FFT
