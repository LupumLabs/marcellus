import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalShape

/-! # The signed reconstruction of one source

The affine denominator h depends on the source and chart, while
the height t is shared. The retained coordinate and the unsigned
amount are rational functions of position. The remaining normalized
shape is multiplied by the actual sign before summation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSource

open Electrostatics RayRationalFrame RayRationalShape RayRationalFactor RayRationalOrder
open RayRationalSeries Conditioned.InvCube RayRationalJet

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x v : Space} {f : Chart n}
  {j : Fin n} {R : ℝ}

def sign (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1

def amount (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (j : Fin n) (x : Space) :=
  |q j| * height p f x / lengthAt p f j x ^ 3

def lead (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (j : Fin n) (k : Fin 3) (d : ℕ) (x : Space) :=
  q j * (x-p j) k / lengthAt p f j x ^ 3 * truncation (steps d+2) (defect p f j x)

def signed (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (j : Fin n) (k : Fin 3) (d : ℕ) (x : Space) :=
  sign (q j) * shape p f j k d x

theorem estimate (h : Input p f x v R j) (q : Fin n → ℝ) (k : Fin 3) (d : ℕ) :
    Bound x v R (signed p q f j k d) (2^23 * tiny d) := by
  have hi : |sign (q j)| ≤ 1 := by unfold sign; split <;> norm_num
  simpa only [one_mul] using! scalar (shape_estimate h k d) hi

theorem value_eq (pos : 0 < height p f x) (off : x ≠ p j) :
    value (defect p f j x) = lengthAt p f j x ^ 3 / dist x (p j) ^ 3 := by
  have len := length_pos pos j
  rw [defect,value_scaled (pow_pos (dist_pos.mpr off) 2),Real.sqrt_sq len.le,
    Real.sqrt_sq dist_nonneg]

theorem error_eq (d : ℕ) (pos : 0 < height p f x) (u : defect p f j x ≠ 0) :
    height p f x * factor p f j x * rem d (defect p f j x) =
      lengthAt p f j x *
        (value (defect p f j x) - truncation (steps d+2) (defect p f j x)) := by
  have len := length_pos pos j
  have deq : height p f x * factor p f j x = lengthAt p f j x * defect p f j x := by
    rw [extract pos,RayRationalFrame.scale]
    field_simp
  rw [deq,rem,divided,RayRationalSeries.residual,mul_assoc,mul_div_cancel₀ _ u]

theorem exact (d : ℕ) (k : Fin 3) (pos : 0 < height p f x) (off : x ≠ p j)
    (u : defect p f j x ≠ 0) :
    weight p q x j * (x-p j) k = lead p q f j k d x + amount p q f j x * signed p q f j k d x := by
  have len := length_pos pos j
  have signed_q : |q j| * sign (q j) = q j := by
    unfold sign
    split
    next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have e := error_eq d pos u
  rw [value_eq pos off] at e
  rw [weight,lead,amount,signed,shape,coordinate pos]
  calc
    _ = q j * (x-p j) k / lengthAt p f j x ^ 3 *
        (lengthAt p f j x ^ 3 / dist x (p j) ^ 3) := by field_simp
    _ = _ := by
      have id : lengthAt p f j x ^ 3 / dist x (p j) ^ 3 =
          truncation (steps d+2) (defect p f j x) +
          (height p f x * factor p f j x * rem d (defect p f j x)) / lengthAt p f j x := by
        rw [e,mul_div_cancel_left₀ _ len.ne']
        ring
      rw [id,mul_add]
      congr 1
      conv_lhs => rw [← signed_q]
      ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSource
