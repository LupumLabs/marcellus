import Mhd.Kyp.Hall.Contact.Box
import Mhd.Kyp.Hall.Contact.Term
import Mathlib.Tactic.FinCases

/-! The seven equations and their exact value at the affine contact. -/

namespace Mhd.HallContrast.Continuation

open Term

def equations : Fin 7 → Term :=
  let x := var 0
  let y := var 1
  let j := var 2
  let h := var 3
  let z := var 4
  let l := var 5
  let e := var 6
  let r := var 7
  let half := Term.inv 2 (by decide)
  let third := Term.inv 3 (by decide)
  let supply := 7 * Term.inv 5 (by decide)
  let cost := 15 * Term.inv 4 (by decide) * e
  let p := 4 * z * third
  let q := 2 * y * third
  let w := p - l
  let s := 2 * h * third
  let a := 4 * (z - x) - 1 - cost * (p*p)
  let b := (supply + 4*y) * third - cost * (q*q)
  let d := l + y - cost * p * q
  let g := 4*x - 1 - cost * (w*w)
  let k := (supply - 4*(z+y)) * third - cost * (q*q)
  let m := l - x - cost * w * q
  let u := 4 * (r*z - j) - 1 - cost * (p*p)
  let v := (supply + 4*h) * third - cost * (s*s)
  let t := l + r*h - cost * p * s
  let fx := -4 * b
  let gx := 4*k + 2*m
  let fy := a * (4*third - e*10*third*y) - 2*d*(1 - e*5*half*p)
  let gy := g * (-4*third - e*10*third*y) + 5*m*e*w
  ![a*b-d*d, g*k-m*m, u*v-t*t,
    4*j - 1 - cost * (w*w), l - r*j - cost * w * s,
    (supply - 4*(r*z+h)) * third - cost * (s*s), fx*gy - fy*gx]

noncomputable def input (P : SplitDesign) (c ε : ℝ) : Input :=
  ![P.slow.X, P.slow.Y, P.fastX, P.fastY, P.slow.Z, P.slow.L, ε, ratio c]

private theorem val_sub (x : Input) (p q : Term) :
    value x (p - q) = value x p - value x q := by
  rw [sub_eq_add_neg]
  rfl

set_option maxHeartbeats 1500000 in
theorem value_eq (P : SplitDesign) (c ε : ℝ) (i : Fin 7) :
    value (input P c ε) (equations i) = residual P c ε i := by
  fin_cases i <;>
    simp only [equations, residual, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.isValue, val_sub,
      value, input, fx, fy, gx, gy, Block.det, left, right, Block.penalize,
      SplitDesign.fast, pow_two, div_eq_mul_inv, one_mul] <;> norm_num
  ring

private theorem slow_dependence (A : SplitContact) :
    fx A.design 0 * gy A.design 0 - fy A.design 0 * gx A.design 0 = 0 := by
  have h₀ := eq_neg_of_add_eq_zero_left (SplitContact.null_row A.slowLeft.1 A.slowLeft_zero)
  have h₁ := eq_neg_of_add_eq_zero_left (SplitContact.null_row A.slowRight.1 A.slowRight_zero)
  have h₂ := null_diagonal A.slowLeft.1 A.slowLeft_zero
  have h₃ := null_diagonal A.slowRight.1 A.slowRight_zero
  simp only [fx, gy, fy, gx, SplitContact.design, h₀, h₁, h₂, h₃]
  linear_combination -16/3 * (left A.p 1 0).b * (right A.p 1 0).b * A.dependent

theorem at_base (A : SplitContact) (i : Fin 7) :
    value (input A.design A.contrast 0) (equations i) = 0 := by
  rw [value_eq]
  have h := slow_dependence A
  unfold residual
  rw [h, A.ratio_contrast, A.fast_eq, A.fastRight, A.fastLeft.2.1]
  simp only [SplitContact.design, A.slowLeft.2.1, A.slowRight.2.1]
  fin_cases i <;> rfl

end Mhd.HallContrast.Continuation
