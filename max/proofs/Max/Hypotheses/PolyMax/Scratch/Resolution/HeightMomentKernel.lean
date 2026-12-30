import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRadial

/-! # An anchored secant of uniformly bounded moment cost

The matrix sends the displacement to the exact source increment.
At the anchor it is the actual source derivative. Its entries cost
at most 56 on a unit box when the dimensionless radius is at most 1/32.
The two variables need not enter symmetrically.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentKernel

open BranchFlatMoment BranchFlatCost BranchFlatKernel Conditioned.InvCube HeightMomentRadial
open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {u : Space} {r : ℝ}

def entry (u x : Space) (r : ℝ) (j k : Fin 3) : ℝ :=
  (if j = k then 1 else 0) * value (arg u x r) -
    u j * (shift (arg u x r) * (2*u k + r*x k))

theorem anchor (u : Space) (r : ℝ) (j k : Fin 3) :
    entry u 0 r j k = (if j = k then 1 else 0) - 3*u j*u k := by
  simp [entry, arg, value, origin]
  ring

theorem secant (u x : Space) (r : ℝ) (j : Fin 3) :
    r * (∑ k, entry u x r j k * x k) = value (arg u x r) * (u j + r*x j) - u j := by
  have ip : (∑ k, (2*u k+r*x k)*x k) = 2*⟪u,x⟫ + r*‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,PiLp.inner_apply,Real.inner_apply]
  have action : (∑ k, entry u x r j k * x k) =
      value (arg u x r) * x j -
        u j * (shift (arg u x r) * (2*⟪u,x⟫ + r*‖x‖^2)) := by
    rw [← ip, mul_sum, mul_sum]
    simp only [entry, sub_mul, mul_assoc, sum_sub_distrib]
    simp
  rw [action]
  have e := congrArg (fun z : ℝ => z * u j) (HeightMomentRadial.identity (arg u x r))
  dsimp only at e
  simp only [arg] at e ⊢
  linear_combination e

theorem argument (hw : ∀ j, Cost v (fun i => w i j) 1) (unit : ‖u‖ = 1)
    (hr : 0 ≤ r) (small : 32*r ≤ 1) : Cost v (fun i => arg u (w i) r) (1/2) := by
  have ip : Cost v (fun i => ⟪u,w i⟫) 3 := by
    have c (j : Fin 3) : Cost v (fun i => u j*w i j) 1 :=
      ((hw j).scale (u j)).mono (by simpa using coordinate unit.le j)
    simpa only [PiLp.inner_apply,Real.inner_apply,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one] using total c
  have norm : Cost v (fun i => ‖w i‖^2) 3 := by
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,one_pow] using
        total fun j => (hw j).pow 2
  apply ((ip.scale (-2*r)).sub (norm.scale (r^2))).mono
  rw [abs_of_nonpos (by linarith : -2*r ≤ 0), abs_of_nonneg (sq_nonneg r)]
  nlinarith

theorem cost (box : UnitBox v) (hw : ∀ j, Cost v (fun i => w i j) 1) (unit : ‖u‖ = 1)
    (hr : 0 ≤ r) (small : 32*r ≤ 1) (j k : Fin 3) :
    Cost v (fun i => entry u (w i) r j k) 56 := by
  have z := argument hw unit hr small
  have diag : |if j = k then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  have a := ((first box z).scale (if j = k then 1 else 0)).mono
    (show |if j = k then (1:ℝ) else 0| * 8 ≤ 8 by linarith)
  have b := ((constant (2*u k) v).add ((hw k).scale r)).mono
    (show |2*u k| + |r| * 1 ≤ 3 by
      rw [abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [coordinate unit.le k])
  exact (a.sub (((second box z).mul b).scale (u j))).mono (by linarith [coordinate unit.le j])

def delta (v : ι → Space) (a i : ι) := (2:ℝ)⁻¹ • (v i - v a)

theorem centered (box : UnitBox v) (a : ι) (j : Fin 3) :
    Cost v (fun i => delta v a i j) 1 := by
  refine (((coord v j).sub (constant (v a j) v)).scale (2:ℝ)⁻¹).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [box a j]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentKernel
