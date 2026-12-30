import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAngle

/-! # A signed three-source approximation at one original root

The error is measured using the original gap and unsigned
slope. The approximating charges may include a correction
at the receiver. Both the force and the unsigned change of
slope are required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeSource

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

def coeff (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q Q : Fin n → ℝ)
    (x : Space) (i : Fin 3) := weight p Q x (ι i) / slope p q x

def total (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  ∑ i, coeff ι p q Q x i

def action (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (s : ℝ) (a : Fin n → ℝ) :=
  ∑ i, weight p q x i / s * a i

theorem estimate (hs : 0 < s) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    {a : Fin n → ℝ} (bound : ∀ i, |a i| ≤ R) :
    |action p q x s a| ≤ slope p q x / s * R := by
  rw [action,Conditioned.slope,Finset.sum_div,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_div,weight,abs_div,abs_pow,abs_of_nonneg dist_nonneg,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (bound i) (by positivity)

variable [NeZero n]

structure Model (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q Q : Fin n → ℝ)
    (x : Space) (δ : ℝ) : Prop where
  root : Equilibrium p q x
  sp : 0 < slope p q x
  nonneg : 0 ≤ δ
  small : δ ≤ 1
  support : ∀ i ∉ Set.range ι, Q i = 0
  tail : slope p (Q-q) x ≤ δ*slope p q x
  force : ‖field p Q x‖ ≤ δ*(gap p x*slope p q x)

namespace Model
variable (h : Model ι p q Q x δ)
include h

theorem evaluate (a : Fin n → ℝ) :
    (∑ i, coeff ι p q Q x i*a (ι i)) = action p Q x (slope p q x) a := by
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ fun _ => rfl
  intro i hi
  simp [weight,h.support i hi]

theorem error {a : Fin n → ℝ} (bound : ∀ i, |a i| ≤ R) :
    |(∑ i, coeff ι p q Q x i*a (ι i)) - action p q x (slope p q x) a| ≤ δ*R := by
  have hr := (abs_nonneg _).trans (bound (ι 0))
  rw [h.evaluate,show action p Q x (slope p q x) a - action p q x (slope p q x) a =
      action p (Q-q) x (slope p q x) a by
    simp only [action,← Finset.sum_sub_distrib,weight,Pi.sub_apply,sub_div,sub_mul]]
  exact (estimate h.sp _ _ _ bound).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ h.sp).mpr h.tail) hr)

theorem size (i : Fin 3) : |coeff ι p q Q x i| ≤ 2 := by
  let a := fun j => if j = ι i then (1:ℝ) else 0
  have low (j) : |a j| ≤ 1 := by unfold a; split <;> norm_num
  have err := h.error low
  have one := estimate h.sp p q x low
  rw [div_self h.sp.ne',mul_one] at one
  rw [Fintype.sum_eq_single i (fun j hj => by simp [a,ι.injective.ne hj]),
    show a (ι i) = 1 by simp [a],mul_one] at err
  exact (abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp one,abs_le.mp err,h.small]))

end Model

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeSource
