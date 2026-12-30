import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform quadratic error estimate at the origin

Use one constant for the value, derivative and first-order remainder.
Finite sums add the constants. The source weights can therefore be
charged in absolute value before summation, regardless of signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldJet

open Finset

set_option autoImplicit false
noncomputable section


structure Bound (f : Space → ℝ) (C : ℝ) : Prop where
  diff : DifferentiableAt ℝ f 0
  val : |f 0| ≤ C
  lin : ∀ v, |fderiv ℝ f 0 v| ≤ C*‖v‖
  err : ∀ v, ‖v‖ ≤ 1/2 → |f v - f 0 - fderiv ℝ f 0 v| ≤ C*‖v‖^2

namespace Bound

variable {C D : ℝ} {f g : Space → ℝ}

theorem nonneg (a : Bound f C) : 0 ≤ C := (abs_nonneg _).trans a.val

theorem mono (a : Bound f C) (h : C ≤ D) : Bound f D :=
  ⟨a.diff,a.val.trans h,fun v => (a.lin v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun v hv => (a.err v hv).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

theorem delta (a : Bound f C) (v : Space) (hv : ‖v‖ ≤ 1/2) :
    |f v - f 0| ≤ 2*C*‖v‖ := by
  have h := (abs_add_le (f v - f 0 - fderiv ℝ f 0 v) (fderiv ℝ f 0 v)).trans
    (add_le_add (a.err v hv) (a.lin v))
  rw [sub_add_cancel] at h
  have le : ‖v‖^2 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left le a.nonneg])

theorem size (a : Bound f C) (v : Space) (hv : ‖v‖ ≤ 1/2) : |f v| ≤ 2*C := by
  have h := (abs_add_le (f v - f 0) (f 0)).trans (add_le_add (a.delta v hv) a.val)
  rw [sub_add_cancel] at h
  linarith only [h,mul_le_mul_of_nonneg_left hv a.nonneg]

theorem add (a : Bound f C) (b : Bound g D) : Bound (fun v => f v + g v) (C+D) := by
  have h := a.diff.hasFDerivAt.fun_add b.diff.hasFDerivAt
  refine ⟨h.differentiableAt,(abs_add_le ..).trans (add_le_add a.val b.val),?_,?_⟩
  · intro v
    rw [h.fderiv,_root_.add_apply,add_mul]
    exact (abs_add_le ..).trans (add_le_add (a.lin v) (b.lin v))
  intro v hv
  rw [h.fderiv,_root_.add_apply,add_mul]
  have u := (abs_add_le ..).trans (add_le_add (a.err v hv) (b.err v hv))
  refine le_trans ?_ u
  exact le_of_eq (congrArg abs (by ring))

theorem sub (a : Bound f C) (b : Bound g D) : Bound (fun v => f v - g v) (C+D) := by
  have h := a.diff.hasFDerivAt.fun_sub b.diff.hasFDerivAt
  refine ⟨h.differentiableAt,(abs_sub ..).trans (add_le_add a.val b.val),?_,?_⟩
  · intro v
    rw [h.fderiv,_root_.sub_apply,add_mul]
    exact (abs_sub ..).trans (add_le_add (a.lin v) (b.lin v))
  intro v hv
  rw [h.fderiv,_root_.sub_apply,add_mul]
  have u := (abs_sub ..).trans (add_le_add (a.err v hv) (b.err v hv))
  refine le_trans ?_ u
  exact le_of_eq (congrArg abs (by ring))

theorem scale (a : Bound f C) (r : ℝ) : Bound (fun v => r*f v) (|r| * C) := by
  have h := a.diff.hasFDerivAt.const_mul r
  refine ⟨h.differentiableAt,?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left a.val (abs_nonneg _)
  · intro v
    rw [h.fderiv,_root_.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.lin v) (abs_nonneg _)
  intro v hv
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,← mul_sub,← mul_sub,abs_mul,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.err v hv) (abs_nonneg _)

theorem sum {ι : Type*} {s : Finset ι} {a : ι → Space → ℝ} {K : ι → ℝ}
    (h : ∀ i ∈ s, Bound (a i) (K i)) : Bound (fun v => ∑ i ∈ s, a i v) (∑ i ∈ s, K i) := by
  have d := HasFDerivAt.fun_sum (fun i hi => (h i hi).diff.hasFDerivAt)
  refine ⟨d.differentiableAt,(abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i hi => (h i hi).val),?_,?_⟩
  · intro v
    rw [d.fderiv,_root_.sum_apply,sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).lin v)
  intro v hv
  rw [d.fderiv,_root_.sum_apply,← sum_sub_distrib,← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).err v hv)

end Bound

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldJet
