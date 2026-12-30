import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFactor
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalOrder

/-! # Differential estimates in measured coordinates

The common direction-dependent budget R is allowed to vanish. Every
linear change here refers to the actual spatial Fréchet derivative,
so the estimates apply on arbitrary two-dimensional tangent planes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalJet

open Finset Filter Topology
set_option autoImplicit false
noncomputable section

variable {x v : Space} {R a b : ℝ} {f g : Space → ℝ}

structure Bound (x v : Space) (R : ℝ) (f : Space → ℝ) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  size : |f x| ≤ a
  rate : |fderiv ℝ f x v| ≤ a * R

theorem Bound.nonneg (h : Bound x v R f a) : 0 ≤ a := (abs_nonneg _).trans h.size

theorem Bound.congr (h : Bound x v R f a) (eq : g =ᶠ[𝓝 x] f) : Bound x v R g a :=
  ⟨h.diff.congr_of_eventuallyEq eq,by rw [eq.eq_of_nhds]; exact h.size,
    by rw [eq.fderiv_eq]; exact h.rate⟩

theorem fixed (hr : 0 ≤ R) {c : ℝ} (le : |c| ≤ a) :
    Bound x v R (fun _ => c) a := by
  refine ⟨differentiableAt_const _,le,?_⟩
  simpa using mul_nonneg ((abs_nonneg _).trans le) hr

theorem Bound.add (h : Bound x v R f a) (k : Bound x v R g b) :
    Bound x v R (fun y => f y + g y) (a+b) := by
  refine ⟨h.diff.add k.diff,(abs_add_le ..).trans (add_le_add h.size k.size),?_⟩
  rw [fderiv_fun_add h.diff k.diff,_root_.add_apply,add_mul]
  exact (abs_add_le ..).trans (add_le_add h.rate k.rate)

theorem Bound.neg (h : Bound x v R f a) : Bound x v R (fun y => -f y) a := by
  refine ⟨h.diff.neg,by rw [abs_neg]; exact h.size,?_⟩
  rw [fderiv_fun_neg,_root_.neg_apply,abs_neg]
  exact h.rate

theorem Bound.sub (h : Bound x v R f a) (k : Bound x v R g b) :
    Bound x v R (fun y => f y - g y) (a+b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Bound.mul (h : Bound x v R f a) (k : Bound x v R g b) :
    Bound x v R (fun y => f y * g y) (2*a*b) := by
  refine ⟨h.diff.mul k.diff,?_,?_⟩
  · rw [abs_mul]
    refine (mul_le_mul h.size k.size (abs_nonneg _) h.nonneg).trans ?_
    linarith only [mul_nonneg h.nonneg k.nonneg]
  rw [fderiv_fun_mul h.diff k.diff,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.size k.rate (abs_nonneg _) h.nonneg)
    (mul_le_mul k.size h.rate (abs_nonneg _) k.nonneg)).trans_eq (by ring)

theorem scalar {c : ℝ} (h : Bound x v R f a) (le : |c| ≤ b) :
    Bound x v R (fun y => c * f y) (b*a) := by
  have p := (abs_nonneg _).trans le
  refine ⟨h.diff.const_mul c,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul le h.size (abs_nonneg _) p
  have u := (h.diff.hasFDerivAt.const_mul c).fderiv
  rw [u,_root_.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul le h.rate (abs_nonneg _) p

theorem three {F : Fin 3 → Space → ℝ} (h : ∀ i, Bound x v R (F i) a) :
    Bound x v R (fun y => ∑ i, F i y) (3*a) := by
  simpa only [Fin.sum_univ_three,show 3*a = a+a+a by ring] using
    ((h 0).add (h 1)).add (h 2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalJet
