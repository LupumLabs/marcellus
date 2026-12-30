import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSection

/-! # A differentiable lift to the normalized kernel system

Use one fixed physical right-hand side throughout the neighborhood.
Cramer's numerator is a polynomial in the adjusted matrix entries.
When it is nonzero, normalization gives a unit kernel candidate
depending differentiably on position.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLift

open Electrostatics Challenge Folds Prepared Polar EventModel FoldCramer FoldSection

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x b : Space}

def axis (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (b y : Space) :=
  ‖col p q i b y‖⁻¹ • col p q i b y

def lift (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (b y : Space) : State :=
  (increment p q i y,y,axis p q i b y)

theorem entry (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (a c : Axis) :
    DifferentiableAt ℝ (fun y => mat p q i y a c) x := by
  have d (j) : DifferentiableAt ℝ (fun y : Space => dist y (p j)) x :=
    differentiableAt_id.dist ℝ (differentiableAt_const _) (off j)
  have z (j) : DifferentiableAt ℝ (fun y : Space => y - p j) x :=
    differentiableAt_id.sub_const _
  have e (j k) : DifferentiableAt ℝ (fun y : Space => (y - p j) k) x :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).differentiableAt.comp x (z j)
  have t (j) : DifferentiableAt ℝ (fun y => tidal y (p j) a c) x :=
    (((d j).pow 2).mul (differentiableAt_const _)).sub
      (((e j a).const_mul 3).mul (e j c))
  simp only [mat,matrix,Matrix.of_apply]
  apply DifferentiableAt.fun_sum
  intro j _
  have w := ((d j).pow 5).inv (pow_ne_zero _ (dist_ne_zero.mpr (off j)))
  exact (w.const_mul (q j)).mul ((((d i).pow 2).pow 2 |>.mul (t j)).sub
    ((((d j).pow 2).mul ((z i).inner ℝ (z j))).mul (t i)))

theorem smooth (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (b : Space) :
    DifferentiableAt ℝ (col p q i b) x := by
  apply (differentiableAt_piLp 2).mpr
  intro a
  change DifferentiableAt ℝ (fun y => (mat p q i y).cramer (coord b) a) x
  have d (j k : Axis) :
      DifferentiableAt ℝ (fun y => (mat p q i y).updateCol a (coord b) j k) x := by
    by_cases h : k = a
    · simp only [Matrix.updateCol_apply,h,if_true]
      exact differentiableAt_const _
    simp only [Matrix.updateCol_apply,h,if_false]
    exact entry off q i j k
  simp only [Matrix.cramer_apply,Matrix.det_fin_three]
  fun_prop

theorem unit (ne : col p q i b x ≠ 0) : ‖axis p q i b x‖ = 1 :=
  norm_smul_inv_norm ne

theorem diff (off : ∀ j, x ≠ p j) (ne : col p q i b x ≠ 0) :
    DifferentiableAt ℝ (lift p q i b) x := by
  have c := smooth off q i b
  have a := ((c.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul c
  have d : DifferentiableAt ℝ (increment p q i) x :=
    (differentiableAt_id.dist ℝ (differentiableAt_const _) (off i)).neg.mul
      ((differentiableAt_id.sub_const (p i)).inner ℝ
        (hasStrictFDerivAt_field (q := q) off).differentiableAt)
  exact d.prodMk (differentiableAt_id.prodMk a)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLift
