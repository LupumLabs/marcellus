import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWeights

/-! # Recover the physical tests after scaling

The force carries one factor of the initial distance to the moving
site and the matrix two. The mass has no external distance factor.
The identities respect real inversion at zero as well.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTerms

open Finset FoldScale FoldWeights FoldAtom EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {x : Space}

theorem price (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (v : Space) :
    mass p q i (point p x v) (exactInput p (point p x v)) =
      ∑ j, (|major p q x i j| * near (pair p x i j v) +
        |minor p q x j| * far (pair p x i j v)) := by
  apply sum_congr rfl
  intro j _
  have d := dist_pos.mpr (off j)
  simp only [exactInput,massTerm,r2,FoldScale.length off,major,minor,near,far,pair,
    abs_div,abs_mul,abs_pow,abs_of_nonneg dist_nonneg]
  by_cases h : ‖vec p x j v‖ = 0
  · simp [h]
  field_simp

theorem force_eq (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (v : Space) (a : Axis) :
    residual p q i (point p x v) (exactInput p (point p x v)) a =
      dist x (p i) * ∑ j, mixed p q x i j * force a (pair p x i j v) := by
  rw [EventModel.residual,mul_sum]
  apply sum_congr rfl
  intro j _
  have d := dist_pos.mpr (off j)
  simp only [exactInput,forceTerm,r2,FoldScale.length off,recover off,mixed,force,pair,
    real_inner_smul_left,real_inner_smul_right,PiLp.smul_apply,smul_eq_mul]
  by_cases h : ‖vec p x j v‖ = 0
  · simp [h]
  field_simp

theorem tide_eq (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (v : Space)
    (a b : Axis) :
    matrix p q i (point p x v) (exactInput p (point p x v)) a b =
      dist x (p i)^2 * ∑ j, (major p q x i j * main a b (pair p x i j v) -
        mixed p q x i j * shift a b (pair p x i j v)) := by
  rw [matrix,Matrix.of_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  have d := dist_pos.mpr (off j)
  simp only [exactInput,jacTerm,tidal,r2,FoldScale.length off,recover off,major,mixed,
    main,shift,tide,pair,real_inner_smul_left,real_inner_smul_right,PiLp.smul_apply,smul_eq_mul]
  by_cases h : ‖vec p x j v‖ = 0
  · simp [h]
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTerms
