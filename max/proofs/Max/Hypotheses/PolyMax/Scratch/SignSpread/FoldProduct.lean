import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldJet
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

/-! # Quantitative product rule for the determinant test

A quadratic remainder for each entry gives a common bound for
the full determinant. The estimate needs no inverse matrix and
continues to hold at singular points.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldProduct

open EventModel FoldJet

set_option autoImplicit false
noncomputable section


variable {C D : ℝ} {f g : Space → ℝ}

private theorem cross {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem product (a : Bound f C) (b : Bound g D) : Bound (fun v => f v * g v) (6*C*D) := by
  have h := a.diff.hasFDerivAt.fun_mul b.diff.hasFDerivAt
  have c := a.nonneg
  have d := b.nonneg
  refine ⟨h.differentiableAt,?_,?_,?_⟩
  · exact (cross a.val b.val).trans (by nlinarith)
  · intro v
    rw [h.fderiv,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,
      smul_eq_mul]
    refine ((abs_add_le ..).trans
      (add_le_add (cross a.val (b.lin v)) (cross b.val (a.lin v)))).trans ?_
    linarith only [show 0 ≤ C*D*‖v‖ by positivity]
  intro v hv
  rw [h.fderiv,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  have h1 := cross a.val (b.err v hv)
  have h2 := cross b.val (a.err v hv)
  have h3 := cross (a.delta v hv) (b.delta v hv)
  have u := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h1 h2)) h3)
  exact le_trans (le_of_eq (congrArg abs (by ring))) (u.trans_eq (by ring))

theorem det {A : Space → Mat} (a : ∀ i j, Bound (fun v => A v i j) C) :
    Bound (fun v => (A v).det) (216*C^3) := by
  have t (i j k l m u : Axis) := product (product (a i j) (a k l)) (a m u)
  simp only [Matrix.det_fin_three]
  exact (((((t 0 0 1 1 2 2).sub (t 0 0 1 2 2 1)).sub (t 0 1 1 0 2 2)).add
    (t 0 1 1 2 2 0)).add (t 0 2 1 0 2 1) |>.sub (t 0 2 1 1 2 0)).mono (by ring_nf; exact le_rfl)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldProduct
