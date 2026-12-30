import Max.Hypotheses.PolyMax.Bidegree.Divided
import Max.Hypotheses.PolyMax.Bidegree.Kernel.Determinant
import Max.Hypotheses.PolyMax.Bidegree.Kernel.Positive
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # A signed criterion for interpolation at a prescribed degree

Off the diagonal the difference of two roots lies in the kernel of
the divided difference matrix. On the diagonal a single polynomial
weight orients all the selected Jacobians.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

set_option autoImplicit false
noncomputable section

variable {α β : Type} {J : Type*} [Fintype J] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {D : α ⊕ β → Degree} {e d : Degree} {H : Form α β} {x : J → Point α β}

theorem sum_varDegree (α β : Type) [Fintype α] [Fintype β] :
    (∑ j : α ⊕ β, varDegree j) = (Fintype.card α,Fintype.card β) := by
  rw [Fintype.sum_sum_type]
  simp [Prod.mk_add_mk]

/-- The determinant of the divided differences, weighted at its first
argument by H, is a positive diagonal kernel on these roots. -/
theorem interpolates_of_orientation {F : Point α β → α ⊕ β → ℝ}
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (hH : H ∈ level α β e)
    (split : ∀ a b : Degree, a + b + (Fintype.card α,Fintype.card β) ≤ e + ∑ i, D i →
      a ≤ d ∨ b ≤ d)
    (inj : Function.Injective x)
    (roots : ∀ i, F (x i) = 0)
    (pos : ∀ i, 0 < H (x i) * (jacobian F (x i)).det) : Interpolates x d := by
  obtain ⟨A,step,diag,hA⟩ := divided (F := F) deg
  have w : PairBound 0 e (fun u (_ : Point α β) => H u) := by
    simpa only [Pi.one_apply,mul_one] using
      PairBound.pure (cost := 0) (total := e) hH (one 0) (by simp)
  have prod := w.mul (PairBound.det hA)
  rw [zero_add,sum_varDegree] at prod
  refine prod.interpolates split (fun i j ne => ?_) (fun i => ?_)
  swap
  · change 0 < H (x i) * (A (x i) (x i)).det
    rw [diag]
    exact pos i
  change H (x i) * (A (x i) (x j)).det = 0
  refine mul_eq_zero_of_right _ (by_contra fun hn => ne (inj (coord_ext ?_)))
  let v (l : α ⊕ β) := coord l (x i) - coord l (x j)
  have eq : (A (x i) (x j)).mulVec v = 0 := by
    ext k
    exact (step _ _ k).trans (by rw [roots,roots]; exact sub_self _)
  have van := Matrix.eq_zero_of_mulVec_eq_zero hn eq
  exact fun l => sub_eq_zero.mp (congrFun van l)

end
end Max.Hypotheses.PolyMax.Bidegree
