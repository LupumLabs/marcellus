import Max.Hypotheses.PolyMax.Bidegree.Divided.Scalar
import Max.Hypotheses.PolyMax.Bidegree.Divided.Jacobian

/-! # A divided-difference matrix with a joint bidegree budget

On the diagonal this matrix is the Jacobian. At two distinct roots
their coordinate difference is a nonzero null vector. Every term in
the determinant spends exactly one unit per column, from that column's
block, across the two endpoints together.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Divided differences of a square system, with separate budgets per row
and the cost of the differentiated coordinate recorded in every column. -/
theorem divided {F : Point α β → α ⊕ β → ℝ} {D : α ⊕ β → Degree}
    (mem : ∀ i, (fun z => F z i) ∈ level α β (D i)) :
    ∃ A : Point α β → Point α β → Matrix (α ⊕ β) (α ⊕ β) ℝ,
      (∀ u v i, ∑ j, A u v i j * (coord j u - coord j v) = F u i - F v i) ∧
      (∀ z, A z z = jacobian F z) ∧
      ∀ i j, PairBound (varDegree j) (D i) (fun u v => A u v i j) := by
  choose A step diag bound using fun i => divided_row (mem i)
  refine ⟨fun u v => Matrix.of fun i j => A i u v j, fun u v i => step i u v, ?_, bound⟩
  have diff : Differentiable ℝ F := differentiable_pi.mpr fun i =>
    (smooth (mem i)).differentiable one_ne_zero
  intro z
  ext i j
  change A i z z j = _
  rw [diag, fderiv_apply (diff z)]
  rfl

end Max.Hypotheses.PolyMax.Bidegree
