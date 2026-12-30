import Max.Hypotheses.PolyMax.Bidegree.Signature.Kernel

/-! # Orthogonal solution witnesses -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set

set_option autoImplicit false
noncomputable section

/-- A family of complex solutions on which the kernel has a nonsingular
diagonal matrix. No conjugation is used in this pairing. -/
def Witness {α β ι : Type} {h : Degree} (G : Grid α β h) (F : Point α β → ι → ℝ)
    (K : Kernel α β) (m : ℕ) : Prop :=
  ∃ a : Fin m → G.Weight, (∀ i, Solution G F (a i)) ∧
    (∀ i j, i ≠ j → G.pair K (a i) (a j) = 0) ∧
    ∀ i, G.pair K (a i) (a i) ≠ 0

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
