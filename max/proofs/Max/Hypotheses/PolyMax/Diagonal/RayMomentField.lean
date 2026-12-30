import Max.Hypotheses.PolyMax.Diagonal.RaySignedPair

/-! # Inverse-distance weights for arbitrary signed transport -/
namespace Max.Hypotheses.PolyMax.Diagonal.RayMomentField

open RaySignedPlan RaySignedPair Finset
set_option autoImplicit false
noncomputable section

variable {n l : ℕ}

def edges (p : Fin n → Space) (T : Plan n l) (x : Space) (d : ℕ) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j)) /
    radius x (p (T.left j)) (p (T.right j)) ^ (d+1)

theorem radius_nn (x a b : Space) : 0 ≤ radius x a b := le_min dist_nonneg dist_nonneg

theorem nonneg (p : Fin n → Space) (T : Plan n l) (x : Space) (d : ℕ) :
    0 ≤ edges p T x d := by
  apply sum_nonneg
  intro j _
  have := radius_nn x (p (T.left j)) (p (T.right j))
  positivity

end
end Max.Hypotheses.PolyMax.Diagonal.RayMomentField
