import Max.Hypotheses.PolyMax.Diagonal.JointWeakDeleteGain

/-! # Assign a nearby point to its unique nearest equilibrium -/
namespace Max.Hypotheses.PolyMax.Diagonal.JointWeakDeleteClaim

open Electrostatics Resolution.SplitScale
open JointWeakDeleteGain

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y : Space} {T : Finset Space}

def Owns (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) :=
  ∀ z, Equilibrium p q z → z ≠ x → dist x y < dist z y

def Claimed (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  ∃ y, Nondegenerate p Q y ∧ Owns p q x y

theorem unique {z : Space} (hx : Equilibrium p q x) (hz : Equilibrium p q z)
    (a : Owns p q x y) (b : Owns p q z y) : x = z := by
  by_contra ne
  exact (a z hz (Ne.symm ne)).not_ge (b x hx ne).le

variable [NeZero n] {L : ℕ} {δ : ℝ}

theorem inside (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (close : dist x y ≤ reach p x L) : Owns p q x y := by
  intro z rz ne
  by_contra! bad
  apply ne
  apply (same active root gain _ rz.2).symm
  linarith only [dist_triangle_right x z y,bad,close]

end
end Max.Hypotheses.PolyMax.Diagonal.JointWeakDeleteClaim
