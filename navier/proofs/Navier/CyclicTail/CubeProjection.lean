import Navier.CyclicTail.Shell

/-! Orthogonal projections for the cube cut, independent of any solve. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def inside (N : ℕ) := ContinuousLinearMap.id ℝ Lattice - exterior N

theorem exterior_inner (n : ℕ) (x y : Lattice) :
    ⟪exterior n x, y⟫_ℝ = ⟪x, exterior n y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [exterior_apply, exterior_apply]
  split <;> simp

theorem exterior_idem (n : ℕ) (x : Lattice) :
    exterior n (exterior n x) = exterior n x := by
  apply lp.ext
  funext k
  simp only [exterior_apply]
  split <;> rfl

theorem supported_inner {n : ℕ} {x y : Lattice} (hx : exterior n x = x)
    (hy : exterior n y = 0) : ⟪x, y⟫_ℝ = 0 := by
  rw [← hx, exterior_inner, hy, inner_zero_right]

end

end Navier.CyclicTail.Lattice
