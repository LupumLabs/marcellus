import Navier.CyclicTail.Lattice

/-! Energy floors on the full strong lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

/-- A lower bound for the strong operator on the full lattice. -/
def Admissible (γ : ℝ) : Prop :=
  ∀ x : Lattice, γ * ‖x‖ ^ 2 ≤ ⟪Lattice.operator x, x⟫_ℝ

theorem Admissible.mono {γ δ : ℝ} (h : Admissible γ) (le : δ ≤ γ) : Admissible δ :=
  fun x => (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans (h x)

theorem Admissible.of_near {b : ℕ} (scan : Near b) (half : 5000 ≤ b) :
    Admissible (1 - (b : ℝ) / 10000) :=
  Lattice.realization.floor_of_near scan half

theorem Admissible.of_kernel {γ : ℝ} (h : γ ≤ 4902 / 10000) : Admissible γ :=
  Admissible.mono Lattice.floor h

end Navier.CyclicTail
