import Mhd.Kyp.Hall.Model.ApproximateRotation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The parity-constrained inverse on a Hall cycle

The inverse acts linearly on ambient data. Only its action on inputs
with both parity sums zero enters the storage construction.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ}

/-- Both parity sums vanish on this field. -/
def Balanced (f : Field m) : Prop :=
  ∀ p : ℕ, (∑ i : Fin (2*m), if i.val % 2 = p then f i else 0) = 0

variable [NeZero (2*m)]

/-- The difference annihilates both parity masks, hence its whole range
is balanced by skew symmetry. -/
theorem balanced_centered_difference (f : Field m) : Balanced (C f) := by
  intro p
  let u : Field m := fun i => if i.val % 2 = p then 1 else 0
  have hu : C u = 0 := by
    funext i
    have hm : 2*m ≠ 0 := NeZero.ne _
    have flip (j : Fin (2*m)) : (j+1).val % 2 ≠ j.val % 2 := by
      rw [Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m),
        show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega)]
      omega
    have hleft := flip (i-1)
    rw [sub_add_cancel] at hleft
    have hright := flip i
    have hpar : (i+1).val % 2 = (i-1).val % 2 := by omega
    simp [C, u, hpar]
  have h := C_skew u f
  rw [hu, zero_dotProduct, neg_zero] at h
  simpa [dotProduct, u, ite_mul] using h

/-- Estimates for the inverse, its gradient and the velocity coupling.
The parameter `r` bounds the nonzero singular values of `C` from below. -/
structure Green (Z : Field m →ₗ[ℝ] Field m) (r : ℝ) : Prop where
  preserves : ∀ {f}, Balanced f → Balanced (Z f)
  gradient_live : ∀ {f}, Balanced f → Balanced (C (Z f))
  solve : ∀ {f}, Balanced f → C (C (Z f)) = -f
  symm : ∀ {f g}, Balanced f → Balanced g → Z f ⬝ᵥ g = f ⬝ᵥ Z g
  skew : ∀ {f g}, Balanced f → Balanced g → C (Z f) ⬝ᵥ g = -(f ⬝ᵥ C (Z g))
  inverse_bound : ∀ {f}, Balanced f → r^4 * (Z f ⬝ᵥ Z f) ≤ f ⬝ᵥ f
  gradient_bound : ∀ {f}, Balanced f → r^2 * (C (Z f) ⬝ᵥ C (Z f)) ≤ f ⬝ᵥ f
  velocity_bound : ∀ {f}, Balanced f →
    r^4 * ((Z f - (1/2 : ℝ) • f) ⬝ᵥ (Z f - (1/2 : ℝ) • f)) ≤ f ⬝ᵥ f

end
end Mhd.Kyp.Hall.Model.Cycle
