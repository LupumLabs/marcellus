import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFraction
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount

/-! # A common shortening by one quarter yields a polynomial bound

One regular sample of the shortened array suffices. It need not be
maximal or include all regular observations. The deletion may change
the positions and strengths, but there is just one shortened array.
The resulting exponent depends logarithmically on the loss factor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShrink

open Electrostatics Challenge JointMixedFraction Filter

set_option autoImplicit false
noncomputable section

variable {n m k D B a : ℕ}

def Step (n D B a : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ 4*m ≤ 3*n ∧ maxCount n ≤ D*maxCount m + B*n^a

theorem from_sample {p : Fin m → Space} {q : Fin m → ℝ} {z : Fin k → Space}
    (hm : 0 < m) (small : 4*m ≤ 3*n) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (cost : maxCount n ≤ D*k+B*n^a) :
    Step n D B a := by
  have cap := JointWeakDeleteCount.regular_bound hm inj reg
  rw [Fintype.card_fin] at cap
  exact ⟨m,hm,small,cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left D cap) _)⟩

theorem isolated (h : ∀ᶠ n : ℕ in atTop, Step n D B a) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(degree D a)) := by
  apply JointMixedFraction.isolated (B := B) (a := a) (le_max_left ..)
  filter_upwards [h] with n step
  obtain ⟨m,hm,small,cap⟩ := step
  exact ⟨m,D,hm,by omega,fits D a small,cap⟩

theorem polynomial (h : ∀ᶠ n : ℕ in atTop, Step n D B a) : PolynomialMaxwell := by
  obtain ⟨C,cap⟩ := isolated h
  exact ⟨C,degree D a,cap⟩

/-- Fixed constants, including a fixed positive retained fraction. -/
def Target : Prop :=
  ∃ D B a : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, Step n D B a

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShrink
