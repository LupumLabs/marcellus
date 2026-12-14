import Navier.Analysis.HallStencilMode

/-!
# Live Hall fields and the ambient residual

The two parity sums are removed separately in each field. This is equivalent
to annihilating the kernel of the centered difference on every even cycle.
The storage penalty uses the actual ambient output.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix
open scoped Polynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

def Live (X : Site n → ℝ) : Prop :=
  ∀ r (e : ℕ), e < 2 → (∑ i : ZMod n, if i.val % 2 = e then field X r i else 0) = 0

def physical (l : ℝ) (A : Matrix (Site n) (Site n) ℝ) (X : Site n → ℝ) : ℝ :=
  let Y := A *ᵥ X - (6 / 5 : ℝ) • X;
  -(field X 0 ⬝ᵥ field X 0 + field X 1 ⬝ᵥ field X 1) +
    7 / 5 * (field X 2 ⬝ᵥ field X 2 + field X 3 ⬝ᵥ field X 3) +
    4 * l * ((A *ᵥ X) ⬝ᵥ generator X) -
    15 / 4 * (field Y 2 ⬝ᵥ field Y 2 + field Y 3 ⬝ᵥ field Y 3)

def Strict (l : ℝ) (A : Matrix (Site n) (Site n) ℝ) : Prop :=
  Aᵀ = A ∧ (∀ X, Live X → Live (A *ᵥ X)) ∧ ∀ X, Live X → X ≠ 0 →
    0 < physical l A X ∧ 1 / 2 * (X ⬝ᵥ X) < X ⬝ᵥ (A *ᵥ X) ∧ X ⬝ᵥ (A *ᵥ X) < 2 * (X ⬝ᵥ X)

private theorem kernel_constant {y : ZMod n → ℝ} (hy : C n *ᵥ y = 0) (i : ZMod n) :
    y i = y ((i.val % 2 : ℕ) : ZMod n) := by
  have step (j : ZMod n) : y (j + 2) = y j := by
    have h := congrFun hy (j + 1)
    rw [C_apply, add_assoc, one_add_one_eq_two, add_sub_cancel_right] at h
    change (y (j + 2) - y j) / 2 = 0 at h
    linarith only [h]
  have aux (k : ℕ) : y (k : ZMod n) = y ((k % 2 : ℕ) : ZMod n) := by
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k hk _ =>
      rw [Nat.add_mod_right, Nat.cast_add, Nat.cast_ofNat, step, hk]
  simpa only [ZMod.natCast_zmod_val] using aux i.val

theorem live_iff (hn : 2 ∣ n) (X : Site n → ℝ) :
    Live X ↔ ∀ r (y : ZMod n → ℝ), C n *ᵥ y = 0 → y ⬝ᵥ field X r = 0 := by
  constructor
  · intro h r y hy
    have term (i : ZMod n) : y i * field X r i =
        y 0 * (if i.val % 2 = 0 then field X r i else 0) +
        y 1 * (if i.val % 2 = 1 then field X r i else 0) := by
      rw [kernel_constant hy i]
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with h | h <;> simp [h]
    simp only [dotProduct, term, Finset.sum_add_distrib, ← Finset.mul_sum,
      h r 0 (by decide), h r 1 (by decide), mul_zero, add_zero]
  · intro h r e _
    let y : ZMod n → ℝ := fun i => if i.val % 2 = e then 1 else 0
    have hy : C n *ᵥ y = 0 := by
      funext i
      have mod2 (j : ZMod n) : (j.val : ZMod 2) = ZMod.castHom hn (ZMod 2) j := by
        rw [← map_natCast (ZMod.castHom hn (ZMod 2)), ZMod.natCast_zmod_val]
      have eq : (i + 1).val % 2 = (i - 1).val % 2 := by
        rw [← ZMod.val_natCast, ← ZMod.val_natCast, mod2, mod2, map_add, map_sub, map_one,
          sub_eq_add_neg, show (-1 : ZMod 2) = 1 by decide]
      rw [C_apply]
      simp [y, eq]
    simpa [dotProduct, y, ite_mul] using h r y hy

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.live_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.live_iff
