import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldControl
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier

/-! # Transfer the physical defect threshold back to the centre

A small normalized defect at a nearby point uses its own distance
and mass. On the half gap ball these scales are bounded above by
constant multiples of the initial scales. This is the direction
needed to exclude a whole sphere by linearization at its centre.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBox

open Resolution.SplitScale FoldScale FoldControl EventModel EventZeros EventSize

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {C δ : ℝ}

def wide (C : ℝ) := max (4*C) (512*C^3)

def Box (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (δ : ℝ) :=
  (∀ a, |value p q i x a v| ≤ δ * first p q i x) ∧
    |volume p q i x v| ≤ δ * third p q i x

theorem zero (z : Vanishing p q i (point p x v)) : Box p q i x v 0 := by
  constructor
  · intro a
    rw [value,z.2.1 a,abs_zero,zero_mul]
  rw [volume,entries,z.2.2,abs_zero,zero_mul]

theorem near (off : ∀ j, x ≠ p j) (hv : ‖v‖ ≤ 1/2) (j : Fin n) :
    dist (point p x v) (p j) ≤ 2 * dist x (p j) := by
  have le := mul_le_of_le_one_right (gap_pos off).le (show ‖v‖ ≤ 1 by linarith)
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm _ x,distance off]
  linarith only [le,nearest p x j]

theorem transfer (one : 1 ≤ C) (cert : Control p q i x C)
    (off : ∀ j, x ≠ p j) (live : q i ≠ 0) (hv : ‖v‖ ≤ 1/2)
    (pos : 0 ≤ δ)
    (test : Small p q i (point p x v) (exactInput p (point p x v)) δ) :
    Box p q i x v (δ * wide C) := by
  have cp : 0 < C := by linarith
  have mp : 0 < massAt p q i x := EventModel.positive p q i x off live
  have low : 0 ≤ amount p q i x v := by
    unfold amount massAt mass
    apply Finset.sum_nonneg
    intro j _
    unfold massTerm r2 exactInput
    positivity
  have m : amount p q i x v ≤ 2*(C * massAt p q i x) :=
    (le_abs_self _).trans (cert.size.size v hv)
  have d := near off hv i
  constructor
  · intro a
    refine (test.1 a).trans ?_
    rw [mul_assoc δ]
    apply mul_le_mul_of_nonneg_left _ pos
    calc
      _ ≤ (2 * dist x (p i)) * (2*(C * massAt p q i x)) :=
        mul_le_mul d m low (by positivity)
      _ = 4*C * first p q i x := by unfold first; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by unfold first; positivity)
  refine test.2.trans ?_
  rw [mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ pos
  calc
    _ ≤ (2 * dist x (p i))^6 * (2*(C * massAt p q i x))^3 :=
      mul_le_mul (pow_le_pow_left₀ dist_nonneg d _) (pow_le_pow_left₀ low m _)
        (pow_nonneg low _) (by positivity)
    _ = 512*C^3 * third p q i x := by unfold third; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold third; positivity)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBox
