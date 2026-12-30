import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTube

/-! # Compare the physical times using only the first spatial position

Both columns on the right and left of the comparison are evaluated
at y in the original field. The times may exceed one. The constant
is independent of n, the visible precision and the donor charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRatio

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointWeakDeleteMerge JointMixedLinear JointMixedSliceMap
open JointMixedSliceGain JointOrderScale JointOrderSpread
open JointMixedSliceSpeed JointMixedRegularTest JointDoseSecant
open JointDoseTube
open scoped Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R b : Fin n → ℝ}
  {x y z : Space} {A : Mat} {k : Axis} {t u : ℝ}

def weight (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (y : Space) :=
  |column p (Q-q) (J p q y) k y|

def Close (a b : ℝ) := 250000*a ≤ 250001*b ∧ 250000*b ≤ 250001*a

private theorem near {a b c : ℝ}
    (ha : 1048576 * |a-c| < |c|) (hb : 1048576 * |b-c| < |c|) :
    1048575 * |a| ≤ 1048577 * |b| := by
  linarith only [ha,hb,abs_sub_abs_le_abs_sub a c,abs_sub_abs_le_abs_sub c b,
    abs_sub_comm c b]

theorem compare (act : ∃ i, q i ≠ 0) (sq : ∃ i, (Q-q) i ≠ 0) (sr : ∃ i, (R-q) i ≠ 0)
    (a : x ∈ zone p q Q k m) (b : x ∈ zone p q R k m)
    (hy : y ∈ disk p x m) (hz : z ∈ disk p x m) (same : y k = z k)
    (ry : Equilibrium p (load q Q t) y) (rz : Equilibrium p (load q R u) z) :
    Close (|t| * weight p q Q k y) (|u| * weight p q R k y) := by
  have clear (v) (hv : v ∈ disk p x m) := (step a.1.1 hv q q).clear
  obtain ⟨A,row,sec⟩ := secant (convex_closedBall ..) clear hy hz q
  have eq := congrArg abs (balance sec same ry rz)
  rw [abs_mul,abs_mul] at eq
  have here := rows x q hy
  have first := relative act sq a here hy
  have second := relative act sr b here hy
  have c := relative act sq a row hy
  have d := relative act sr b row hz
  have chain {a b f g v w : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (nw : 0 ≤ w)
      (e : a*f = b*g) (le : 1048575*v ≤ 1048577*f) (ge : 1048575*g ≤ 1048577*w) :
      250000*(a*v) ≤ 250001*(b*w) := by
    linarith only [mul_le_mul_of_nonneg_left le na,mul_le_mul_of_nonneg_left ge nb,
      mul_nonneg nb nw,e]
  exact ⟨chain (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) eq
      (near first c) (near d second),
    chain (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) eq.symm
      (near second d) (near c first)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRatio
