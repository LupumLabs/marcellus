import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneEdge

/-! # A common physical comparison for an arbitrary transport

Sum the capped edge prices before testing against a row's gain.
The plan and all its new strengths are fixed. Old positions and
their gain exponents may vary independently. A successful test
retains a regular point with strict closest ownership.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPrunePlan

open Electrostatics Conditioned Resolution.SplitScale RaySignedPlan RaySignedPair
open JointWeakDeleteError JointWeakDeleteClaim Finset

set_option autoImplicit false
noncomputable section

variable {n h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Plan n h} {x : Space} {δ : ℝ}

def edge (p : Fin n → Space) (T : Plan n h) (x : Space) (i : Fin h) :=
  RayPruneEdge.fee (T.strength i) x (p (T.left i)) (p (T.right i))

def total (p : Fin n → Space) (T : Plan n h) (x : Space) := ∑ i, edge p T x i

def allowance (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) :=
  ((2:ℝ)^(2*L+28))⁻¹ * gap p x * slope p q x

omit [NeZero n] in
theorem capped (p : Fin n → Space) (T : Plan n h) (x : Space) :
    total p T x ≤ toll p T x :=
  sum_le_sum (fun _ _ => min_le_left ..)

theorem positive (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (L : ℕ) :
    0 < allowance p q x L :=
  mul_pos (mul_pos (by positivity) (gap_pos off)) (slope_pos active off)

theorem error (off : ∀ i, x ≠ p i) (bill : total p T x ≤ δ * gap p x * slope p q x) :
    Error p q (add q T) x δ := by
  intro y close
  have gp := gap_pos off
  have paid (i : Fin h) := RayPruneEdge.pay (T.strength i) gp close
    (le_min (nearest p x (T.left i)) (nearest p x (T.right i)))
  constructor
  · rw [forces]
    apply (norm_sum_le ..).trans
    refine (sum_le_sum (g := fun i => 64 * edge p T x i) (fun i _ => (paid i).1)).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left bill (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring)
  intro v
  rw [matrices (offsite off close)]
  apply le_of_mul_le_mul_right _ gp
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) gp.le).trans
  rw [sum_mul]
  refine (sum_le_sum (g := fun i => 384 * edge p T x i * ‖v‖)
    (fun i _ => (paid i).2 v)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bill
    (by norm_num : (0:ℝ) ≤ 384)) (norm_nonneg v)).trans_eq (by ring)

theorem cert (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (gain : Gain p q x L)
    (bill : total p T x ≤ allowance p q x L) : Claimed p q (add q T) x :=
  certified active root gain (by positivity : 0 < ((2:ℝ)^(2*L+28))⁻¹)
    (by simp [JointWeakDeleteGain.Safe]) (error root.1 bill)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPrunePlan
