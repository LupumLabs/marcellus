import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalMotion

/-! # The largest original force controls every real transfer

No power of the largest distance divided by the smallest
is lost. Include the receiver as a source in the maximum.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalField

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

def pull (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  |q i| / dist x (p i)^2

def Cap (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (P : ℝ) :=
  ∀ i, pull p q x i ≤ P

def scale (n : ℕ) (P : ℝ) := 2*n*tol (n+1)*P

theorem pos_pull (off : ∀ i, x ≠ p i) (live : q i ≠ 0) : 0 < pull p q x i :=
  div_pos (abs_pos.mpr live) (sq_pos_of_pos (dist_pos.mpr (off i)))

theorem nn_pull (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    0 ≤ pull p q x i := by unfold pull; positivity

theorem nn_scale (n : ℕ) (nn : 0 ≤ P) : 0 ≤ scale n P := by
  have ht := pos (n+1)
  unfold scale
  positivity

theorem maximum (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) [NeZero n] :
    ∃ i, Cap p q x (pull p q x i) := by
  obtain ⟨i,_,top⟩ := exists_max_image univ (pull p q x) univ_nonempty
  exact ⟨i,fun a => top a (mem_univ _)⟩

variable [NeZero n] (off : ∀ i, x ≠ p i) (big : Hub q j) (cap : Cap p q x P)
include off big cap

theorem limit (a : ↥(senders j)) : JointSignalPool.size p q j x a.val ≤ 2*P := by
  rw [two_mul]
  refine (JointSignalSource.both off q a).trans (add_le_add (cap a.val) ?_)
  exact (div_le_div_of_nonneg_right (big a.val) (sq_nonneg _)).trans (cap j)

theorem total : JointBatchScale.mass p q j x univ ≤ n*(2*P) := by
  refine (sum_le_sum fun a _ => limit off big cap a).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hp := (nn_pull p q x j).trans (cap j)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast JointBatchRoster.card j) (by positivity)

theorem error (m : ℕ) :
    JointSignalLimit.error p q j x m ≤ tol m*slope p q x^2*scale n P := by
  rw [JointSignalLimit.error,margin,← mul_assoc 2,← mul_assoc 2,JointSignalBudget.multiply]
  exact (mul_le_mul_of_nonneg_left (total off big cap)
    (mul_nonneg (mul_nonneg (pos _).le (pos _).le) (sq_nonneg _))).trans_eq
    (by unfold scale; ring)

theorem signal (no : ¬ SignalAt p q j x k m) (i : Fin n) :
    |signed p q j k x i| ≤ tol m*slope p q x^2*scale n P :=
  (JointSignalLimit.all no i).trans (error off big cap m)

omit off in
theorem net (root : Equilibrium p q x) (no : ¬ SignalAt p q j x k m) :
    |∑ i, q i| * |radial p q j k x| ≤ n*(tol m*slope p q x^2*scale n P) := by
  have e := JointDoseBalance.total p q j k x
  rw [JointDoseSecant.column,root.2,map_zero,sub_zero,JointDoseBalance.hub] at e
  rw [← abs_mul,← e]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ =>
    signal root.1 big cap no a.val).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast JointBatchRoster.card j)
    (mul_nonneg (mul_nonneg (pos m).le (sq_nonneg _))
      (nn_scale n ((nn_pull p q x j).trans (cap j))))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalField
