import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalHub

/-! # Two omissions force each leading donor to carry a large transfer

For each leader separately retain the selected site and
exclude the at most two donors strictly above the leader.
The selected site's own magnitude cannot meet the test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRemote

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalSelect JointSignalFocus JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}

def scale (n : ℕ) := 12*(n:ℝ)^2*tol (n+1)

theorem positive (n : ℕ) [NeZero n] : 0 < scale n := by
  have := pos (n+1)
  have := NeZero.pos n
  unfold scale
  positivity

omit [NeZero n] in
theorem equal (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    fee p q x = scale n * (2*slope p q x) := by
  unfold JointSignalSelect.fee scale
  ring

theorem low (no : ¬ SignalAt p q j x k m) (ha : a ∈ leading p q j x) (u : ↥(senders j)) :
    |signed p q j k x u.val| ≤ tol m*slope p q x^2 * tol (n+1) *
      (n * max (size p q j x u.val) (size p q j x a.val)) := by
  let V := insert u ((above p q j x 1 a.val)ᶜ)
  have plenty : n ≤ V.card+3 := by
    have le := (mem_filter.mp ha).2
    have hc : ((above p q j x 1 a.val)ᶜ).card ≤ V.card := card_le_card (subset_insert _ _)
    rw [card_compl,Fintype.card_coe,JointMixedStar.count] at hc
    omega
  have le (t) (ht : t ∈ V) : size p q j x t.val ≤ max (size p q j x u.val)
      (size p q j x a.val) := by
    rcases mem_insert.mp ht with rfl|ht
    · exact le_max_left ..
    refine le_max_of_le_right (le_of_not_gt fun gt => ?_)
    exact mem_compl.mp ht (mem_filter.mpr ⟨mem_univ _,by rwa [one_mul]⟩)
  have cap : JointBatchScale.mass p q j x V ≤
      n * max (size p q j x u.val) (size p q j x a.val) := by
    refine (sum_le_sum le).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hn := (card_le_univ V).trans (JointBatchRoster.card j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (le_max_of_le_left (JointSignalDistance.nonneg ..))
  apply (blank no plenty (show u ∈ V from mem_insert_self ..)).trans
  change 2 * (tol (m+n+2)*slope p q x^2 * JointBatchScale.mass p q j x V) ≤ _
  rw [← mul_assoc 2,← mul_assoc 2,JointSignalBudget.multiply,
    mul_right_comm (tol m) (tol (n+1))]
  exact mul_le_mul_of_nonneg_left cap (mul_nonneg
    (mul_nonneg (pos _).le (sq_nonneg _)) (pos _).le)

variable (h : Selected p q j x k m v i)
    (uses : slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
      12*n * |signed p q j k x i|)
include h uses

theorem sender : i ≠ j := by
  rintro rfl
  rw [JointDoseBalance.site,sub_self,mul_zero,abs_zero,mul_zero] at uses
  have hi := h.pos
  have hp := dist_pos.mpr (h.root.1 i)
  have hs := (lt_of_le_of_lt
    (mul_nonneg (positive n).le (mul_nonneg (by norm_num) h.sp.le))
    ((equal p q x).symm.trans_lt h.above))
  exact uses.not_gt (by positivity)

theorem sum (ha : a ∈ leading p q j x) :
    slopeAbs p q x * dist x (p i) ≤ scale n * max (size p q j x i) (size p q j x a.val) := by
  let u : ↥(senders j) := ⟨i,mem_erase.mpr ⟨sender h uses,mem_univ _⟩⟩
  have high := low h.quiet ha u
  have le := mul_le_mul_of_nonneg_left high (show 0 ≤ (12:ℝ)*n by positivity)
  have mass : 0 ≤ max (size p q j x i) (size p q j x a.val) :=
    le_max_of_le_left (JointSignalDistance.nonneg ..)
  have room := mul_le_mul_of_nonneg_right h.seen
    (mul_nonneg (positive n).le mass)
  apply le_of_mul_le_mul_left _ h.pos
  unfold scale at room ⊢
  dsimp only [u] at le
  linarith only [uses,le,room]

theorem remote (big : Hub q j) (ha : a ∈ leading p q j x) :
    slopeAbs p q x * dist x (p i) ≤ scale n * size p q j x a.val := by
  rcases le_total (size p q j x i) (size p q j x a.val) with hi|hi
  · simpa only [max_eq_right hi] using sum h uses ha
  have e := sum h uses ha
  rw [max_eq_left hi] at e
  have upper : size p q j x i ≤ 2*slope p q x*dist x (p i) := by
    exact JointSignalDistance.radius h.root.1 big
      ⟨i,mem_erase.mpr ⟨sender h uses,mem_univ _⟩⟩
  have bad := e.trans (mul_le_mul_of_nonneg_left upper (positive n).le)
  rw [← mul_assoc,← equal] at bad
  exact (h.above.not_ge (le_of_mul_le_mul_right bad (dist_pos.mpr (h.root.1 i)))).elim

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRemote
