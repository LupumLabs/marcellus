import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTrace

/-! # Source bounds with the nearer endpoint of a transfer

A single sender's magnitude costs at most twice the charge
times the inverse square of the nearer distance. A largest
receiver bounds the same quantity by a slope times distance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSource

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

def share (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  |q i| / dist x (p i)^3

theorem cap (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    share p q x i ≤ slope p q x :=
  single_le_sum (f := share p q x) (fun _ _ => by unfold share; positivity) (mem_univ i)

theorem charge (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin n) :
    |q i| ≤ slope p q x * dist x (p i)^3 :=
  (div_le_iff₀ (pow_pos (dist_pos.mpr (off i)) _)).mp (cap p q x i)

theorem slope_eq (ne : i ≠ j) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    slope p (merge q i j - q) x = |q i|/dist x (p i)^3 + |q i|/dist x (p j)^3 := by
  rw [Conditioned.slope,← sum_subset (subset_univ {i,j})]
  · rw [sum_pair ne,Pi.sub_apply,Pi.sub_apply,JointWeakDeleteMerge.zero q ne,
      JointWeakDeleteMerge.at_target q ne,zero_sub,abs_neg,add_sub_cancel_left]
  intro u _ hu
  simp only [mem_insert,mem_singleton,not_or] at hu
  simp [unchanged q hu.1 hu.2]

theorem force (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i j : Fin n) :
    ‖field p (merge q i j-q) x‖ ≤ |q i|/dist x (p i)^2 + |q i|/dist x (p j)^2 := by
  have eq := JointWeakDeleteMerge.value p q i j x
  have aff := JointMixedImpulse.affine p q (merge q i j-q) x 1
  rw [one_smul,add_sub_cancel,one_smul] at aff
  rw [aff,add_sub_cancel_left,RaySignedPair.change] at eq
  rw [eq,add_comm]
  apply (norm_sub_le ..).trans_eq
  simp only [RayEuler.force,WeakSite.norm_source _ (sub_ne_zero.mpr (off j)),
    WeakSite.norm_source _ (sub_ne_zero.mpr (off i)),← dist_eq_norm]

variable [NeZero n] {a : ↥(senders j)}

theorem both (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a : ↥(senders j)) :
    size p q j x a.val ≤ |q a.val|/dist x (p a.val)^2 + |q a.val|/dist x (p j)^2 := by
  have le (i) : gap p x * (|q a.val|/dist x (p i)^3) ≤ |q a.val|/dist x (p i)^2 := by
    refine (mul_le_mul_of_nonneg_right (nearest p x i) (by positivity)).trans_eq ?_
    have hd := dist_pos.mpr (off i)
    field_simp
  rw [JointSignalPool.size,magnitude,slope_eq (mem_erase.mp a.property).1,mul_add]
  exact max_le (add_le_add (le _) (le _)) (force off q _ _)

theorem distance (off : ∀ i, x ≠ p i) (big : Hub q j) (a : ↥(senders j)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ dist x (p a.val) ∧ |q a.val| ≤ slope p q x*d^3 ∧
      size p q j x a.val ≤ 2*|q a.val|/d^2 := by
  let d := min (dist x (p a.val)) (dist x (p j))
  have hp : 0 < d := lt_min (dist_pos.mpr (off _)) (dist_pos.mpr (off _))
  refine ⟨d,hp,min_le_left ..,?_,(both off q a).trans ?_⟩
  · unfold d
    rcases min_choice (dist x (p a.val)) (dist x (p j)) with h|h
    · rw [h]; exact charge off q _
    rw [h]
    exact (big _).trans (charge off q _)
  have up (u : ℝ) (h : d ≤ u) : |q a.val|/u^2 ≤ |q a.val|/d^2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hp.le h _)
  rw [two_mul,add_div]
  exact add_le_add (up _ (min_le_left ..)) (up _ (min_le_right ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSource
