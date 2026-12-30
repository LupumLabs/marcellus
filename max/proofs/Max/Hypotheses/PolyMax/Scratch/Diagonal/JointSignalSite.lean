import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDirection

/-! # Project the same leading transfers at one fixed site

The leading directions are evaluated at the selected
site, independent of any root or choice of weights.
Only their projection uses the actual cofactor row.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSite

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalSelect JointSignalFocus JointSignalSource JointSignalRank JointSignalPool
open JointSignalMotion
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}

variable (big : Hub q j) (h : Selected p q j x k m v i)
    (uses : slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
      12*n * |signed p q j k x i|) (ha : a ∈ leading p q j x)
include big h uses ha

theorem different : i ≠ a.val := by
  intro e
  have hi := JointSignalDirection.price big h uses ha
  rw [e] at hi
  exact hi.not_ge (JointSignalDistance.radius h.root.1 big _)

theorem projection : |read (J p q x) k (unit p j x a.val)| ≤
    |read (J p q x) k v| * (n*tol (n+1)) := by
  have low := JointSignalRemote.low h.quiet ha a
  rw [max_self] at low
  have eq : ‖pair p j x a.val‖ * read (J p q x) k (unit p j x a.val) =
      read (J p q x) k (pair p j x a.val) := by
    rw [← smul_eq_mul,← map_smul,unit,NormedSpace.norm_smul_normalize]
  have ee := congrArg abs eq
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)] at ee
  have val : size p q j x a.val * |read (J p q x) k (unit p j x a.val)| =
      |signed p q j k x a.val| := by
    rw [JointSignalDirection.actual_size big h uses ha,mul_assoc,ee,
      JointDoseBalance.site,abs_mul,pair,map_sub]
    rfl
  have active := JointSignalDirection.active big h uses ha
  apply le_of_mul_le_mul_left _ active
  rw [val]
  have fee := pos (n+1)
  linarith only [low,mul_le_mul_of_nonneg_right h.seen
    (show 0 ≤ tol (n+1)*(n*size p q j x a.val) by positivity)]

theorem transport : |read (J p q x) k (unit p j (p i) a.val)| ≤
    |read (J p q x) k v| * (n*tol (n+1) + 260*fee p q x/slopeAbs p q x) := by
  have hp := JointSignalRemote.positive n
  have sp := h.sp
  have fp : 0 < fee p q x := by rw [JointSignalRemote.equal]; positivity
  have le : ‖unit p j x a.val - unit p j (p i) a.val‖ ≤ 260*fee p q x/slopeAbs p q x := by
    rw [le_div_iff₀ (fp.trans h.above),mul_comm]
    exact JointSignalDirection.delta big h uses ha
  have e := (h.peak.2 _).trans (mul_le_mul_of_nonneg_left le (abs_nonneg _))
  rw [map_sub,abs_sub_comm] at e
  rw [mul_add,add_comm]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans e)).trans
    (add_le_add le_rfl (projection big h uses ha))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSite
