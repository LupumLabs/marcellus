import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalMotion

/-! # Control the unit dipoles at the original selected site

The signed slope pays for the motion. When the margin is
large enough to matter, both endpoints are far enough for
the two-source estimate, even when they nearly coincide.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDirection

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

include big h in
theorem nearest_radius (a : ↥(senders j)) : size p q j x a.val ≤ 2*slope p q x *
    min (dist x (p a.val)) (dist x (p j)) := by
  rcases le_total (dist x (p a.val)) (dist x (p j)) with e|e
  · rw [min_eq_left e]
    exact JointSignalDistance.radius h.root.1 big a
  rw [min_eq_right e]
  have hd := dist_pos.mpr (h.root.1 j)
  have cap := (big a.val).trans (JointSignalSource.charge h.root.1 q j)
  have le := div_le_div_of_nonneg_left (abs_nonneg (q a.val)) (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le e 2)
  have hi : |q a.val| / dist x (p j)^2 ≤ slope p q x*dist x (p j) :=
    (div_le_iff₀ (sq_pos_of_pos hd)).mpr (by linarith only [cap])
  linarith only [JointSignalSource.both h.root.1 q a,le,hi]

include big h uses ha

theorem price : 2*slope p q x*dist x (p i) < size p q j x a.val := by
  have hp := JointSignalRemote.positive n
  have last := mul_lt_mul_of_pos_right h.above (dist_pos.mpr (h.root.1 i))
  rw [JointSignalRemote.equal] at last
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← mul_assoc]
  exact last.trans_le (JointSignalRemote.remote h uses big ha)

theorem active : 0 < size p q j x a.val :=
  (mul_pos (mul_pos (by norm_num) h.sp) (dist_pos.mpr (h.root.1 i))).trans (price big h uses ha)

theorem actual_size :
    size p q j x a.val = |q a.val| * ‖pair p j x a.val‖ := by
  have le := JointMixedReturn.strength
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩) p x
  have lo := mul_le_mul (nearest p x i) le (JointMixedLinear.slope_nonneg ..) dist_nonneg
  have cmp : gap p x * slope p (merge q a.val j - q) x < size p q j x a.val := by
    refine lo.trans_lt (lt_of_le_of_lt ?_ (price big h uses ha))
    linarith only [mul_nonneg h.sp.le (dist_nonneg (x := x) (y := p i))]
  rw [JointSignalPool.size,magnitude,lt_max_iff] at cmp
  rw [JointSignalPool.size,magnitude,max_eq_right ((or_iff_right (lt_irrefl _)).mp cmp).le,
    JointSignalMotion.factor,norm_smul,Real.norm_eq_abs]

theorem delta :
    slopeAbs p q x * ‖unit p j x a.val - unit p j (p i) a.val‖ ≤ 260 * fee p q x := by
  have hp := JointSignalRemote.positive n
  have sp := h.sp
  have fp : 0 < fee p q x := by rw [JointSignalRemote.equal]; positivity
  rcases le_total (slopeAbs p q x) (2 * fee p q x) with small | large
  · have up : ‖unit p j x a.val - unit p j (p i) a.val‖ ≤ 2 :=
      (norm_sub_le ..).trans ((add_le_add (bound _) (bound _)).trans_eq (by norm_num))
    exact (mul_le_mul small up (norm_nonneg _) (by positivity)).trans (by linarith)
  have close : 2 * dist x (p i) ≤ min (dist x (p a.val)) (dist x (p j)) := by
    have hl := nearest_radius big h a
    have hi' := (JointSignalRemote.remote h uses big ha).trans
      (mul_le_mul_of_nonneg_left hl hp.le)
    have e := mul_le_mul_of_nonneg_right large (dist_nonneg (x := x) (y := p i))
    rw [JointSignalRemote.equal] at e
    apply le_of_mul_le_mul_left _ (mul_pos hp (mul_pos (by norm_num : (0:ℝ)<2) sp))
    linarith only [e,hi']
  obtain ⟨near,near'⟩ := le_min_iff.mp close
  have change := actual (z := p i) h.root.1
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩)
    (by linarith only [near]) (by linarith only [near'])
  have err := mul_le_mul_of_nonneg_left (move (pair p j x a.val) (pair p j (p i) a.val))
    (abs_nonneg (q a.val))
  rw [← mul_assoc,← actual_size big h uses ha] at err
  have collect := mul_le_mul_of_nonneg_right (JointSignalRemote.remote h uses big ha)
    (norm_nonneg (unit p j x a.val - unit p j (p i) a.val))
  apply le_of_mul_le_mul_right _ (dist_pos.mpr (h.root.1 i))
  rw [JointSignalRemote.equal]
  unfold unit at collect ⊢
  linarith only [collect,mul_le_mul_of_nonneg_left err hp.le,
    mul_le_mul_of_nonneg_left change hp.le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDirection
