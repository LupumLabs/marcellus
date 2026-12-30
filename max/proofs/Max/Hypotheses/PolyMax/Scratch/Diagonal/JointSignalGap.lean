import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRemote

/-! # A no-signal exclusion without the global distance ratio

Unless the signed slope is small, one label supplies a fixed
share of it. Either the array is nearly neutral with significant
receiver slope, or every leading sender is farther and larger
than that label by explicit factors. The three fixed names in
a trace need not be the leading senders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGap

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointMixedNetwork JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointMixedMate JointBatchTrace
open JointSignalSelect JointSignalFocus JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {D : Labels n}

def Far (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :=
  ∀ a ∈ leading p q j x,
    slopeAbs p q x * dist x (p i) ≤ fee p q x * dist x (p a.val) ∧
    slopeAbs p q x^3 * |q i| ≤ fee p q x^3 * |q a.val|

def Bound (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  slopeAbs p q x ≤ fee p q x ∨ ∃ i, slopeAbs p q x ≤ 6*n*share p q x i ∧
    (JointSignalHub.NearNeutral p q j x ∨ Far p q j x i)

theorem far (big : Hub q j) (h : Selected p q j x k m v i)
    (uses : slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
      12*n * |signed p q j k x i|) : Far p q j x i := by
  intro a ha
  have hi := JointSignalRemote.remote h uses big ha
  have hp := JointSignalRemote.positive n
  have nn : 0 ≤ slopeAbs p q x := abs_nonneg _
  rw [JointSignalRemote.equal]
  refine ⟨hi.trans ((mul_le_mul_of_nonneg_left
    (JointSignalDistance.radius h.root.1 big a) hp.le).trans_eq (by ring)),?_⟩
  calc
    _ ≤ slopeAbs p q x^3 * (slope p q x * dist x (p i)^3) :=
      mul_le_mul_of_nonneg_left (charge h.root.1 q i) (by positivity)
    _ = slope p q x * (slopeAbs p q x * dist x (p i))^3 := by ring
    _ ≤ slope p q x * (JointSignalRemote.scale n * size p q j x a.val)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) h.sp.le
    _ = slope p q x * JointSignalRemote.scale n^3 * size p q j x a.val^3 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (JointSignalDistance.cube h.root.1 big a)
      (mul_nonneg h.sp.le (pow_pos hp _).le)).trans_eq (by ring)

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem necessary (active : l ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x l k = .noSignal) :
    Bound p q j x := by
  refine or_iff_not_imp_left.mpr fun gt => ?_
  have tests : JointOrderScale.Visible p q (merge q l j) k (2*n^17) x ∧
      ¬SignalAt p q j x k (2*n^17) := by
    unfold JointBatchReason.test at status
    split_ifs at status
    exact ⟨by assumption,by assumption⟩
  obtain ⟨root,quiet⟩ := JointOrderSides.quiet r big rich active
  have sp := slope_pos ⟨j,r.prepared.active j⟩ root.1
  have le : 2*n^17+n+1 ≤ 10*n^18+86 := by
    have := Nat.pow_le_pow_right (NeZero.pos n) (by decide : 17 ≤ 18)
    have := Nat.le_self_pow (by decide : 17 ≠ 0) n
    omega
  obtain ⟨v,i,h⟩ := select root sp (quiet.le.trans
    (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le) (pow_pos sp _).le))
    tests.1 tests.2 (lt_of_not_ge gt)
  exact ⟨i,h.large,h.split.imp (JointSignalHub.necessary h big) (far big h)⟩

theorem rows (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ∀ z ∈ U, Triple p q j z k (2*n^17) D ∧ Bound p q j z ∧
      JointSignalRows.Bound p q j z ∧ JointSignalTrace.Test p q j z := by
  intro z hz
  have hit := (t.rows.active z hz).2 s
  have st := (JointBatchVerdict.status t s hz).trans status
  obtain ⟨tr,bd,test,_⟩ := JointSignalTrace.rows r big rich t s status z hz
  exact ⟨tr,necessary r big rich hit st,bd,test⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGap
