import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSites

/-! # No-signal rows force a site determinant or small signed slope

This is a necessary test on the actual rows. A leading triple
exists at each such root. The triple in the original trace
remains named, with no assumption that it is leading.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGate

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
open JointSignalSites
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {D : Labels n}

def Bound (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  slopeAbs p q x ≤ fee p q x ∨ ∃ i, slopeAbs p q x ≤ 6*n*share p q x i ∧
    (JointSignalHub.NearNeutral p q j x ∨ Remote p q j x i)

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem necessary (active : l ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x l k = .noSignal) :
    Bound p q j x ∧ ∃ E, Leaders p q j x E ∧ Triple p q j x k (2*n^17) E := by
  constructor
  · refine or_iff_not_imp_left.mpr fun gt => ?_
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
    exact ⟨i,h.large,h.split.imp (JointSignalHub.necessary h big)
      (JointSignalSites.necessary big h)⟩
  obtain ⟨E,tr,_,le⟩ := (JointSignalTrace.necessary r big rich active status).2.2
  refine ⟨E,⟨tr.1,?_⟩,tr⟩
  intro s
  obtain ⟨a,_,eq⟩ := tr.2 s
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact le s⟩,eq⟩

theorem rows (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ∀ z ∈ U, Triple p q j z k (2*n^17) D ∧ Bound p q j z ∧
      ∃ E, Leaders p q j z E ∧ Triple p q j z k (2*n^17) E := by
  intro z hz
  have hit := (t.rows.active z hz).2 s
  have st := (JointBatchVerdict.status t s hz).trans status
  exact ⟨(JointSignalRows.rows r big rich t s status z hz).1,necessary r big rich hit st⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGate
