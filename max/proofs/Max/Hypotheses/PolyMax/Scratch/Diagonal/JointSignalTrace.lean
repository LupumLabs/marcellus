import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalNames

/-! # Independent geometric restrictions on a missing signal

Every leading triple satisfies the determinant estimate. On
each of the original trace copies, test its actual three names
before inferring the existence of a fourth large sender.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTrace

open Electrostatics Conditioned SignSpread.EventModel
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalNames JointSignalRank JointSignalVolume JointSignalPool Finset
open JointMixedNetwork JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointMixedMate JointBatchTrace
open scoped RealInnerProductSpace Classical Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x v : Space} {k : Axis} {D : Labels n} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)} {V : Finset ↥(senders j)}
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {z : Space}

def Test (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  ∀ D : Labels n, (∀ s, D s ∈ senders j) →
    (∀ s, (above p q j x 1 (D s)).card ≤ 2) → Thin p j x D 1

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem necessary (active : i ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x i k = .noSignal) :
    JointSignalRows.Bound p q j x ∧ Test p q j x ∧
      ∃ E : Labels n, Triple p q j x k (2*n^17) E ∧ Thin p j x E 1 ∧
        ∀ s, (above p q j x 1 (E s)).card ≤ 2 := by
  have off := (JointOrderSides.quiet r big rich active).1.1
  exact ⟨JointSignalRows.necessary r big rich active status,
    fun _ => price r big off status le_rfl,leaders r big off status⟩

theorem rows (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ∀ z ∈ U, Triple p q j z k (2*n^17) D ∧ JointSignalRows.Bound p q j z ∧ Test p q j z ∧
      ∀ B : ℝ, 1 ≤ B → Thin p j z D B ∨
        ∃ a, ∃ l ∈ JointBatchDull.high p q j z k (2*n^17), l.val ∉ Set.range D ∧
          B*size p q j z (D a) < size p q j z l.val := by
  intro z hz
  have hit := (t.rows.active z hz).2 s
  have st := (JointBatchVerdict.status t s hz).trans status
  have off := (JointOrderSides.quiet r big rich hit).1.1
  obtain ⟨tr,bd⟩ := JointSignalRows.rows r big rich t s status z hz
  exact ⟨tr,bd,(necessary r big rich hit st).2.1,
    fun _ hb => or_iff_not_imp_left.mpr (fourth r big off st tr hb)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTrace
