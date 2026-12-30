import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalBudget

/-! # Exclude a named class of actual no-signal returns

The test is independent of the chosen user, axis and names. Its
failure rules out the no-signal case at this start for the whole
prepared star. Each repeated row retains its three named senders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRows

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointDoseBalance JointMixedStar
open JointDoseSign (signed)
open JointSignalLaw JointSignalLimit Finset
open JointWeakDeleteGeneric JointMixedNetwork JointMixedColumns JointMixedGroup
open JointMixedGroupPrice JointMixedMate JointBatchTrace JointBatchTrio
open JointWeakDeleteMerge (merge)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {x v : Space} {k : Axis}

variable [NeZero n]
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)}
  {d : Donors n} {D : Labels n} {z : Space}

def Bound (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  |mass p q x| * JointSignalBudget.load p q j x ≤
    JointSignalBudget.budget p q j x * (JointSignalBudget.load p q j x + 6*‖moment p q x‖)

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem necessary (active : i ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x i k = .noSignal) :
    Bound p q j x := by
  have tests : JointOrderScale.Visible p q (merge q i j) k (2*n^17) x ∧
      ¬SignalAt p q j x k (2*n^17) := by
    unfold JointBatchReason.test at status
    split_ifs at status
    exact ⟨by assumption,by assumption⟩
  obtain ⟨root,quiet⟩ := JointOrderSides.quiet r big rich active
  have sp := slope_pos ⟨i,r.prepared.active i⟩ root.1
  have le : 2*n^17+n+1 ≤ 10*n^18+86 := by
    have := Nat.pow_le_pow_right (NeZero.pos n) (by decide : 17 ≤ 18)
    have := Nat.le_self_pow (by decide : 17 ≠ 0) n
    omega
  exact JointSignalBudget.necessary root sp (quiet.le.trans
    (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le) (pow_pos sp _).le))
    tests.2 (JointOrderCharge.size ..) ((JointOrderSides.response root.1 sp ..).mp tests.1)

theorem rows (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ∀ z ∈ U, Triple p q j z k (2*n^17) D ∧ Bound p q j z := by
  intro z hz
  exact ⟨JointBatchVerdict.noSignal big rich.family.mixed t s status z hz,
    necessary r big rich ((t.rows.active z hz).2 s)
      ((JointBatchVerdict.status t s hz).trans status)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRows
