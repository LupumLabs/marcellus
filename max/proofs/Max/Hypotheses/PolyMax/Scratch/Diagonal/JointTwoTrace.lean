import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoPay
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGate

/-! # A paid subfamily inside a fixed four-donor trace

The root and its three fixed labels in the trace need not be
leaders. Extract a large subset keeping the names and tests,
without counting a new triple as a new return.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoTrace

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointTwoCore JointTwoCount Finset
open JointSignalFocus (slopeAbs)
open JointSignalSelect (fee)
open JointSignalRank (leading)
open JointSignalGap (Far)
open JointSignalSource (share)
open JointTwoShell
open JointTwoRemote Filter
open JointTwoRate
open JointTwoPay JointBatchTrace JointBatchTrio
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 2 ↪ Fin n}
  {D C : ℕ} {d : Donors n} {L : Labels n}

theorem obstruction (t : Trace p q j T F R h H d x k L U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal)
    (hx : y ∈ U \ charged p q j T F D) :
    slopeAbs p q y < 2*tol (bits D n)*slope p q y ∨
      JointSignalHub.NearNeutral p q j y ∨ ¬ Shell p q j y (n/4) := by
  obtain ⟨hy,out⟩ := mem_sdiff.mp hx
  by_contra! no
  exact out (mem_filter.mpr ⟨t.rows.kept hy,⟨d s,(t.rows.active y hy).2 s,k,
    (JointBatchVerdict.status t s hy).trans status⟩,no⟩)

theorem many :
    ∃ D C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T U : Finset Space} {F : Finset (Edge n)} {A R h H : ℕ}
      {d : Donors n} {x : Space} {k : Axis} {L : Labels n},
      Ready p q → Hub q j → Rich p q j T 0 A R F →
      Trace p q j T F R h H d x k L U → ∀ s : Fin 4,
      JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal →
      ∃ V ⊆ U, U.card ≤ V.card+C*n^4 ∧
        ∀ y ∈ V, Triple p q j y k (2*n^17) L ∧ JointSignalGate.Bound p q j y ∧
          ¬ JointTwoRemote.Remote p q j y (bits D n) (n/4) := by
  obtain ⟨D,C,price⟩ := JointTwoPay.count
  refine ⟨D,C,?_⟩
  filter_upwards [price] with n limit
  intro _ p q j T U F A R h H d x k L r big rich t s status
  refine ⟨U \ charged p q j T F D,sdiff_subset,?_,?_⟩
  · have eq := card_sdiff_add_card_inter U (charged p q j T F D)
    have le := (card_le_card (inter_subset_right (s₁ := U)
      (s₂ := charged p q j T F D))).trans (limit r big rich)
    omega
  intro y hy
  have mem := (mem_sdiff.mp hy).1
  obtain ⟨tr,bd,_⟩ := JointSignalGate.rows r big rich t s status y mem
  exact ⟨tr,bd,fun shape => (mem_sdiff.mp hy).2 (mem_filter.mpr
    ⟨t.rows.kept mem,⟨d s,(t.rows.active y mem).2 s,k,
      (JointBatchVerdict.status t s mem).trans status⟩,shape⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoTrace
