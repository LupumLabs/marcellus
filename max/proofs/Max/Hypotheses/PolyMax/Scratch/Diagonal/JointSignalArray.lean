import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalScale

/-! # Physical no-signal returns require two nearby large forces

An array-only test, using any one heavy tetrahedron, rules
out the branch at every returning donor. Without separation
the necessary pair test still holds, on every trace copy.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalArray

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointMixedNetwork JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointMixedMate JointBatchTrace
open JointSignalScale (Frame Cost)
open JointSignalField JointSignalSlab JointSignalTetra Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P t : ℝ} {E : Labels n}

variable [NeZero n]
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {Y : Labels n}

def Concentrated (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∃ i l, i ≠ l ∧ Cap p q x (pull p q x i) ∧ pull p q x i ≤ n * pull p q x l ∧
    pull p q x i * dist (p i) (p l)^2 ≤ 2*n*(|q i|+|q l|) ∧
    ∀ c E D A, Frame p q c E D A → Cost p q c E D A (pull p q x i)

def Resolved (p : Fin n → Space) (q : Fin n → ℝ) :=
  ∃ c E D A B, Frame p q c E D A ∧ JointSignalPressure.Separated p q B ∧
    18000*(1+n)*n^2*tol (n+1)*D^2*(∑ i, |q i|)^3*B < A^4 * volume p c E D

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem necessary (active : i ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x i k = .noSignal) :
    Concentrated p q x ∧ ¬Resolved p q := by
  have o := observe r big (JointOrderSides.quiet r big rich active).1 status
  obtain ⟨u,top⟩ := JointSignalField.maximum p q x
  obtain ⟨l,ne,le,bound⟩ := JointSignalPressure.pair o.root (r.prepared.active u)
  refine ⟨⟨u,l,ne,top,le,bound,fun _ _ _ _ f => JointSignalScale.necessary o f top⟩,?_⟩
  rintro ⟨_,_,_,_,_,f,well,high⟩
  exact high.not_ge (JointSignalScale.separated o f r well)

theorem peak (active : i ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x i k = .noSignal)
    (f : Frame p q c E D A) :
    ∃ u l, u ≠ l ∧ Cap p q x (pull p q x u) ∧ pull p q x u ≤ n * pull p q x l ∧
      pull p q x u * dist (p u) (p l)^2 ≤ 2*n*(|q u|+|q l|) ∧
      A^4 * volume p c E D ≤ 9000*(1+n)*n*tol (n+1)*D^2*(∑ a, |q a|)^3*pull p q x u := by
  obtain ⟨u,l,ne,top,le,bound,price⟩ := (necessary r big rich active status).1
  exact ⟨u,l,ne,top,le,bound,price c E D A f⟩

theorem rows (t : Trace p q j T F R h H d x k Y U) (s : Fin 4)
    (status : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ¬Resolved p q ∧ ∀ z ∈ U, Triple p q j z k (2*n^17) Y ∧ Concentrated p q z := by
  have main := necessary r big rich ((t.rows.active x t.rows.anchor).2 s) status
  refine ⟨main.2,fun z hz => ⟨(JointSignalRows.rows r big rich t s status z hz).1,?_⟩⟩
  exact (necessary r big rich ((t.rows.active z hz).2 s)
    ((JointBatchVerdict.status t s hz).trans status)).1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalArray
