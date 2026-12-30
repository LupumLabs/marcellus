import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSame
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDifferent

/-! # The physical failures on one collection of disjoint rows

Read each of the original four donors on the selected axis.
If visible, every copy has a real peak, with no successful
screen of the indicated budget. The same extra names work at
all copies in the expensive and missing-signal branches.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVerdict

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointOrderFour JointOrderRows JointOrderStar
open JointOrderReuse JointOrderCapacity JointDoseUncovered JointDoseNet
open JointWeakDeleteMerge (merge)
open JointDoseOutside JointDoseScreen JointDoseForce
open JointBatchTrace JointBatchRemainder JointBatchNet
open JointBatchMenu JointBatchReason JointBatchTrio Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n} {k : Axis}
  {D : Labels n} {i : Fin n} {z : Space}

theorem first (t : Trace p q j T F R h H d x k D U) (a : Column) (hz : z ∈ U) :
    stage p q j T F (2*n^17) (entry p q j d a z) =
      stage p q j T F (2*n^17) (entry p q j d a x) :=
  congrArg (fun w : Marks => w.2.2.1 a) (t.same z hz)

theorem status (t : Trace p q j T F R h H d x k D U) (s : Fin 4) (hz : z ∈ U) :
    JointBatchReason.test p q j (2*n^17) z (d s) k =
      JointBatchReason.test p q j (2*n^17) x (d s) k :=
  congrArg (fun w : Marks => w.2.2.2.1 none s k) (t.same z hz)

theorem hidden (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k = .invisible) (hz : z ∈ U) :
    ¬JointOrderScale.Visible p q (merge q (d s) j) k (2*n^17) z := by
  have e := (status t s hz).trans hs
  unfold JointBatchReason.test at e
  split_ifs at e
  assumption

theorem light (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k ≠ .invisible) (hz : z ∈ U) :
    JointOrderScale.Visible p q (merge q (d s) j) k (2*n^17) z := by
  by_contra no
  apply hs
  rw [← status t s hz,JointBatchReason.test,if_neg no]

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)

include big sub in
theorem noSignal (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k = .noSignal) :
    ∀ z ∈ U, Triple p q j z k (2*n^17) D :=
  fun z hz => JointBatchTrio.missing big sub ((t.rows.active z hz).2 s)
    ((status t s hz).trans hs) (t.witnesses z hz)

include r big sub

theorem expensive (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k = .expensive) :
    ∀ z ∈ U, Leader p q j z k (2*n^17) (D 0) ∧
      ∀ u y w, Probe p q j T F (2*n^17) u z y k w ∅ →
        2*demand p q k w.2 < capacity p q (D 0) j k w.2 :=
  fun z hz => JointBatchTrio.expensive r big sub ((status t s hz).trans hs)
    (t.witnesses z hz) (t.unpaid z hz).1.1

variable (good : Good p q j T (2*n^17) F)
include good

theorem physical (t : Trace p q j T F R h (H+1) d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k ≠ .invisible) :
    ∀ z ∈ U, ∃ w, Probe p q j T F (2*n^17) (d s) z (mate p q (d s) j z) k w ∅ ∧
      IsMaxOn Prod.fst (JointMixedLocus.component p q (d s) j z) w ∧
      ¬ Screen p q (d s) j k z w.2 H := by
  intro z hz
  have hi := ((t.unpaid z hz).2 s).1
  obtain ⟨w,probe,top⟩ := later r big sub (JointDoseUncovered.mem.mp hi).1 (light t s hs hz)
  exact ⟨w,probe,top,survives r big sub good hi probe⟩

theorem half (t : Trace p q j T F R h H d x k D U) (s : Fin 4)
    (hs : JointBatchReason.test p q j (2*n^17) x (d s) k = .expensive)
    (eq : d s = D 0) :
    ∀ z ∈ U, ∀ w ∈ JointMixedLocus.component p q (d s) j z, w.1 < 1/2 := by
  intro z hz w hw
  rcases le_or_gt w.1 0 with low|pos
  · linarith only [low]
  have hi := (JointDoseUncovered.mem.mp ((t.unpaid z hz).2 s).1).1
  have probe : Probe p q j T F (2*n^17) (d s) z (mate p q (d s) j z) k w ∅ :=
    ⟨hi,light t s (by rw [hs]; decide) hz,hw,pos,by simp⟩
  obtain ⟨hd,rel,_⟩ := measure r big sub good probe
  have le := (expensive r big sub t s hs z hz).2 _ _ _ probe
  rw [← eq] at le
  apply lt_of_mul_lt_mul_right _ (hd.le.trans ((JointDoseScreen.reserve r big sub good probe).le))
  linarith only [le,rel]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVerdict
