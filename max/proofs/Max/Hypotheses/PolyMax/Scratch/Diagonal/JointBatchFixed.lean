import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchExitRows

/-! # A unique pair of omitted labels and one fixed plane

At a surviving start every passing pool must omit both of
the two large transverse contributors, even if a different
anchor or probe is used. The same two labels and the same
signed restriction work across all the selected original rows.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFixed

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointMixedLinear
open JointWeakDeleteMerge (merge)
open JointMixedNetwork JointMixedStar JointMixedMate JointMixedGroupPrice
open JointOrderReuse JointOrderScale JointOrderStar JointMixedRegularTest JointMixedSliceMap
open JointDoseSign (signed)
open JointBatchCore JointBatchTrace JointBatchTrio JointMixedColumns
open JointBatchMerge JointBatchResponse JointBatchProbe JointBatchAnchor
open JointBatchAxis JointBatchOpposed JointBatchPlane Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j i u : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {k : Axis} {w : Point}
  {V : Finset ↥(senders j)} {a b l : ↥(senders j)} {d : Donors n} {D : Labels n} {U : Finset Space}
  {h H : ℕ} {z : Space}

theorem large (a : ↥(senders j)) (q : Fin n → ℝ) {e : Space} (he : ‖e‖ = 1)
    (zero : transverse e (x-p j) = 0) :
    ‖side p q x e a.val‖ ≤ 2*JointDosePower.magnitude p (delta q j a) x := by
  rw [← norm_neg,← JointBatchRadial.direction q a zero]
  exact (projection he _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F)
include r big rich good

theorem omitted (out : x ∉ rare p q j T) (ne : a ≠ b)
    (pass : Pass p q j T F x (others a b)) (test : Pass p q j T F x V) :
    a ∉ V ∧ b ∉ V := by
  obtain ⟨root,sp,_,_,low⟩ := control r big rich good out test
  obtain ⟨_,e,he,zero,le,_⟩ := two r big rich good out ne pass
  have hp := mul_pos (gap_pos root.1) sp
  have shift : 2*tol (width n) ≤ tol (3*(2*n^17)+42) := by
    have h := JointOrderPivot.mono (show 3*(2*n^17)+43 ≤ width n by unfold width; omega)
    rw [JointOrderPivot.half] at h
    linarith only [h]
  have small (l : ↥(senders j)) (hl : l ∈ V) :
      ‖side p q x e l.val‖ < tol (3*(2*n^17)+42)*(gap p x*slope p q x) := by
    have each := single_le_sum (f := fun i => JointDosePower.magnitude p (delta q j i) x)
      (fun _ _ => (norm_nonneg _).trans (le_max_right ..)) hl
    apply lt_of_le_of_lt (large l q he zero)
    have h := each.trans_lt low
    linarith only [h,mul_le_mul_of_nonneg_right shift hp.le]
  exact ⟨fun ha => (small a ha).not_ge (le.le.trans (min_le_left ..)),
    fun hb => (small b hb).not_ge (le.le.trans (min_le_right ..))⟩

theorem unique (out : x ∉ rare p q j T) (ne : a ≠ b)
    (pass : Pass p q j T F x (others a b)) {c f : ↥(senders j)}
    (test : Pass p q j T F x (others c f)) :
    (a = c ∧ b = f) ∨ (a = f ∧ b = c) := by
  have h := omitted r big rich good out ne pass test
  simp only [others,mem_compl,not_not,mem_insert,mem_singleton] at h
  grind

theorem fixed (t : Trace p q j T F R h H d x k D U)
    (slot : Column) (s t' : Fin 4) (ne : s ≠ t')
    (hit : picked p q j T F (entry p q j d slot x) (d s) (d t')) :
    ∀ z ∈ U, Narrow p q j (d s) (d t') (entry p q j d slot z) := by
  intro z hz
  have out : entry p q j d slot z ∉ rare p q j T := by
    cases slot with
    | none => exact (t.unpaid z hz).1.2
    | some l => exact ((t.unpaid z hz).2 l).2.2
  have eq : decide (picked p q j T F (entry p q j d slot z) (d s) (d t')) =
      decide (picked p q j T F (entry p q j d slot x) (d s) (d t')) :=
    congrArg (fun w : Marks => w.2.2.2.2 slot s t') (t.same z hz)
  obtain ⟨a,b,ha,hb,pass⟩ := (decide_eq_decide.mp eq).mpr hit
  have ab : a ≠ b := fun e => ne ((t.rows.active z hz).1 (ha.symm.trans
    ((congrArg Subtype.val e).trans hb)))
  rw [← ha,← hb]
  exact two r big rich good out ab pass

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFixed
