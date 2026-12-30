import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSite

/-! # A five-site determinant at a selected physical source

Here the axes, roots and charges do not enter the volume.
The original leading triple can be named independently at
each root. Any fixed triple which is leading must also pass.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSites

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
open JointSignalMotion
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}
variable {D : Labels n}

def Five (j i : Fin n) (E : Labels n) :=
  i ≠ j ∧ Function.Injective E ∧ ∀ s, E s ≠ j ∧ i ≠ E s

def volume (p : Fin n → Space) (j i : Fin n) (E : Labels n) :=
  |(JointSignalVolume.cols (fun s => unit p j (p i) (E s))).det|

def Leaders (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (E : Labels n) :=
  Function.Injective E ∧ ∀ s, ∃ a ∈ leading p q j x, a.val = E s

def Remote (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :=
  JointSignalGap.Far p q j x i ∧ ∀ E, Leaders p q j x E →
    Five j i E ∧ slopeAbs p q x * volume p j i E ≤ 4681 * fee p q x

variable (big : Hub q j) (h : Selected p q j x k m v i)
    (uses : slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
      12*n * |signed p q j k x i|)
include big h uses

theorem estimate (tr : Leaders p q j x D) :
    volume p j i D ≤ 18*(n*tol (n+1) + 260*fee p q x/slopeAbs p q x) := by
  refine JointSignalVolume.narrow (read (J p q x) k) h.pos le_rfl h.peak.1
    (fun _ => bound _) ?_
  intro s
  obtain ⟨a,ha,eq⟩ := tr.2 s
  rw [← eq]
  exact JointSignalSite.transport big h uses ha

theorem necessary : Remote p q j x i := by
  refine ⟨JointSignalGap.far big h uses,fun E tr =>
    ⟨⟨JointSignalRemote.sender h uses,tr.1,?_⟩,?_⟩⟩
  · intro s
    obtain ⟨a,ha,eq⟩ := tr.2 s
    rw [← eq]
    exact ⟨(mem_erase.mp a.property).1,JointSignalSite.different big h uses ha⟩
  have hp := JointSignalRemote.positive n
  have sp := h.sp
  have fp : 0 < fee p q x := by rw [JointSignalRemote.equal]; positivity
  have hs := fp.trans h.above
  have step : 18*(n*tol (n+1))*slopeAbs p q x ≤ fee p q x := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have cap : 18*(n:ℝ) ≤ 24*(n:ℝ)^2 := by nlinarith only [hn]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right cap (pos _).le) (JointBatchAxis.size ..)
      (abs_nonneg _) (by have := pos (n+1); positivity)
  have le := mul_le_mul_of_nonneg_left (estimate big h uses tr) hs.le
  rw [← mul_assoc,mul_add,mul_right_comm (slopeAbs p q x) 18 (260*fee p q x/slopeAbs p q x),
    mul_div_cancel₀ _ hs.ne'] at le
  linarith only [le,step]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSites
