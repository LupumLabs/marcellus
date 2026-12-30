import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGate

/-! # A quantitative array test valid for all no-signal rows

Check the five-site determinant only for triples whose
charges all exceed the candidate source by the required
factor. This criterion does not depend on the roots,
axes, donor pool, or the choice of a prepared family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSpread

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

def Spread (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (b : ℝ) :=
  0 ≤ b ∧ b ≤ 1 ∧ n*b*|q j| ≤ 4681*|∑ i, q i| ∧
    ∀ i E, Five j i E → (∀ s, |q i| < b^3*|q (E s)|) → b ≤ volume p j i E

variable {b : ℝ} (r : Ready p q) (spread : Spread p q j b)
include r spread

theorem price (ok : JointSignalGate.Bound p q j x) (tr : Leaders p q j x D) :
    slopeAbs p q x*b ≤ 4681*fee p q x := by
  obtain ⟨nn,small,net,test⟩ := spread
  have hp := JointSignalRemote.positive n
  have sp := JointMixedLinear.slope_nonneg p q x
  have fp : 0 ≤ fee p q x := by rw [JointSignalRemote.equal]; positivity
  have ss : 0 ≤ slopeAbs p q x := abs_nonneg _
  have lo : fee p q x ≤ 4681*fee p q x := le_mul_of_one_le_left fp (by norm_num)
  rcases ok with e|⟨i,_,hub|remote⟩
  · exact (mul_le_of_le_one_right ss small).trans (e.trans lo)
  · apply le_of_mul_le_mul_right _ (abs_pos.mpr (r.prepared.active j))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast NeZero.pos n)
    linarith only [mul_le_mul_of_nonneg_left net ss,hub.1]
  obtain ⟨five,vol⟩ := remote.2 D tr
  by_cases more : ∀ s, |q i| < b^3*|q (D s)|
  · exact (mul_le_mul_of_nonneg_left (test i D five more) ss).trans vol
  push Not at more
  obtain ⟨s,le⟩ := more
  obtain ⟨a,ha,eq⟩ := tr.2 s
  rw [←eq] at le
  refine le_trans ?_ lo
  apply (pow_le_pow_iff_left₀ (mul_nonneg ss nn) fp (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (r.prepared.active a.val))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left le (pow_nonneg ss _)).trans (remote.1 a ha).2

theorem necessary (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (active : l ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x l k = .noSignal) :
    slopeAbs p q x*b ≤ 4681*fee p q x := by
  obtain ⟨ok,_,tr,_⟩ := JointSignalGate.necessary r big rich active status
  exact price r spread ok tr

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSpread
