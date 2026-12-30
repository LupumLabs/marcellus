import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTetra

/-! # A lower bound on original force in units of the site diameter

It is enough to find one tetrahedron and charge floor before
examining the rows. All distance and separation estimates are
scale invariant. There is no lower bound on the signed slope.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalScale

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointSignalField JointSignalSlab JointSignalTetra Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

variable [NeZero n]

structure Frame (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Fin n) (E : Labels n) (D A : ℝ) : Prop where
  dp : 0 < D
  wide : ∀ i l, dist (p i) (p l) ≤ D
  ap : 0 < A
  center : A ≤ |q c|
  large : ∀ s, A ≤ |q (E s)|
  net : A ≤ |∑ i, q i|

def Cost (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Fin n) (E : Labels n) (D A P : ℝ) :=
  A^4 * volume p c E D ≤ 9000*(1+n)*n*tol (n+1)*D^2*(∑ i, |q i|)^3*P

variable (o : Observe p q j x k m v) (f : Frame p q c E D A)
include o f

theorem reach (i : Fin n) : dist x (p i) ≤ 5*(∑ l, |q l|)*D/A := by
  rw [le_div_iff₀ f.ap,mul_comm]
  exact (mul_le_mul_of_nonneg_right f.net dist_nonneg).trans
    (JointSignalExtent.radius o.root f.wide _)

theorem necessary (cap : Cap p q x P) : Cost p q c E D A P := by
  have h := JointSignalTetra.net o cap f.ap f.dp ⟨f.center,reach o f c⟩
    (fun s => f.wide (E s) c) (fun s => ⟨f.large s,reach o f (E s)⟩) f.net
  have ap := f.ap
  have dp := f.dp
  unfold Cost
  apply le_of_mul_le_mul_right _ dp
  exact (show A^4 * volume p c E D * D = A^3*(A*D*volume p c E D) by ring).trans_le
    ((mul_le_mul_of_nonneg_left h (pow_pos ap 3).le).trans_eq (by field_simp; ring))

theorem closePair (r : Ready p q) :
    ∃ i l, i ≠ l ∧ Cap p q x (pull p q x i) ∧
      Cost p q c E D A (pull p q x i) ∧ pull p q x i ≤ n * pull p q x l ∧
      pull p q x i * dist (p i) (p l)^2 ≤ 2*n*(|q i|+|q l|) := by
  obtain ⟨i,top⟩ := JointSignalField.maximum p q x
  obtain ⟨l,ne,h,le⟩ := JointSignalPressure.pair o.root (r.prepared.active i)
  exact ⟨i,l,ne,top,necessary o f top,h,le⟩

theorem separated (r : Ready p q) (well : JointSignalPressure.Separated p q B) :
    A^4 * volume p c E D ≤ 18000*(1+n)*n^2*tol (n+1)*D^2*(∑ i, |q i|)^3*B :=
  (necessary o f (JointSignalPressure.cap o.root r well)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalScale
