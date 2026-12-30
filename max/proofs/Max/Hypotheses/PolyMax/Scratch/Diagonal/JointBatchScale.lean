import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchClass

/-! # A cheap pivot tests the strength of the entire pool

The cofactor acting on the pivot is bounded by 96 times
the original squared slope times the pivot field norm. A
pivotal column therefore cannot be arbitrarily weak relative
to the sum on the pool, even with signed cancellations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchScale

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchNine (rest pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def mass (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space)
    (V : Finset ↥(senders j)) := ∑ l ∈ V, magnitude p (delta q j l) x

private theorem product (k : Axis) (c h : ℝ) :
    let hi (t : Axis) := if t = k then c else 4*h
    6*hi 0*hi 1*hi 2 = 96*h^2*c := by
  fin_cases k <;> norm_num [Axis,Fin.ext_iff] <;> ring_nf
  all_goals simp

omit [NeZero n] in
theorem bound (off : ∀ l, x ≠ p l) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) :
    |signed p q j k x i| ≤ 96 * slope p q x ^ 2 * ‖field p (merge q i j-q) x‖ := by
  let A := J p q x
  let f := field p (merge q i j-q) x
  let hi (t : Axis) := if t = k then ‖f‖ else 4 * slope p q x
  rw [signed,JointDoseSecant.column,JointOrderSpread.read_eq]
  have h (u t) : |replace k A f u t| ≤ hi t := by
    rw [replace,Matrix.updateCol_apply]
    dsimp only [hi]
    split
    · exact coord_le u f
    exact JointMixedLinear.size off q u t
  refine (JointOrderPivot.columns hi h).trans_eq ?_
  exact product k ‖f‖ (slope p q x)

theorem pivot (r : Ready p q) (off : ∀ l, x ≠ p l) (piv : Pivotal p q j k m x V a) :
    tol m * mass p q j x V < 48 * ‖field p (delta q j a) x‖ := by
  have sp := slope_pos ⟨j,r.prepared.active j⟩ off
  have le := lt_of_lt_of_le piv (bound off q a.val j k)
  apply lt_of_mul_lt_mul_left (a := 2 * slope p q x ^ 2) _ (by positivity)
  unfold margin at le
  unfold mass
  unfold delta at le ⊢
  linarith only [le]

theorem carry (r : Ready p q) (off : ∀ l, x ≠ p l) (piv : Pivotal p q j k m x V a)
    (heavy : tol L * (gap p x * slope p q x) ≤ mass p q j x V) :
    Strong p q (merge q a.val j) (m+L+6) x := by
  have le := (mul_le_mul_of_nonneg_left heavy (pos m).le).trans (pivot r off piv).le
  apply JointDoseStrong.of_field
  rw [show tol (m+L+6) = tol m * tol L / 64 by
    unfold tol
    rw [pow_add,pow_add,mul_inv,mul_inv]
    norm_num
    ring]
  unfold delta at le
  linarith only [le,norm_nonneg (field p (merge q a.val j-q) x)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchScale
