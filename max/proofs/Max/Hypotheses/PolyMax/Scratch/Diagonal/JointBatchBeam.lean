import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAxis
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSides

/-! # A visible start must have transverse force in every direction

A nearly rank-deficient Coulomb matrix cannot be close to the
collinear model unless its whole matrix is small. In that case
every normalized transfer response lies below the visibility test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBeam

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel JointMixedLinear
open JointMixedSliceMap JointOrderScale JointOrderSpread JointMixedRegularTest
open JointBatchAxis
open JointWeakDeleteMerge (merge)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {e x : Space} {k : Axis} {A : Mat} {s : ℝ}

omit [NeZero n] in
private theorem product (k : Axis) (h : ℝ) :
    let hi (t : Axis) := if t = k then (1:ℝ) else h
    6*hi 0*hi 1*hi 2 = 6*h^2 := by
  fin_cases k <;> norm_num [Axis,Fin.ext_iff] <;> ring_nf

omit [NeZero n] in
theorem dim (sp : 0 < s) (k : Axis) {w : Space} (hw : ‖w‖ ≤ 1)
    (tiny : ∀ u v, |A u v| ≤ tol (m+2)*s) : |read A k w| < tol m*s^2 := by
  let hi (t : Axis) := if t = k then (1:ℝ) else tol (m+2)*s
  have h (u t) : |replace k A w u t| ≤ hi t := by
    rw [replace,Matrix.updateCol_apply]
    dsimp only [hi]
    split
    · exact (coord_le u w).trans hw
    exact tiny _ _
  rw [read_eq]
  apply ((JointOrderPivot.columns hi h).trans_eq (product k _)).trans_lt
  rw [JointOrderPivot.half,JointOrderPivot.half]
  have one : tol m ≤ 1 := by simpa [tol] using JointOrderPivot.mono (Nat.zero_le m)
  have hp := mul_pos (pos m) (sq_pos_of_pos sp)
  linarith only [hp,mul_le_mul_of_nonneg_right one hp.le]

omit [NeZero n] in
theorem small (he : ‖e‖ = 1) (sp : 0 < s) {a : ℝ} (le : |a| ≤ s)
    (hi : ∀ u v, |A u v| ≤ 4*s)
    (lo : |A.det| ≤ tol (3*m+40) * s^3)
    (near : ∀ u v, |A u v - axis e a u v| ≤ 9*tol (3*m+40)*s) :
    ∀ u v, |A u v| ≤ tol (m+2)*s := by
  have b (u v) := (bound he a u v).trans (mul_le_mul_of_nonneg_left le (by norm_num))
  have lip := EventDet.lipschitz A (axis e a) hi b near
  have ee := (abs_sub A.det (A.det - (axis e a).det)).trans (add_le_add lo lip)
  rw [sub_sub_cancel,det he,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at ee
  have thin : |a| < tol (m+6)*s := by
    have bit : tol (3*m+40) = tol (m+6)^3 / 4194304 := by
      rw [show 3*m+40=(m+6)*3+22 by omega,tol,tol,pow_add,pow_mul,mul_inv,inv_pow]
      norm_num
      ring
    rw [bit] at ee
    have ht := pos (m+6)
    by_contra! high
    have big := pow_le_pow_left₀ (mul_pos ht sp).le high 3
    linarith only [ee,big,pow_pos (mul_pos ht sp) 3]
  intro u v
  have z := abs_sub (A u v - axis e a u v) (-axis e a u v)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at z
  refine (z.trans (add_le_add (near u v) (bound he a u v))).trans ?_
  have h := mul_le_mul_of_nonneg_right (JointOrderPivot.mono
    (show m+6 ≤ 3*m+40 by omega)) sp.le
  have half : tol (m+6) = tol (m+2)/16 := by
    rw [show m+6=m+2+4 by omega,tol,tol,pow_add,mul_inv]
    norm_num
    ring
  rw [half] at h thin
  linarith only [h,thin,mul_pos (pos (m+2)) sp]

theorem spread (off : ∀ l, x ≠ p l) (sp : 0 < slope p q x)
    (lo : |(J p q x).det| ≤ tol (3*m+40)*slope p q x^3)
    (bright : Visible p q (merge q i j) k m x) (he : ‖e‖ = 1) :
    tol (3*m+40) * (gap p x * slope p q x) < ∑ l, ‖side p q x e l‖ := by
  have gp := gap_pos off
  by_contra! low
  have near (u v) :
      |J p q x u v - axis e (total p q x) u v| ≤ 9*tol (3*m+40)*slope p q x := by
    apply le_of_mul_le_mul_left _ gp
    have h := approximation he off q gp.le (nearest p x) u v
    linarith only [h,low]
  have tiny := small he sp (JointBatchAxis.size p q x) (JointMixedLinear.size off q) lo near
  rw [JointOrderSides.response off sp] at bright
  exact (dim sp k (JointOrderCharge.size p q i j x) tiny).not_ge bright

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBeam
