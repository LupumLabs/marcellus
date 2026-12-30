import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalFocus

/-! # Find a site contributing a fixed share of the signed slope

If the signed slope is substantial, a site with appreciable
unsigned slope is large after projection. Either the receiver
can supply that projection, or this site's own transfer must.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSelect

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalFocus JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}

def fee (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  24*(n:ℝ)^2*tol (n+1)*slope p q x

structure Selected (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space)
    (k : Axis) (m : ℕ) (v : Space) (i : Fin n) : Prop where
  root : Equilibrium p q x
  sp : 0 < slope p q x
  quiet : ¬ SignalAt p q j x k m
  peak : Peak p q k x v
  seen : tol m*slope p q x^2 ≤ |read (J p q x) k v|
  above : fee p q x < slopeAbs p q x
  chosen : slopeAbs p q x * |read (J p q x) k v| ≤ 6*n*project p q k x i

theorem two (sp : 0 < slope p q x) : 2*tol (n+1)*slope p q x ≤ fee p q x := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have le : (2:ℝ) ≤ 24*(n:ℝ)^2 := by nlinarith only [hn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (pos _).le) sp.le

theorem select (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (small : |(J p q x).det| ≤ tol (m+n+1)*slope p q x^3)
    (vis : JointOrderScale.Visible p q (merge q l j) k m x)
    (no : ¬ SignalAt p q j x k m) (above : fee p q x < slopeAbs p q x) :
    ∃ v i, Selected p q j x k m v i := by
  obtain ⟨v,peak⟩ := maximum p q k x
  obtain ⟨i,_,best⟩ := univ.exists_max_image (project p q k x) univ_nonempty
  have seen := ((JointOrderSides.response root.1 sp ..).mp vis).trans
    ((peak.2 _).trans (mul_le_of_le_one_right (abs_nonneg _) (JointOrderCharge.size ..)))
  refine ⟨v,i,root,sp,no,peak,seen,above,?_⟩
  have lim : |(J p q x).det| ≤ tol (n+1)*slope p q x*|read (J p q x) k v| := by
    have eq : tol (m+n+1) = tol m*tol (n+1) := by
      rw [show m+n+1=m+(n+1) by omega,tol,pow_add,mul_inv]
      rfl
    rw [eq] at small
    exact small.trans ((le_of_eq (by ring :
      tol m * tol (n+1) * slope p q x^3 = tol (n+1)*slope p q x*(tol m*slope p q x^2))).trans
      (mul_le_mul_of_nonneg_left seen (mul_pos (pos _) sp).le))
  have upper := sum_le_sum best
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at upper
  linarith only [high root.1 peak,lim,upper,mul_le_mul_of_nonneg_right
    ((two sp).trans above.le) (abs_nonneg (read (J p q x) k v))]

namespace Selected
variable (h : Selected p q j x k m v i)
include h

theorem pos : 0 < |read (J p q x) k v| :=
  (mul_pos (JointMixedRegularTest.pos _) (pow_pos h.sp _)).trans_le h.seen

theorem large : slopeAbs p q x ≤ 6*n*share p q x i := by
  apply le_of_mul_le_mul_right _ h.pos
  exact h.chosen.trans ((mul_le_mul_of_nonneg_left (source h.root.1 h.peak i)
    (by positivity : (0:ℝ) ≤ 6*n)).trans_eq (by ring))

theorem split :
    slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
        12*n * |q i| * |radial p q j k x| ∨
      slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
        12*n * |signed p q j k x i| := by
  have h₀ := h.chosen
  rw [project,← mul_div_assoc,le_div_iff₀ (dist_pos.mpr (h.root.1 i))] at h₀
  have le : |q i| * |radial p q i k x| ≤
      |q i| * |radial p q j k x| + |signed p q j k x i| := by
    rw [← abs_mul,← abs_mul,JointDoseBalance.site,mul_sub]
    simpa only [sub_sub_cancel] using abs_sub (q i*radial p q j k x)
      (q i*radial p q j k x - q i*radial p q i k x)
  by_contra! gt
  linarith only [h₀,gt.1,gt.2,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) n)]

end Selected

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSelect
