import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalExtent

/-! # Charge-weighted projections of the original sites

The receiver contributes a common cubic in the distance.
This error estimate keeps the cubic until there is an
independent bound on its coefficient.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSlab

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointSignalField Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

variable [NeZero n]

structure Observe (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space)
    (k : Axis) (m : ℕ) (v : Space) : Prop where
  root : Equilibrium p q x
  big : Hub q j
  no : ¬ SignalAt p q j x k m
  sp : 0 < slope p q x
  unit : ‖v‖ ≤ 1
  vis : tol m*slope p q x^2 ≤ |read (J p q x) k v|

def Large (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (A R : ℝ) (i : Fin n) :=
  A ≤ |q i| ∧ dist x (p i) ≤ R

theorem observe (r : Ready p q) (big : Hub q j) (root : Equilibrium p q x)
    (status : JointBatchReason.test p q j m x i k = .noSignal) :
    Observe p q j x k m (JointOrderCharge.vector p q i j x) := by
  have sp := slope_pos ⟨i,r.prepared.active i⟩ root.1
  have tests : JointOrderScale.Visible p q (merge q i j) k m x ∧
      ¬SignalAt p q j x k m := by
    unfold JointBatchReason.test at status
    split_ifs at status
    exact ⟨by assumption,by assumption⟩
  exact ⟨root,big,tests.2,sp,JointOrderCharge.size ..,
    (JointOrderSides.response root.1 sp ..).mp tests.1⟩

variable (o : Observe p q j x k m v) (cap : Cap p q x P)
include o cap

theorem step (i : Fin n) :
    |q i| * |read (J p q x) k (x-p i) - dist x (p i)^3 * radial p q j k x| ≤
      dist x (p i)^3 * (tol m*slope p q x^2*JointSignalField.scale n P) := by
  have hd := dist_pos.mpr (o.root.1 i)
  have id : dist x (p i)^3 * radial p q i k x = read (J p q x) k (x-p i) := by
    rw [radial,RayEuler.force,WeakSite.source,map_smul,smul_eq_mul,← dist_eq_norm]
    field_simp
  have lo := signal o.root.1 o.big cap o.no i
  rw [JointDoseBalance.site,abs_mul] at lo
  rw [← id,abs_sub_comm,← mul_sub,abs_mul,abs_of_pos (pow_pos hd _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left lo (by positivity)

theorem error (hi : Large p q x A R i) :
    A * |read (J p q x) k (x-p i) - dist x (p i)^3 * radial p q j k x| ≤
      R^3 * (tol m*slope p q x^2*JointSignalField.scale n P) :=
  (mul_le_mul_of_nonneg_right hi.1 (abs_nonneg _)).trans ((step o cap i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hi.2 _)
      (mul_nonneg (mul_nonneg (pos m).le (sq_nonneg _))
        (nn_scale n ((nn_pull ..).trans (cap j))))))

theorem coefficient (net : A ≤ |∑ i, q i|) :
    A * |radial p q j k x| ≤ n*(tol m*slope p q x^2*JointSignalField.scale n P) :=
  (mul_le_mul_of_nonneg_right net (abs_nonneg _)).trans
    (JointSignalField.net o.big cap o.root o.no)

theorem slab (nn : 0 ≤ A) (hi : Large p q x A R i)
    (bound : A * |radial p q j k x| ≤ B*(tol m*slope p q x^2*JointSignalField.scale n P)) :
    A * |read (J p q x) k (x-p i)| ≤
      (1+B)*R^3*(tol m*slope p q x^2*JointSignalField.scale n P) := by
  have hd := dist_pos.mpr (o.root.1 i)
  have row := error o cap hi
  have le := mul_le_mul (pow_le_pow_left₀ hd.le hi.2 3) bound
    (mul_nonneg nn (abs_nonneg _)) (pow_pos (hd.trans_le hi.2) _).le
  have tr := abs_sub_abs_le_abs_sub (read (J p q x) k (x-p i))
    (dist x (p i)^3 * radial p q j k x)
  rw [abs_mul,abs_of_pos (pow_pos hd _)] at tr
  linarith only [mul_le_mul_of_nonneg_left tr nn,row,le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSlab
