import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSlab

/-! # A heavy tetrahedron cannot carry a no-signal row

Measure its determinant in the original site coordinates,
with the same positive length unit for the three edges.
The four labels need not include the receiver or a user.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTetra

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointSignalField JointSignalSlab Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

variable [NeZero n]

def edge (p : Fin n → Space) (c : Fin n) (D : ℝ) (i : Fin n) :=
  D⁻¹ • (p i - p c)

def volume (p : Fin n → Space) (c : Fin n) (E : Labels n) (D : ℝ) :=
  |(JointSignalVolume.cols (fun a => edge p c D (E a))).det|

omit [NeZero n] in
theorem edge_le (dp : 0 < D) (le : dist (p i) (p c) ≤ D) : ‖edge p c D i‖ ≤ 1 := by
  rw [edge,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),← dist_eq_norm,
    inv_mul_le_iff₀ dp,mul_one]
  exact le

variable (o : Observe p q j x k m v) (cap : Cap p q x P)
    (ap : 0 < A) (dp : 0 < D) (center : Large p q x A R c)
    (bound : A * |radial p q j k x| ≤ B*(tol m*slope p q x^2*JointSignalField.scale n P))
include o cap ap dp center bound

theorem thin (hi : Large p q x A R i) :
    |read (J p q x) k (edge p c D i)| ≤ tol m*slope p q x^2*
      (2*(1+B)*R^3*JointSignalField.scale n P/(A*D)) := by
  have le := abs_sub (read (J p q x) k (x-p c)) (read (J p q x) k (x-p i))
  rw [← map_sub,sub_sub_sub_cancel_left] at le
  rw [edge,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr dp),inv_mul_le_iff₀ dp]
  have h := mul_le_mul_of_nonneg_left le ap.le
  rw [mul_add] at h
  apply le_of_mul_le_mul_left _ ap
  exact (h.trans (add_le_add (slab o cap ap.le center bound)
    (slab o cap ap.le hi bound))).trans_eq (by field_simp; ring)

theorem necessary (wide : ∀ a, dist (p (E a)) (p c) ≤ D)
    (large : ∀ a, Large p q x A R (E a)) :
    A*D*volume p c E D ≤ 36*(1+B)*R^3*JointSignalField.scale n P := by
  have h : volume p c E D ≤ 18 * (2*(1+B)*R^3*JointSignalField.scale n P/(A*D)) := by
    refine JointSignalVolume.narrow (read (J p q x) k)
      (mul_pos (pos m) (pow_pos o.sp _)) o.vis o.unit (fun s => edge_le dp (wide s)) ?_
    exact fun s => thin o cap ap dp center bound (large s)
  exact (mul_le_mul_of_nonneg_left h (mul_pos ap dp).le).trans_eq (by field_simp; ring)

omit bound in
theorem net (wide : ∀ a, dist (p (E a)) (p c) ≤ D)
    (large : ∀ a, Large p q x A R (E a)) (strong : A ≤ |∑ i, q i|) :
    A*D*volume p c E D ≤ 72*(1+n)*R^3*n*tol (n+1)*P :=
  (necessary o cap ap dp center (coefficient o cap strong) wide large).trans_eq
    (by unfold JointSignalField.scale; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalTetra
