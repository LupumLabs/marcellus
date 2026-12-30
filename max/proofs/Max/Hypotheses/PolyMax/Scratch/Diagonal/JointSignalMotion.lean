import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGap

/-! # Move the dipole to a carrier site without a separation denominator

The motion estimates apply to the two actual nonzero terms
of a transfer. The target may itself be an original pole.
No value of the full field at that pole is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalMotion

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open JointSignalLaw (kernel)
open JointSignalFocus JointSignalSelect JointSignalSource
open Finset NormedSpace
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

def pair (p : Fin n → Space) (j : Fin n) (x : Space) (l : Fin n) :=
  kernel p j x - kernel p l x

def unit (p : Fin n → Space) (j : Fin n) (x : Space) (l : Fin n) :=
  normalize (pair p j x l)

theorem bound (v : Space) : ‖normalize v‖ ≤ 1 := by
  by_cases e : v = 0
  · simp [e]
  exact (norm_normalize e).le

theorem move (v w : Space) : ‖v‖ * ‖normalize v - normalize w‖ ≤ 2*‖v-w‖ := by
  have eq : ‖v‖ • (normalize v - normalize w) =
      v-w + (‖w‖ - ‖v‖) • normalize w := by
    rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize]
    abel
  rw [← Real.norm_of_nonneg (norm_nonneg v),← norm_smul,eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (bound w)).trans
    (abs_norm_sub_norm_le ..))

theorem factor (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (x : Space) :
    field p (merge q l j-q) x = q l • pair p j x l := by
  rw [JointMixedDipoleBound.change,pair,JointSignalLaw.kernel,JointSignalLaw.kernel,
    JointMixedDipoleBound.vector,
    JointMixedDipoleBound.vector,one_smul,one_smul]

theorem single {z a : Space} (c : ℝ) (off : x ≠ a)
    (near : dist x z ≤ dist x a/2) :
    ‖RayEuler.force c x a - RayEuler.force c z a‖ ≤ 260 * (|c|/dist x a^3) * dist x z := by
  have h := RayEuler.taylor c off near
  have d := RayEuler.norm_le off c (x-z)
  rw [← dist_eq_norm] at d
  have sub := norm_sub_norm_le (RayEuler.force c x a - RayEuler.force c z a)
    (RayEuler.jac c x a (x-z))
  rw [norm_sub_rev (RayEuler.jac c x a (x-z))] at h
  have le : dist x z / dist x a ≤ 1/2 := (div_le_iff₀ (dist_pos.mpr off)).mpr (by linarith)
  have r := mul_le_mul_of_nonneg_left le (mul_nonneg (RayEuler.nonneg c x a)
    (dist_nonneg (x := x) (y := z)))
  unfold RayEuler.mass at h d r
  linarith only [h,d,sub,r]

theorem actual {z : Space} (off : ∀ i, x ≠ p i) (d : Directed q l j)
    (near : dist x z ≤ dist x (p l)/2) (near' : dist x z ≤ dist x (p j)/2) :
    |q l| * ‖pair p j x l - pair p j z l‖ ≤ 260 * slope p q x * dist x z := by
  have eq (a : Space) (i : Fin n) :
      q l • kernel p i a = RayEuler.force (q l) a (p i) := by
    rw [JointSignalLaw.kernel,JointMixedDipoleBound.vector,JointMixedDipoleBound.vector,one_smul]
  rw [← Real.norm_eq_abs,← norm_smul,smul_sub,pair,pair,smul_sub,smul_sub,eq,eq,eq,eq,
    sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ((add_le_add (single _ (off j) near')
    (single _ (off l) near)).trans ?_)
  have low := JointMixedReturn.strength d p x
  rw [slope_eq d.ne] at low
  linarith only [mul_le_mul_of_nonneg_right low (dist_nonneg (x := x) (y := z))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalMotion
