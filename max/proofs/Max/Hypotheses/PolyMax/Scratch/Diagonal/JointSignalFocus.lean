import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDistance

/-! # Select one site carrying a large projected original force

Maximize the same cofactor functional on the unit ball.
This is a test vector for the spatial derivative and never
changes the physical anchor, donor or axis.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalFocus

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

def slopeAbs (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  |JointBatchAxis.total p q x|

def project (p : Fin n → Space) (q : Fin n → ℝ) (k : Axis) (x : Space) (i : Fin n) :=
  |q i| * |radial p q i k x| / dist x (p i)

def Peak (p : Fin n → Space) (q : Fin n → ℝ) (k : Axis) (x v : Space) :=
  ‖v‖ ≤ 1 ∧ ∀ w : Space, |read (J p q x) k w| ≤ |read (J p q x) k v| * ‖w‖

theorem maximum (p : Fin n → Space) (q : Fin n → ℝ) (k : Axis) (x : Space) :
    ∃ v, Peak p q k x v := by
  let ℓ := read (J p q x) k
  have ct := ℓ.continuous_of_finiteDimensional.abs
  have ne : (Metric.closedBall (0:Space) 1).Nonempty :=
    ⟨0,by simp⟩
  obtain ⟨v,hv,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn ne ct.continuousOn
  refine ⟨v,by simpa [Metric.mem_closedBall] using hv,?_⟩
  intro w
  by_cases nz : w = 0
  · simp [nz]
  have hp := norm_pos_iff.mpr nz
  have hit : ‖w‖⁻¹ • w ∈ Metric.closedBall (0:Space) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hi : |ℓ (‖w‖⁻¹ • w)| ≤ |ℓ v| := top hit
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm] at hi
  exact hi

theorem point (off : ∀ i, x ≠ p i) (top : Peak p q k x v) (i : Fin n) :
    |radial p q i k x| * dist x (p i)^2 ≤ |read (J p q x) k v| := by
  refine (mul_le_mul_of_nonneg_right (top.2 (JointSignalLaw.kernel p i x))
    (sq_nonneg (dist x (p i)))).trans_eq ?_
  rw [mul_assoc,mul_comm ‖_‖,JointSignalLaw.norm_kernel off,mul_one]

theorem source (off : ∀ i, x ≠ p i) (top : Peak p q k x v) (i : Fin n) :
    project p q k x i ≤ share p q x i * |read (J p q x) k v| := by
  have hp := dist_pos.mpr (off i)
  rw [project,share]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (point off top i) (abs_nonneg (q i))]

private theorem equation (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (k : Axis) (v : Space) :
    JointBatchAxis.total p q x * read (J p q x) k v = v k * (J p q x).det +
      3 * ∑ i, q i * radial p q i k x * (⟪x-p i,v⟫/dist x (p i)^2) := by
  have eq : (J p q x).det = JointWeakDeletePairs.jac p q x :=
    JointMixedJacobian.exact_det off q
  rw [eq,← JointOrderSign.column off,← read_eq,fderiv_field off,jacobian_apply,map_sum,
    JointBatchAxis.total,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,radial,RayEuler.force,
    WeakSite.source,map_smul,smul_eq_mul,← dist_eq_norm,weight]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem high (off : ∀ i, x ≠ p i) (top : Peak p q k x v) :
    slopeAbs p q x * |read (J p q x) k v| ≤ |(J p q x).det| + 3 * ∑ i, project p q k x i := by
  rw [slopeAbs,← abs_mul,equation off]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((coord_le ..).trans top.1)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  have hi := (abs_real_inner_le_norm (x-p i) v).trans
    (mul_le_of_le_one_right (norm_nonneg _) top.1)
  have hp := dist_pos.mpr (off i)
  rw [← dist_eq_norm] at hi
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (pow_pos hp _),project]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (sq_nonneg _))
    (by positivity)).trans_eq ?_
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalFocus
