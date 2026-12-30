import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVerdict
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBalance

/-! # An exact identity for a cofactor row and the original signed slope

Use the full spatial derivative on an arbitrary vector. Keep the
receiver term before taking absolute values. Multiplication by the
original gap puts every source projection on a common unit scale.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLaw

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointDoseBalance JointMixedStar
open JointDoseSign (signed)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {x v : Space} {k : Axis}

variable [NeZero n]

def ray (p : Fin n → Space) (x : Space) (i : Fin n) : Space :=
  (gap p x / dist x (p i)^2) • (x-p i)

def moment (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  ∑ i, q i • ray p x i

def mass (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  gap p x * JointBatchAxis.total p q x

def kernel (p : Fin n → Space) (j : Fin n) (x : Space) :=
  RayEuler.force 1 x (p j)

theorem unit (off : ∀ i, x ≠ p i) (i : Fin n) : ‖ray p x i‖ ≤ 1 := by
  have hp := gap_pos off
  have hd := dist_pos.mpr (off i)
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
  field_simp
  exact nearest p x i

theorem size (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ‖moment p q x‖ ≤ ∑ i, |q i| := by
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit off i)

omit [NeZero n] in
theorem norm_kernel (off : ∀ i, x ≠ p i) (j : Fin n) :
    dist x (p j)^2 * ‖kernel p j x‖ = 1 := by
  have hd := dist_pos.mpr (off j)
  rw [kernel,RayEuler.force,WeakSite.norm_source _ (sub_ne_zero.mpr (off j)),
    ← dist_eq_norm,abs_one]
  field_simp

private theorem jacobian (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (k : Axis) (v : Space) :
    gap p x * (v k * (J p q x).det) =
      mass p q x * read (J p q x) k v -
        3 * ∑ i, q i * radial p q i k x * ⟪ray p x i,v⟫ := by
  have eq : (J p q x).det = JointWeakDeletePairs.jac p q x :=
    JointMixedJacobian.exact_det off q
  rw [eq,← JointOrderSign.column off,← read_eq,fderiv_field off,jacobian_apply,map_sum,
    Finset.mul_sum,mass,JointBatchAxis.total,Finset.mul_sum,Finset.sum_mul,
    Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,radial,RayEuler.force,
    WeakSite.source,map_smul,smul_eq_mul,← dist_eq_norm,weight,ray,real_inner_smul_left]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem law (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (j : Fin n) (k : Axis) (v : Space) :
    mass p q x * read (J p q x) k v - 3 * ⟪moment p q x,v⟫ * radial p q j k x =
      gap p x * (v k * (J p q x).det) -
        3 * ∑ i, signed p q j k x i * ⟪ray p x i,v⟫ := by
  rw [jacobian off,moment,sum_inner,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
    Finset.mul_sum,sub_sub,add_comm (∑ i, _) (∑ i, _),← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [site,real_inner_smul_left]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLaw
