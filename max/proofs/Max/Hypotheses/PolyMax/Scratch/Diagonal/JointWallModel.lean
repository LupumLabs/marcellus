import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallLift
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCover

/-! # Capacity of one inverse-cube model

All sites use the same graph coordinate for squared radius. The
degree in the four graph coordinates is at most N+1, independently
of the array size. The cap applies to every translated regular fiber.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallModel

open Electrostatics Conditioned JointWallDegree JointWallLift
open RayPruneReservoirPoly RayPruneReservoirField Finset
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem combine {ι : Type*} (T : Finset ι) (f : ι → Z → ℝ)
    (small : ∀ i ∈ T, f i ∈ Block d) : (fun z => ∑ i ∈ T, f i z) ∈ Block d := by
  convert (Block d).sum_mem small using 1
  ext z
  rw [Finset.sum_apply]

theorem scale {f : Z → ℝ} (t : ℝ) (h : f ∈ Block d) :
    (fun z => t * f z) ∈ Block d := (Block d).smul_mem t h

def arg (c a : Space) (z : Z) :=
  1 - (dist c a ^ 2)⁻¹ * (z.1 none + ‖a‖^2 - ∑ k : Fin 3, (2*a k) * z.1 (some k))

theorem affine (c a : Space) : arg c a ∈ Block 1 := by
  refine (Block 1).sub_mem (Bidegree.constant _ _) (scale _
    ((Block 1).sub_mem ((Block 1).add_mem (Bidegree.left_mem none)
      (Bidegree.constant _ _)) ?_))
  exact combine univ (fun k z => (2*a k) * z.1 (some k))
    fun k _ => scale _ (Bidegree.left_mem (some k))

theorem argument (c a x : Space) : arg c a (graph x) = defect c x a := by
  have eq : dist x a ^ 2 = ‖x‖^2 + ‖a‖^2 - ∑ k : Fin 3, (2*a k)*x k := by
    rw [dist_eq_norm,JointWallLift.square,JointWallLift.square,JointWallLift.square,
      ← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply]
    ring
  unfold arg defect
  rw [eq,div_eq_inv_mul]
  rfl

theorem truncate (c a : Space) (N : ℕ) :
    (fun z => InvCube.truncation (N+1) (arg c a z)) ∈ Block N := by
  apply combine (range (N+1)) (fun i z => InvCube.coeff i * (arg c a z)^i)
  intro i hi
  have h := Bidegree.pow (affine c a) i
  rw [show i • ((1,0) : Bidegree.Degree) = (i,0) by ext <;> simp] at h
  exact scale _ (Bidegree.mono (a := (i,0)) (b := (N,0))
    ⟨Nat.le_of_lt_succ (mem_range.mp hi),le_rfl⟩ h)

theorem times {N : ℕ} {f g : Z → ℝ} (a : f ∈ Block N) (b : g ∈ Block 1) :
    (fun z => f z * g z) ∈ Block (N+1) := by
  have h := Bidegree.mul (a := (N,0)) (b := (1,0)) a b
  rw [show ((N,0) : Bidegree.Degree) + (1,0) = (N+1,0) by simp] at h
  exact h

def polynomial (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (N : ℕ)
    (z : Z) (k : Fin 3) :=
  ∑ i, (q i / dist c (p i)^3 * InvCube.truncation (N+1) (arg c (p i) z)) *
    (z.1 (some k) - p i k)

theorem low (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (N : ℕ) (k : Fin 3) :
    (fun z => polynomial p q c N z k) ∈ Block (N+1) := by
  refine combine univ (fun i z => (q i / dist c (p i)^3 *
    InvCube.truncation (N+1) (arg c (p i) z)) * (z.1 (some k) - p i k)) fun i _ => ?_
  refine times (scale _ (truncate c (p i) N)) ?_
  exact (Block 1).sub_mem (Bidegree.left_mem (some k)) (Bidegree.constant (p i k) _)

theorem along (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (N : ℕ) (x : Space) (k : Fin 3) :
    polynomial p q c N (graph x) k = model p q c x N k := by
  change _ = EuclideanSpace.proj k (model p q c x N)
  rw [polynomial,model,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [argument]
  rfl

theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (N : ℕ) :
    ContDiff ℝ 2 (fun x => model p q c x N) := by
  refine ContDiff.sum fun i _ => ?_
  have h : ContDiff ℝ 2 (fun x => defect c x (p i)) := by
    simp only [defect,dist_eq_norm]
    exact contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
  exact (contDiff_const.mul (ContDiff.sum fun k _ =>
    contDiff_const.mul (h.pow k))).smul (contDiff_id.sub contDiff_const)

theorem fibers (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (N : ℕ) :
    Cap (fun x => model p q c x N) (2*(N+1)^3) :=
  JointWallLift.cap (low p q c N) (along p q c N)
    ((smooth p q c N).differentiable (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallModel
