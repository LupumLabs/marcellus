import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk

/-! # A coordinate complexification with explicit norm costs

The complex displacement space carries the supremum norm. Its bilinear
dot product restricts to the physical real inner product. A real linear
map with weighted norm bound b extends with weighted norm bound 3b.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexVector

open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev V := Fin 3 → ℂ

def embed : Space →ₗ[ℝ] V where
  toFun x i := (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp [Complex.real_smul]

theorem coe (x : Space) (i : Fin 3) : embed x i = (x i : ℂ) := rfl

theorem size (x : Space) : ‖embed x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [coe,Complex.norm_real]
  exact PiLp.norm_apply_le x i

theorem scalar (a : ℝ) (x : Space) : embed (a • x) = (a:ℂ) • embed x := by
  ext i
  simp [coe]

def dot (x y : V) := ∑ i, x i * y i

theorem physical (x y : Space) : dot (embed x) (embed y) = (⟪x,y⟫ : ℂ) := by
  simp [dot,coe,PiLp.inner_apply,mul_comm]

theorem bound (x y : V) : ‖dot x y‖ ≤ 3*‖x‖*‖y‖ := by
  unfold dot
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => ‖x‖*‖y‖) ?_).trans_eq ?_)
  · intro i _
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  simp [mul_assoc]

theorem sub_left (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem sub_right (x y z : V) : dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub,sum_sub_distrib]

def basis (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem basis_unit (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]

theorem expand (x : Space) : ∑ i, x i • basis i = x := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three,basis]

def lift (B : Space →L[ℝ] Space) : V →L[ℂ] V :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).smulRight
    (embed (B (basis i)))

theorem apply (B : Space →L[ℝ] Space) (z : V) :
    lift B z = ∑ i, z i • embed (B (basis i)) := by
  simp [lift]

theorem real (B : Space →L[ℝ] Space) (x : Space) : lift B (embed x) = embed (B x) := by
  rw [apply]
  conv_rhs => rw [← expand x,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,scalar,coe]

theorem control {B : Space →L[ℝ] Space} {m b : ℝ} (mp : 0 ≤ m)
    (test : ∀ x, m*‖B x‖ ≤ b*‖x‖) (z : V) : m*‖lift B z‖ ≤ 3*b*‖z‖ := by
  rw [apply]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) mp).trans
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => b*‖z‖) ?_).trans_eq (by simp [mul_assoc])
  intro i _
  have entry : m*‖embed (B (basis i))‖ ≤ b := by
    apply (mul_le_mul_of_nonneg_left (size _) mp).trans
    simpa only [basis_unit,mul_one] using test (basis i)
  rw [norm_smul,mul_left_comm,mul_comm b]
  exact mul_le_mul (norm_le_pi_norm z i) entry (mul_nonneg mp (norm_nonneg _)) (norm_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexVector
