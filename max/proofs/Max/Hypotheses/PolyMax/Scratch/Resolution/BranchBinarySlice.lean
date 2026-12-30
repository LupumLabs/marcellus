import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayAxis
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualPhysical
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryTensor

/-! # Reading the symmetric tensor from the derivative

After multiplying the physical second derivative by gap/(2 slope),
its bilinear coefficients are precisely those of the harmonic cubic.
These estimates in both directions supply the size test for the
binary inversion and quantify what is left out of it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinarySlice

open Electrostatics Conditioned SplitScale BranchCuspImplicit BranchFlatNormal
open BranchFlatDualPhysical BranchFlatDualMatrix BranchBinaryTensor Finset

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {ε : ℝ}

/-- Dimensionless bilinear Taylor coefficient. -/
def normalized (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (gap p x / (2*slope p q x)) • H p q x

theorem diagonal (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    normalized p q x v v = leading p q x v := by
  rw [normalized,smul_apply,smul_apply,
    BranchFlatRayAxis.diagonal off,smul_smul,leading]
  congr 1
  ring

theorem action (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) (a : Axis) :
    normalized p q x v w a = ∑ k, ∑ l, tensor p q x a k l * v k * w l := by
  have sym : normalized p q x w v = normalized p q x v w := by
    simp only [normalized,smul_apply,BranchCuspQuartic.symmetric off q v w]
  have vec : leading p q x (v+w) =
      leading p q x v + leading p q x w + (2:ℝ) • normalized p q x v w := by
    rw [← diagonal off,← diagonal off,← diagonal off,map_add (normalized p q x),
      add_apply,map_add,map_add,sym,two_smul]
    abel
  have eq := congrArg (fun z : Space => z a) vec
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at eq
  rw [represents _ _ _ (v+w) a,represents _ _ _ v a,represents _ _ _ w a] at eq
  have cross : ∑ k, ∑ l, tensor p q x a k l * w k * v l =
      ∑ k, ∑ l, tensor p q x a k l * v k * w l := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [(harmonic off q).right a l k]
    ring
  simp only [PiLp.add_apply,mul_add,add_mul,sum_add_distrib] at eq
  linarith only [eq,cross]

def basis (j : Axis) : Space := EuclideanSpace.single j 1

theorem entry (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a k l : Axis) :
    normalized p q x (basis k) (basis l) a = tensor p q x a k l := by
  rw [action off]
  simp [basis,PiLp.single_apply]

theorem weak_axis (off : ∀ i, x ≠ p i)
    (weakly : ‖normalized p q x (basis 0)‖ ≤ ε) :
    weak (tensor p q x) ε := by
  intro a l
  rw [← entry off,← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans (((normalized p q x _).le_opNorm _).trans ?_)
  simpa [basis] using weakly

private theorem vec_norm {v : Space} {b : ℝ} (hi : ∀ i, |v i| ≤ b) : ‖v‖ ≤ 2*b := by
  have bp := (abs_nonneg _).trans (hi 0)
  have sq (i) : v i ^ 2 ≤ b^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hi i) 2)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_three]
  linarith only [sq 0,sq 1,sq 2,sq_nonneg b]

theorem op_bound (off : ∀ i, x ≠ p i) (small : weak (tensor p q x) ε) :
    ‖normalized p q x‖ ≤ 18 * (size (tensor p q x) + ε) := by
  let B := size (tensor p q x) + ε
  have hi := bound (harmonic off q) small
  have nn : 0 ≤ B := (abs_nonneg _).trans (hi 0 0 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by change 0 ≤ 18*B; positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by change 0 ≤ 18*B*‖v‖; positivity)
  intro w
  rw [show 18 * (size (tensor p q x) + ε) * ‖v‖ * ‖w‖ =
    2 * (9*(B*‖v‖*‖w‖)) by unfold B; ring]
  apply vec_norm
  intro a
  rw [action off]
  have ab (z : Space) (k : Axis) : |z k| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le ..
  have t (k l) : |tensor p q x a k l * v k * w l| ≤ B * ‖v‖ * ‖w‖ := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hi a k l) (ab _ _) (abs_nonneg _) nn)
      (ab _ _) (abs_nonneg _) (by positivity)
  have row (k) : |∑ l, tensor p q x a k l * v k * w l| ≤ 3 * (B*‖v‖*‖w‖) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith only [t k 0,t k 1,t k 2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_three]
  linarith only [row 0,row 1,row 2]

/-- A lower bound on just the largest second-order response. -/
def Large (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) :=
  slope p q x ≤ 2^K * gap p x * ‖H p q x‖

private theorem norm_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (z : E) : ‖a • z‖ = ‖a‖ * ‖z‖ := norm_smul ..

theorem large_iff (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) :
    Large p q x K ↔ 1 ≤ 2^(K+1) * ‖normalized p q x‖ := by
  have gp := gap_pos off
  have sp := slope_pos live off
  rw [Large,normalized,pow_succ]
  erw [norm_real (gap p x / (2*slope p q x)) (H p q x),Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The weak slice and a lower bound on the whole operator force a large binary pair. -/
theorem binary (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (high : Large p q x K)
    (small : weak (tensor p q x) ((2:ℝ)^(K+14))⁻¹) :
    128 * ((2:ℝ)^(K+14))⁻¹ ≤ size (tensor p q x) := by
  have h := ((large_iff live off).mp high).trans
    (mul_le_mul_of_nonneg_left (op_bound off small) (by positivity))
  have fixed : 2^(K+1) * ((2:ℝ)^(K+14))⁻¹ = 1/8192 := by
    rw [pow_add,pow_add _ _ 14]
    field_simp
    norm_num
  by_contra! no
  have bad := mul_lt_mul_of_pos_left no (by positivity : (0:ℝ) < 2^(K+1))
  linarith only [h,fixed,bad]

theorem direction (bad : ¬ BranchFlatRay.SecondGain p q x K) :
    ∃ e : Space, ‖e‖ = 1 ∧ (2:ℝ)^K * gap p x * ‖H p q x e‖ < slope p q x := by
  unfold BranchFlatRay.SecondGain at bad
  push Not at bad
  obtain ⟨v,low⟩ := bad
  have nv : v ≠ 0 := by
    intro eq
    simp [eq] at low
  refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize nv,?_⟩
  have vp := norm_pos_iff.mpr nv
  rw [NormedSpace.normalize,map_smul]
  erw [norm_real ‖v‖⁻¹ (H p q x v),Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith only [low]

theorem small (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (low : (2:ℝ)^K * gap p x * ‖H p q x (basis 0)‖ < slope p q x) :
    weak (tensor p q x) ((2:ℝ)^K)⁻¹ := by
  have gp := gap_pos off
  have sp := slope_pos live off
  apply weak_axis off
  rw [normalized,smul_apply]
  erw [norm_real (gap p x / (2*slope p q x)) (H p q x (basis 0)),
    Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith only [low,sp]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinarySlice
