import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHead

/-! # The angular identity on the true field

All neighboring identities precede differentiation. In particular an
approximation that agrees at one point with an unrelated derivative
does not satisfy the hypotheses.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNormalize

open Electrostatics JointProbe JointCompare JointApprox RaySurface RayAngle RayAtlas RayIntegral
open Set Filter Topology
open JointHead

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {ε : ℝ} {A : Model ι} {E : Fin 3 → Space → ℝ} {i : Fin 3}

def component (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin 3) (x : Space) :=
  field p q x i / field p q x 0

theorem regular (hx : x ∈ JointLimited.Above p q) (i : Fin 3) :
    DifferentiableAt ℝ (component p q i) x := by
  have F : ContDiffAt ℝ 1 (field p q) x := (analyticAt_field hx.1 q).contDiffAt
  have c (k) := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp x F
  exact ((c i).div (c 0) hx.2.ne').differentiableAt one_ne_zero

theorem equation (h : Fits A ε p q x E) (ep : 0 < ε) (hx : x ∈ JointLimited.Above p q)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0) (nz : i ≠ 0) :
    ∀ᶠ y in 𝓝 x, (1 + ratio (head A ε 0) y * (ε⁻¹ • E 0) y) * component p q i y =
      ratio (head A ε i) y + ratio (head A ε 0) y * (ε⁻¹ • E i) y := by
  have ct : ContinuousAt (fun z => field p q z 0) x :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
      (analyticAt_field hx.1 q).continuousAt
  have pt := (good (h.source 0)).continuousAt
  filter_upwards [h.identity i,h.identity 0,ct.eventually_ne hx.2.ne',
    pt.eventually_ne (positive h ep enough).ne'] with y hi hz pos np
  change field p q y 0 ≠ 0 at pos
  have row : 1 + (ε * ratio A.G y / ratio (A.P 0) y) * (ε⁻¹ * E 0 y) =
      field p q y 0 / ratio (A.P 0) y := by
    rw [hz]
    field_simp
  rw [head,if_pos rfl,head,if_neg nz,evaluate,evaluate,Pi.smul_apply,smul_eq_mul,row,
    component,Pi.smul_apply,smul_eq_mul]
  rw [hi]
  field_simp

theorem small (h : Fits A ε p q x E) (ep : 0 < ε) (i : Fin 3) :
    |(ε⁻¹ • E i) x| ≤ 1 := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ep),inv_mul_le_iff₀ ep,mul_one]
  exact h.error i

def total (A : Model ι) (ε : ℝ) (x v : Space) :=
  ∑ k, |fderiv ℝ (ratio (menu A ε k)) x v|

theorem debit (h : Fits A ε p q x E) (ep : 0 < ε) (i : Fin 3) (v : Space) :
    |fderiv ℝ (ε⁻¹ • E i) x v| ≤ total A ε x v := by
  rw [((h.smooth i).hasFDerivAt.const_smul _).fderiv,_root_.smul_apply,
    smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ep),inv_mul_le_iff₀ ep]
  rw [total,Fintype.sum_sum_type]
  exact (h.bound i v).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ep.le)

theorem use_head (A : Model ι) (ε : ℝ) (i : Fin 3) (x v : Space) :
    |fderiv ℝ (ratio (head A ε i)) x v| ≤ total A ε x v :=
  by
    rw [total,Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    change _ ≤ ∑ j, |fderiv ℝ (ratio (head A ε j)) x v|
    exact Finset.single_le_sum (f := fun k => |fderiv ℝ (ratio (head A ε k)) x v|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNormalize
