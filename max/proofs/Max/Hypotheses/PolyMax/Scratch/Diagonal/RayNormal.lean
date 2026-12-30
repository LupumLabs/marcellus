import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayKernel
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayControl

/-! # Exact angular density at a physical singularity

The area factor retains both the field component along a unit kernel
vector e and the projection of the actual chart area onto e. Either
can kill the contribution. Reversing e leaves the signed formula
unchanged. No simple-fold hypothesis is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal

open Electrostatics RaySurface RayAtlas RayIntegral RayControl RayAdjugate NormedSpace
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}
  {f : Plane → Space} {y : Plane}

def Axis (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :=
  ‖e‖ = 1 ∧ fderiv ℝ (field p q) x e = 0

theorem exists_axis (h : Discriminant.critical p q x) : ∃ e, Axis p q x e := by
  let J := fderiv ℝ (field p q) x
  have bad : LinearMap.ker J.toLinearMap ≠ ⊥ := by
    intro eq
    have inj := LinearMap.ker_eq_bot.mp eq
    exact (det_ne_iff_bijective J).mpr ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩ h.2
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bad
  refine ⟨normalize v,norm_normalize nz,?_⟩
  rw [NormedSpace.normalize,map_smul,show fderiv ℝ (field p q) x v = 0 from hv,smul_zero]

def response (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L : Covector) :=
  -(‖fderiv ℝ (field p q) x‖^2) * ⟪field p q x,e⟫ * L e

theorem flip (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L : Covector) :
    response p q x (-e) L = response p q x e L := by
  simp [response,inner_neg_right]

theorem formula (off : ∀ i, x ≠ p i) (axis : Axis p q x e) (L : Covector) :
    L (action (fderiv ℝ (field p q) x) (field p q x)) = response p q x e L := by
  rw [RayKernel.action_eq (symmetric_fderiv_field off q) (trace_fderiv_field off q)
    axis.1 axis.2,map_smul,smul_eq_mul]
  rfl

theorem signed (h : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y) (axis : Axis p q (f y) e) :
    (fderiv ℝ (bearing p q ∘ f) y).det =
      response p q (f y) e (tangent f y) / (field p q (f y) 0)^3 := by
  rw [determinant h hf,formula h.1.1 axis]

theorem absolute (h : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (axis : Axis p q (f y) e) :
    |(fderiv ℝ (bearing p q ∘ f) y).det| =
      ‖fderiv ℝ (field p q) (f y)‖^2 * |⟪field p q (f y),e⟫| *
        |tangent f y e| / (field p q (f y) 0)^3 := by
  rw [signed h hf axis,response,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (pow_pos h.2 _)]

theorem equator (h : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (axis : Axis p q (f y) e)
    (miss : ⟪field p q (f y),e⟫ = 0 ∨ tangent f y e = 0) :
    (fderiv ℝ (bearing p q ∘ f) y).det = 0 := by
  rw [signed h hf axis]
  rcases miss with u|u <;> simp [response,u]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal
