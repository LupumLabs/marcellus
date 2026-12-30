import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRelative

/-! # The directional derivative through bounded affine ratios

Projection kills the common multiple of the field. On the unit
direction square the remaining coefficients cost at most 48 times
the ratio of a single-site field amplitude to the total field norm.
The proof uses no neighborhood with a fixed choice of largest entry.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

open Electrostatics RaySurface RayAtlas RayIntegral RayAngle RayCoordinate RayLog
open RayRelative RayWedge RayBudget
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {f : Plane → Space} {y a : Plane} {B : ℝ}

def flat (a : Plane) : Space →ₗ[ℝ] Plane where
  toFun v := (v 1 - a.1 * v 0,v 2 - a.2 * v 0)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro r x; ext <;> simp <;> ring

theorem kill (a : Plane) : flat a (dir a) = 0 := by simp [dir,flat]

theorem left (a u : Plane) : flat a (lift u) = u := by simp [flat,lift]

theorem component (v : Space) (h : Fin 3) {r : ℝ} (small : |r| ≤ 1) :
    ‖v h - r * v 0‖ ≤ 2 * ‖v‖ := by
  apply (norm_sub_le ..).trans
  rw [norm_mul,Real.norm_eq_abs r,two_mul]
  exact add_le_add (PiLp.norm_apply_le _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) small).trans (PiLp.norm_apply_le _ _))

theorem bounded (inside : a ∈ square) (v : Space) : ‖flat a v‖ ≤ 2 * ‖v‖ := by
  rw [Prod.norm_def]
  exact max_le (component v 1 (r := a.1) (by rw [abs_of_pos inside.1.1]; exact inside.1.2.le))
    (component v 2 (r := a.2) (by rw [abs_of_pos inside.2.1]; exact inside.2.2.le))

theorem narrow (inside : a ∈ square) : ‖dir a‖ ≤ 2 := by
  have a1 := pow_le_one₀ inside.1.1.le inside.1.2.le (n := 2)
  have a2 := pow_le_one₀ inside.2.1.le inside.2.2.le (n := 2)
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [dir]
  linarith

theorem amplitude (h : x ∈ Domain p q) (inside : bearing p q x ∈ square) :
    ‖field p q x‖ ≤ 2 * field p q x 0 := by
  conv_lhs => rw [RayAngle.recover h.2.ne',norm_smul,Real.norm_eq_abs,abs_of_pos h.2]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (narrow inside) h.2.le

def output (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (field p q x 0)⁻¹ • flat (bearing p q x)

theorem radial (h : x ∈ Domain p q) : output p q x (field p q x) = 0 := by
  conv_lhs => arg 2; rw [RayAngle.recover h.2.ne']
  rw [map_smul,output,LinearMap.smul_apply]
  change _ • _ • flat (bearing p q x) (dir (bearing p q x)) = _
  rw [kill,smul_zero,smul_zero]

theorem derivative (h : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y) (v : Plane) :
    output p q (f y) (fderiv ℝ (field p q) (f y) (fderiv ℝ f y v)) =
      fderiv ℝ (bearing p q ∘ f) y v := by
  rw [RayAngle.derivative h hf,output,LinearMap.smul_apply,map_add,map_smul,map_smul,left]
  change _ • (_ • fderiv ℝ (plot p q f) y v + _ • flat (plot p q f y) (dir (plot p q f y))) = _
  rw [kill,smul_zero,add_zero,inv_smul_smul₀ h.2.ne']
  rfl

theorem rows (C : Frame p q (f y)) (h : f y ∈ Domain p q) (live : ∀ i, q i ≠ 0)
    (hf : ContDiffAt ℝ 1 f y) (v : Plane) :
    fderiv ℝ (bearing p q ∘ f) y v =
      ∑ l : Label n, row (table p q (slot C l)) f y v • output p q (f y) (vectorAt C l) := by
  have eq := congrArg (output p q (f y)) (expand C h.1.1 live (fderiv ℝ f y v))
  rw [map_add,map_smul,radial h,smul_zero,add_zero,derivative h hf,map_sum] at eq
  simp only [map_smul] at eq
  exact eq

theorem cap (C : Frame p q x) (h : x ∈ Domain p q) (live : ∀ i, q i ≠ 0)
    (inside : bearing p q x ∈ square) (b : 0 ≤ B)
    (low : ∀ i, amp p q x i ≤ B * ‖field p q x‖) (l : Label n) :
    ‖output p q x (vectorAt C l)‖ ≤ 48 * B := by
  have hi := bound C h.1.1 live low l
  rw [output,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.2),
    inv_mul_le_iff₀ h.2]
  apply (bounded inside _).trans
  linarith only [hi,mul_le_mul_of_nonneg_left (amplitude h inside) b]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows
