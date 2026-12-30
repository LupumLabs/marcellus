import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRadical
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk

/-! # Grouping real physical sources by their distance from the chart center

Each shell has one inverse squared radius. Its projected mass is the
sum of the signed inverse-cube weights at the center. We discard a shell
only after adding these weights. The axial projection formula does not
require any cancellation of transverse components.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShell

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {a : ℝ}

def node (p : Fin n → Space) (x : Space) (i : Fin n) := (dist x (p i)^2)⁻¹

def nodes (p : Fin n → Space) (x : Space) := univ.image (node p x)

def group (p : Fin n → Space) (x : Space) (a : ℝ) :=
  univ.filter fun i => node p x i = a

def mass (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (a : ℝ) :=
  ∑ i ∈ group p x a, weight p q x i

def support (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (nodes p x).filter fun a => mass p q x a ≠ 0

def Planar (p : Fin n → Space) (x e : Space) : Prop :=
  ∀ i, ⟪e,x-p i⟫ = 0

def Balanced (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  ∀ a ∈ nodes p x, ∑ i ∈ group p x a, weight p q x i • (x-p i) = 0

def scalar (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ) :=
  t * ∑ a ∈ support p q x, mass p q x a * PowerKernel.value (3/2) a (t^2)

theorem member (p : Fin n → Space) (x : Space) (i : Fin n) : node p x i ∈ nodes p x :=
  mem_image_of_mem _ (mem_univ i)

theorem nonneg (ha : a ∈ support p q x) : 0 ≤ a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  unfold node
  positivity

theorem gather (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (f : ℝ → ℝ) :
    ∑ i, weight p q x i * f (node p x i) =
      ∑ a ∈ support p q x, mass p q x a * f a := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => member p x i)]
  refine Eq.trans ?_ (sum_subset (filter_subset _ _) ?_).symm
  · apply sum_congr rfl
    intro a _
    rw [mass,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  intro a ha missing
  have zero : mass p q x a = 0 := by
    by_contra ne
    exact missing (mem_filter.mpr ⟨ha,ne⟩)
  rw [zero,zero_mul]

theorem distance (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (t : ℝ) (i : Fin n) :
    dist (x+t • e) (p i) = dist x (p i) * Real.sqrt (1+node p x i*t^2) := by
  have pos := dist_pos.mpr (off i)
  have nn : 0 ≤ node p x i := by unfold node; positivity
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have eq : x+t • e-p i = t • e+(x-p i) := by abel
  rw [dist_eq_norm,eq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs,
    real_inner_smul_left,plane,← dist_eq_norm,node]
  field_simp
  ring

theorem away (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (t : ℝ) (i : Fin n) : x+t • e ≠ p i := by
  apply dist_pos.mp
  rw [distance off unit plane]
  have pos := dist_pos.mpr (off i)
  unfold node
  positivity

theorem along (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    weight p q (x+t • e) i =
      weight p q x i * PowerKernel.value (3/2) (node p x i) (t^2) := by
  have nn : 0 ≤ node p x i := by unfold node; positivity
  rw [weight,weight,distance off unit plane,mul_pow,BranchJetRadical.sqrt nn,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv,← mul_assoc]

theorem projection (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (t : ℝ) :
    ⟪e,field p q (x+t • e)⟫ = scalar p q x t := by
  rw [field,inner_sum,scalar,← gather p q x (fun a => PowerKernel.value (3/2) a (t^2)),
    mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right,show x+t • e-p i = x-p i+t • e by abel,inner_add_right,plane,
    real_inner_smul_right,real_inner_self_eq_norm_sq,unit,along off unit plane]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShell
