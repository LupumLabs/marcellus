import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldArea

/-! # Paying a critical patch from chord inequalities

The minimum field magnitude need neither be attained nor be positive.
For any point on the patch, compare to each point of smaller magnitude.
The linear lower bound on field chords and quadratic upper bound in
the normal direction give two summable estimates at complementary
scales. The estimate counts the full angular multiplicity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPatch

open Electrostatics (field)
open RayAtlas RayNormal RayFoldArea Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y e : Space}
  {S : Set Space} {k : Fin 3} {R g : ℝ}

structure Patch (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space)
    (k : Fin 3) (R g : ℝ) : Prop where
  radius : 0 < R
  gain : 0 < g
  projection : InjOn (RayFoldProjection.image p q k) S
  small : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R
  stretch : ∀ x ∈ S, ∀ y ∈ S, g*dist x y ≤ ‖field p q x - field p q y‖
  normal : ∀ x ∈ S, ∃ e, Axis p q x e ∧ 1 ≤ 4*|e k| ∧
    ∀ y ∈ S, R * |⟪field p q x - field p q y,e⟫| ≤ g * dist x y ^ 2

def values (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) :=
  (fun x => ‖field p q x‖) '' S

theorem compare (u v e : Space) (unit : ‖e‖ = 1) :
    |⟪u,e⟫| - ‖v‖ ≤ |⟪u-v,e⟫| := by
  have eq := abs_add_le ⟪u-v,e⟫ ⟪v,e⟫
  rw [← inner_add_left,sub_add_cancel] at eq
  have low := abs_real_inner_le_norm v e
  rw [unit,mul_one] at low
  linarith

theorem quadratic (h : Patch p q S k R g) (hx : x ∈ S) (unit : ‖e‖ = 1)
    (cap : ∀ y ∈ S, R * |⟪field p q x - field p q y,e⟫| ≤ g * dist x y ^ 2) :
    |⟪field p q x,e⟫| * (R*g) ≤ sInf (values p q S)*(R*g) + 9*‖field p q x‖^2 := by
  have live := mul_pos h.radius h.gain
  rw [← sub_le_iff_le_add,← div_le_iff₀ live]
  refine le_csInf (show (values p q S).Nonempty from ⟨‖field p q x‖,x,hx,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  rw [div_le_iff₀ live]
  rcases le_total ‖field p q x‖ ‖field p q y‖ with a|a
  · have b := abs_real_inner_le_norm (field p q x) e
    rw [unit,mul_one] at b
    linarith only [mul_le_mul_of_nonneg_right (b.trans a) live.le,sq_nonneg ‖field p q x‖]
  have d := (h.stretch x hx y hy).trans (norm_sub_le ..)
  have d2 := pow_le_pow_left₀ (mul_nonneg h.gain.le dist_nonneg)
    (show g*dist x y ≤ 2*‖field p q x‖ by linarith only [d,a]) 2
  linarith only [d2,mul_le_mul_of_nonneg_right (cap y hy) h.gain.le,
    mul_le_mul_of_nonneg_right (compare (field p q x) (field p q y) e unit) live.le,
    sq_nonneg ‖field p q x‖]

theorem diameter (h : Patch p q S k R g) (hx : x ∈ S) (unit : ‖e‖ = 1)
    (cap : ∀ y ∈ S, R * |⟪field p q x - field p q y,e⟫| ≤ g * dist x y ^ 2) :
    |⟪field p q x,e⟫| ≤ sInf (values p q S) + R*g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (show (values p q S).Nonempty from ⟨‖field p q x‖,x,hx,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  have d2 := pow_le_pow_left₀ dist_nonneg (h.small x hx y hy) 2
  apply le_of_mul_le_mul_left _ h.radius
  linarith only [mul_le_mul_of_nonneg_left d2 h.gain.le,cap y hy,
    mul_le_mul_of_nonneg_left (compare (field p q x) (field p q y) e unit) h.radius.le]

theorem control (h : Patch p q S k R g) :
    Control p q S k (sInf (values p q S)) (R*g) := by
  have nonneg : ∀ a ∈ values p q S, 0 ≤ a := by
    rintro _ ⟨x,_,rfl⟩
    exact norm_nonneg _
  refine ⟨mul_pos h.radius h.gain,Real.sInf_nonneg nonneg,h.projection,
    fun x hx => csInf_le ⟨0,fun a ha => nonneg a ha⟩ ⟨x,hx,rfl⟩,?_⟩
  intro x hx
  obtain ⟨e,axis,view,c⟩ := h.normal x hx
  exact ⟨e,axis,view,quadratic h hx axis.1 c,diameter h hx axis.1 c⟩

theorem charge (h : Patch p q S k R g) (legal : S ⊆ Domain p q) (A : Atlas S) :
    RayApart.charge p q S ≤ 24576 :=
  RayFoldArea.charge (control h) legal A

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPatch
