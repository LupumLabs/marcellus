import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # The field off the plane of the sites

Off the plane of coplanar sites the normal component of the field forces
the Coulomb weights to have zero mass. A point there is an equilibrium
exactly when its weights are an affine dependency of the sites. Paired
with such a dependency, the squared distances from a point to the sites
give the same sum as the squared norms of the sites.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- The affine dependencies of the sites. -/
def relations (p : Fin n → Space) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w | ∑ j, w j = 0 ∧ ∑ j, w j • p j = 0}
  add_mem' := fun hu hw => by
    simp only [Set.mem_setOf_eq,Pi.add_apply,add_smul,sum_add_distrib,hu.1,hu.2,hw.1,hw.2,
      add_zero,and_self]
  zero_mem' := by
    simp only [Set.mem_setOf_eq,Pi.zero_apply,zero_smul,sum_const_zero,and_self]
  smul_mem' := fun r _ h => by
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_smul,← smul_sum,h.1,
      h.2,mul_zero,smul_zero,and_self]

/-- Off the plane of the sites a point is an equilibrium exactly when its
weights are an affine dependency of the sites. -/
theorem equilibrium_iff (level : ∀ j, ⟪v, p j⟫ = b) (off : ⟪v, x⟫ ≠ b) :
    x ∈ equilibria q p ↔ weight p q x ∈ relations p := by
  rw [mem_iff]
  constructor
  · intro h
    have eq := h.2
    rw [field_eq] at eq
    have z := congrArg (fun y => ⟪v, y⟫) eq
    simp only [inner_sub_right,inner_smul_right,inner_sum,level,inner_zero_right] at z
    rw [← sum_mul,← mul_sub] at z
    have mass := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr off)
    refine ⟨mass,?_⟩
    rw [mass,zero_smul,zero_sub,neg_eq_zero] at eq
    exact eq
  · intro h
    refine ⟨fun j eq => off (eq ▸ level j),?_⟩
    rw [field_eq,h.1,h.2,zero_smul,sub_zero]

/-- The squared distance between two points. -/
theorem dist_sq (x a : Space) : dist x a ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, a⟫ + ‖a‖ ^ 2 := by
  rw [dist_eq_norm,norm_sub_sq_real]

/-- The Coulomb weight through the squared distance. -/
theorem weight_eq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :
    weight p q x j = q j / (dist x (p j) ^ 2) ^ (3/2 : ℝ) := by
  rw [weight,← Real.rpow_natCast_mul dist_nonneg]
  norm_num

/-- Paired with an affine dependency of the sites, the squared distances from
any point give the same sum as the squared norms of the sites. -/
theorem moment {w : Fin n → ℝ} (h : w ∈ relations p) (x : Space) :
    ∑ j, w j * dist x (p j) ^ 2 = ∑ j, w j * ‖p j‖ ^ 2 := by
  have mass : ∑ j, w j * ‖x‖ ^ 2 = 0 := by rw [← sum_mul,h.1,zero_mul]
  have cross : ∑ j, w j * (2 * ⟪x, p j⟫) = 0 := by
    have z := congrArg (fun y => 2 * ⟪x, y⟫) h.2
    simp only [inner_sum,inner_smul_right,inner_zero_right,mul_zero,mul_sum] at z
    rw [← z]
    exact sum_congr rfl fun j _ => by ring
  simp only [dist_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [mass,cross,sub_zero,zero_add]

/-- The equilibria that are not coplanar with the sites. -/
def outside (p : Fin n → Space) (q : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria q p | ¬Coplanar ℝ (insert x (Set.range p))}

/-- The equilibria on one side of a plane, chosen by the sign of s. -/
def side (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b s : ℝ) : Set Space :=
  {x ∈ equilibria q p | 0 < s * (⟪v, x⟫ - b)}

theorem same_side {s : ℝ} {x x' : Space} (hx : x ∈ side p q v b s) (hx' : x' ∈ side p q v b s) :
    0 < (⟪v, x⟫ - b) * (⟪v, x'⟫ - b) := by
  by_contra no
  have both := mul_pos hx.2 hx'.2
  have flip := mul_nonneg (sq_nonneg s) (neg_nonneg.mpr (not_lt.mp no))
  nlinarith

theorem side_off {s : ℝ} (hx : x ∈ side p q v b s) : ⟪v, x⟫ ≠ b := by
  intro eq
  have h := hx.2
  rw [eq,sub_self,mul_zero] at h
  exact lt_irrefl _ h

/-- A bound on each side of a plane through the sites bounds the equilibria
that are not coplanar with the sites by twice as much. -/
theorem outside_le {m : ℕ∞} (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (h : ∀ s : ℝ, (side p q v b s).encard ≤ m) : (outside p q).encard ≤ 2 * m := by
  have sub : outside p q ⊆ side p q v b 1 ∪ side p q v b (-1) := by
    intro x hx
    have off : ⟪v, x⟫ ≠ b := by
      intro eq
      refine hx.2 (Planar.coplanar_of_level hv (b := b) fun y hy => ?_)
      rcases hy with rfl | ⟨j,rfl⟩
      · exact eq
      · exact level j
    rcases lt_or_gt_of_ne off with lt | gt
    · exact Or.inr ⟨hx.1,by linarith⟩
    · exact Or.inl ⟨hx.1,by linarith⟩
  calc (outside p q).encard ≤ (side p q v b 1 ∪ side p q v b (-1)).encard :=
        Set.encard_le_encard sub
    _ ≤ (side p q v b 1).encard + (side p q v b (-1)).encard := Set.encard_union_le _ _
    _ ≤ m + m := add_le_add (h 1) (h (-1))
    _ = 2 * m := (two_mul m).symm

end
end Max.Hypotheses.PolyMax.Offplane
