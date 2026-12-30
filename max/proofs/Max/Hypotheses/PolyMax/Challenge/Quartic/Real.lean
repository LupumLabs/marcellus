import Max.Hypotheses.PolyMax.Challenge.Differential

/-! # The positive reciprocal-distance quartic over the reals

The system is the formulation of R3.H2.R1 by lukmon15 on open-math-agents.
Positivity picks exactly one lift of each pole-free point. The radial
rows of its linearization also determine the auxiliary variation uniquely.
Eliminating that variation recovers the physical Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Quartic

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ} {x : Space} {u : Fin n → ℝ}

def reciprocal (a : Fin n → Space) (x : Space) (j : Fin n) := ‖x - a j‖⁻¹

def tangent (a : Fin n → Space) (x v : Space) (j : Fin n) :=
  -(reciprocal a x j ^ 3 * ⟪x - a j, v⟫)

def force (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) (u : Fin n → ℝ) :=
  ∑ j, (q j * u j ^ 3) • (x - a j)

def variation (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) (u : Fin n → ℝ)
    (v : Space) (w : Fin n → ℝ) :=
  ∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))

/-- Positive auxiliary coordinates, zero force, and trivial joint kernel.
The radial equations in the kernel test are divided by two. -/
def roots (q : Fin n → ℝ) (a : Fin n → Space) : Set (Space × (Fin n → ℝ)) :=
  {z | (∀ j, 0 < z.2 j ∧ z.2 j ^ 2 * ‖z.1 - a j‖ ^ 2 = 1) ∧
    force q a z.1 z.2 = 0 ∧
    ∀ (v : Space) (w : Fin n → ℝ),
      (∀ j, z.2 j * ‖z.1 - a j‖ ^ 2 * w j + z.2 j ^ 2 * ⟪z.1 - a j, v⟫ = 0) →
      variation q a z.1 z.2 v w = 0 → v = 0 ∧ w = 0}

theorem radial_iff :
    (∀ j, 0 < u j ∧ u j ^ 2 * ‖x - a j‖ ^ 2 = 1) ↔
      (∀ j, x ≠ a j) ∧ u = reciprocal a x := by
  constructor
  · intro h
    have mul (j) : u j * ‖x - a j‖ = 1 := by
      apply (sq_eq_sq₀ (mul_nonneg (h j).1.le (norm_nonneg _)) zero_le_one).mp
      rw [mul_pow, (h j).2, one_pow]
    refine ⟨fun j e => ?_, funext fun j => eq_inv_of_mul_eq_one_left (mul j)⟩
    simpa [e] using mul j
  · rintro ⟨off,rfl⟩ j
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off j))
    exact ⟨inv_pos.mpr pos, by rw [reciprocal, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]⟩

/-- The auxiliary variation is forced for every spatial direction. -/
theorem tangent_iff (off : ∀ j, x ≠ a j) (v : Space) (w : Fin n → ℝ) :
    (∀ j, reciprocal a x j * ‖x - a j‖ ^ 2 * w j +
      reciprocal a x j ^ 2 * ⟪x - a j, v⟫ = 0) ↔ w = tangent a x v := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off j))
  simp only [tangent, reciprocal]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem force_eq (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) :
    force q a x (reciprocal a x) = field a q x := by
  simp only [force, reciprocal, field, weight, dist_eq_norm, div_eq_mul_inv, inv_pow]

theorem variation_eq (q : Fin n → ℝ) (a : Fin n → Space) (x v : Space) :
    variation q a x (reciprocal a x) v (tangent a x v) = jacobian a q x v := by
  rw [variation, jacobian_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tangent, reciprocal, dist_eq_norm, div_eq_mul_inv, inv_pow, sub_eq_add_neg,
    ← neg_smul]
  congr 2
  ring

/-- The eliminated equations on the inverse-distance graph. -/
theorem physical_iff :
    x ∈ nondegenerateEquilibria q a ↔
      (∀ j, x ≠ a j) ∧ force q a x (reciprocal a x) = 0 ∧
      ∀ v, variation q a x (reciprocal a x) v (tangent a x v) = 0 → v = 0 := by
  rw [mem_nondegenerate_iff, force_eq]
  simp only [variation_eq, Nondegenerate, Equilibrium, and_assoc]
  refine and_congr_right fun off => and_congr_right fun _ => ?_
  rw [fderiv_field off, ← injective_iff_map_eq_zero]
  exact ⟨fun h => h.1, fun h =>
    ⟨h, (LinearMap.injective_iff_surjective (f := (jacobian a q x).toLinearMap)).mp h⟩⟩

/-- R3.H2.R1.H1, including its explicit reciprocal variation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → Space) (x : Space),
    x ∈ nondegenerateEquilibria q a →
    let u := fun j => ‖x - a j‖⁻¹
    (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
    ∀ v : Space, (∑ j, ((q j * u j ^ 3) • v +
      (3 * q j * u j ^ 2 * (-(u j ^ 3 * ⟪x - a j, v⟫))) • (x - a j))) = 0 → v = 0

theorem h1 : H1 := fun _ _ _ _ h => (physical_iff.mp h).2

theorem mem_iff :
    (x,u) ∈ roots q a ↔ x ∈ nondegenerateEquilibria q a ∧ u = reciprocal a x := by
  simp only [physical_iff, roots, Set.mem_setOf_eq, radial_iff]
  constructor
  · rintro ⟨⟨off,rfl⟩,zero,ker⟩
    exact ⟨⟨off,zero,fun v h => (ker v _ ((tangent_iff off v _).mpr rfl) h).1⟩,rfl⟩
  · rintro ⟨⟨off,zero,ker⟩,rfl⟩
    refine ⟨⟨off,rfl⟩,zero,fun v w hw h => ?_⟩
    obtain rfl := (tangent_iff off v w).mp hw
    obtain rfl := ker v h
    exact ⟨rfl,funext fun j => by simp [tangent]⟩

/-- Projection and its inverse, with no distinctness, sign, or genericity
assumptions on the input. -/
def equiv (q : Fin n → ℝ) (a : Fin n → Space) :
    roots q a ≃ nondegenerateEquilibria q a where
  toFun z := ⟨z.val.1,(mem_iff.mp z.property).1⟩
  invFun x := ⟨(x.val,reciprocal a x.val),mem_iff.mpr ⟨x.property,rfl⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl (mem_iff.mp z.property).2.symm)
  right_inv _ := rfl

theorem encard_eq (q : Fin n → ℝ) (a : Fin n → Space) :
    (roots q a).encard = (nondegenerateEquilibria q a).encard :=
  Set.encard_congr (equiv q a)

end
end Max.Hypotheses.PolyMax.Challenge.Quartic
