import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Exact elimination with a checked inner inverse. The reduced equations retain
the removed rows' compatibility and the removed variables' kernel component. -/

namespace Max.SingularElimination

set_option autoImplicit false

structure Elimination (K U V R S : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup R] [Module K R] [AddCommGroup S] [Module K S] where
  pivot : U →ₗ[K] R
  upper : V →ₗ[K] R
  lower : U →ₗ[K] S
  retained : V →ₗ[K] S
  lift : R →ₗ[K] U
  innerInverse : pivot.comp (lift.comp pivot) = pivot

namespace Elimination

variable {K U V R S Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R] [AddCommGroup S] [Module K S]
  (e : Elimination K U V R S)

def original : U × V →ₗ[K] R × S := (e.pivot.coprod e.upper).prod (e.lower.coprod e.retained)

def compatibility : R →ₗ[K] R := LinearMap.id - e.pivot.comp e.lift

def transport : R × S →ₗ[K] R × S :=
  (e.compatibility.coprod 0).prod ((-(e.lower.comp e.lift)).coprod LinearMap.id)

def reduced : V × LinearMap.ker e.pivot →ₗ[K] R × S :=
  ((e.compatibility.comp e.upper).coprod 0).prod
    ((e.retained - e.lower.comp (e.lift.comp e.upper)).coprod (e.lower.comp (LinearMap.ker e.pivot).subtype))

@[simp] theorem original_apply (x : U × V) :
    e.original x = (e.pivot x.1 + e.upper x.2, e.lower x.1 + e.retained x.2) := rfl

@[simp] theorem compatibility_apply (b : R) : e.compatibility b = b - e.pivot (e.lift b) := rfl

@[simp] theorem transport_apply (r : R × S) :
    e.transport r = (e.compatibility r.1, r.2 - e.lower (e.lift r.1)) := by
  simp [transport, LinearMap.coprod_apply, sub_eq_add_neg, add_comm]

@[simp] theorem reduced_apply (z : V × LinearMap.ker e.pivot) :
    e.reduced z = (e.compatibility (e.upper z.1),
      e.retained z.1 - e.lower (e.lift (e.upper z.1)) + e.lower z.2) := by
  simp [reduced, LinearMap.coprod_apply]

private theorem pivot_lift_pivot (x : U) : e.pivot (e.lift (e.pivot x)) = e.pivot x :=
  LinearMap.congr_fun e.innerInverse x

private theorem compatibility_pivot (x : U) : e.compatibility (e.pivot x) = 0 := by
  rw [compatibility_apply, e.pivot_lift_pivot, sub_self]

theorem compatibility_iff (b : R) : e.compatibility b = 0 ↔ b ∈ LinearMap.range e.pivot := by
  constructor
  · intro zero
    exact ⟨e.lift b, (sub_eq_zero.mp zero).symm⟩
  · rintro ⟨u, rfl⟩
    exact e.compatibility_pivot u

/-- The retained variable is paired with a vector already in the pivot kernel. -/
def carry (x : U × V) : V × LinearMap.ker e.pivot :=
  (x.2, ⟨x.1 - e.lift (e.pivot x.1), by
    rw [LinearMap.mem_ker, map_sub, e.pivot_lift_pivot, sub_self]⟩)

def reconstruct (b : R × S) (z : V × LinearMap.ker e.pivot) : U × V :=
  (e.lift (b.1 - e.upper z.1) + z.2, z.1)

theorem reduced_carry (x : U × V) : e.reduced (e.carry x) = e.transport (e.original x) := by
  apply Prod.ext
  · rw [reduced_apply, transport_apply, original_apply]
    change e.compatibility (e.upper x.2) = e.compatibility (e.pivot x.1 + e.upper x.2)
    rw [map_add, e.compatibility_pivot, zero_add]
  · rw [reduced_apply, transport_apply, original_apply]
    simp [carry, map_sub, map_add]
    abel

/-- Both compatibility and the remaining equations transport the original residual. -/
theorem reduced_residual (x : U × V) (b : R × S) :
    e.reduced (e.carry x) - e.transport b = e.transport (e.original x - b) := by
  rw [e.reduced_carry, map_sub]

theorem reconstruct_carry {x : U × V} {b : R × S} (solves : e.original x = b) :
    e.reconstruct b (e.carry x) = x := by
  rw [← solves, original_apply]
  apply Prod.ext
  · simp [reconstruct, carry]
  · rfl

theorem reconstruct_residual (b : R × S) (z : V × LinearMap.ker e.pivot) :
    e.original (e.reconstruct b z) - b = e.reduced z - e.transport b := by
  have hidden : e.pivot z.2 = 0 := LinearMap.mem_ker.mp z.2.property
  apply Prod.ext
  · simp [reconstruct, hidden, map_add, map_sub]
    abel
  · simp [reconstruct, map_add, map_sub]
    abel

theorem reconstruct_solves_iff (b : R × S) (z : V × LinearMap.ker e.pivot) :
    e.original (e.reconstruct b z) = b ↔ e.reduced z = e.transport b := by
  rw [← sub_eq_zero, e.reconstruct_residual, sub_eq_zero]

variable [AddCommGroup Z] [Module K Z]

def reducedTarget (removed : U →ₗ[K] Z) (target : V →ₗ[K] Z) : V × LinearMap.ker e.pivot →ₗ[K] Z :=
  (target - removed.comp (e.lift.comp e.upper)).coprod (removed.comp (LinearMap.ker e.pivot).subtype)

def liftTargetFactor (removed : U →ₗ[K] Z) (factor : R × S →ₗ[K] Z) : R × S →ₗ[K] Z :=
  ((removed.comp e.lift).coprod 0) + factor.comp e.transport

theorem target_decomposition (removed : U →ₗ[K] Z) (target : V →ₗ[K] Z) (x : U × V) :
    (removed.coprod target) x =
      removed (e.lift (e.original x).1) + e.reducedTarget removed target (e.carry x) := by
  simp [reducedTarget, carry, LinearMap.coprod_apply, map_add, map_sub]
  abel

/-- A factor checked in the reduced equations pulls back to the original residual. -/
theorem target_factor_lifts {removed : U →ₗ[K] Z} {target : V →ₗ[K] Z} {factor : R × S →ₗ[K] Z}
    (checked : factor.comp e.reduced = e.reducedTarget removed target) :
    (e.liftTargetFactor removed factor).comp e.original = removed.coprod target := by
  apply LinearMap.ext
  intro x
  simp only [liftTargetFactor, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coprod_apply,
    LinearMap.zero_apply, add_zero]
  rw [← e.reduced_carry]
  change removed (e.lift (e.original x).1) + (factor.comp e.reduced) (e.carry x) = _
  rw [checked]
  exact (e.target_decomposition removed target x).symm

end Elimination

end Max.SingularElimination

/-- info: 'Max.SingularElimination.Elimination.reconstruct_solves_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularElimination.Elimination.reconstruct_solves_iff

/-- info: 'Max.SingularElimination.Elimination.target_factor_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularElimination.Elimination.target_factor_lifts
