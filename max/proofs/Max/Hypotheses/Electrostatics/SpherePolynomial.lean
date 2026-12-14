import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Algebra.Operations

/-! # Ambient degree and spherical samples

Use products of affine functions so that constants pad the degree.
Only the restriction to the unit sphere has to be determined by the nodes.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section
open scoped Pointwise

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m n : ℕ} {f g : V → ℝ}

variable (V) in
def affine : Submodule ℝ (V → ℝ) where
  carrier := {f | ∃ (c : ℝ) (l : V →ₗ[ℝ] ℝ), ∀ x, f x = c + l x}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨c, l, hf⟩ ⟨d, k, hg⟩
    exact ⟨c + d, l + k, fun x => by simp [hf, hg, add_add_add_comm]⟩
  smul_mem' := by
    rintro r f ⟨c, l, hf⟩
    exact ⟨r * c, r • l, fun x => by simp [hf, mul_add]⟩

variable (V) in
def space (n : ℕ) : Submodule ℝ (V → ℝ) := affine V ^ n

def Unisolvent (p : ι → V) (n : ℕ) : Prop :=
  ∀ f ∈ space V n, (∀ i, f (p i) = 0) → ∀ a, ‖a‖ = 1 → f a = 0

theorem mem_affine : f ∈ affine V ↔ ∃ (c : ℝ) (l : V →ₗ[ℝ] ℝ), ∀ x, f x = c + l x := Iff.rfl

theorem space_one : space V 1 = affine V := pow_one _

theorem mono (h : m ≤ n) : space V m ≤ space V n :=
  pow_le_pow_right' (Submodule.one_le.mpr (mem_affine.mpr ⟨1, 0, by simp⟩)) h

theorem const_mem (c : ℝ) : (fun _ : V => c) ∈ space V n := by
  apply mono (Nat.zero_le n)
  rw [space, pow_zero]
  exact Submodule.mem_one.mpr ⟨c, rfl⟩

theorem mul_mem (hf : f ∈ space V m) (hg : g ∈ space V n) : f * g ∈ space V (m + n) := by
  rw [space, pow_add]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ space V m) (k : ℕ) : f ^ k ∈ space V (m * k) := by
  rw [space, pow_mul]
  exact Submodule.pow_mem_pow _ hf k

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
