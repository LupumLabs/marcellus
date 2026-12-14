import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Linarith

/-! # The rational implicit row producer

The resolvent of a rational row-stochastic matrix at a rational damping factor in
`[0,1)` has rational stochastic rows. A finite minimum principle proves both
invertibility and preservation of the nonnegative cone.
-/

namespace Max.ImplicitEulerRows

open scoped BigOperators Matrix
set_option autoImplicit false

/-- Common-denominator rational forward rows and the damping fraction `a / b`. -/
structure Input (I : Type*) [Fintype I] where
  mass : Matrix I I ℕ
  den : I → ℕ
  den_pos : ∀ i, 0 < den i
  mass_sum : ∀ i, ∑ j, mass i j = den i
  a : ℕ
  b : ℕ
  damping_lt : a < b

namespace Input

variable {I : Type*} [Fintype I] (p : Input I)

def gamma : ℚ := p.a / (p.b : ℚ)

def weight : Matrix I I ℚ := fun i j => p.mass i j / (p.den i : ℚ)

theorem b_pos : 0 < p.b := Nat.zero_lt_of_lt p.damping_lt

theorem gamma_nonneg : 0 ≤ p.gamma := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gamma_lt_one : p.gamma < 1 :=
  (div_lt_one (by exact_mod_cast p.b_pos)).2 (by exact_mod_cast p.damping_lt)

variable [DecidableEq I]

theorem weight_stochastic : p.weight ∈ Matrix.rowStochastic ℚ I := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  refine ⟨fun i j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro i
  simp only [weight, ← Finset.sum_div, ← Nat.cast_sum, p.mass_sum]
  exact div_self (by exact_mod_cast (p.den_pos i).ne')

/-- The matrix of the normalized rational coefficient equation. -/
def system : Matrix I I ℚ := 1 - p.gamma • p.weight

/-- A negative minimum cannot give a nonnegative right-hand side. -/
private theorem nonneg_of_system_mulVec (x : I → ℚ) (hx : ∀ k, 0 ≤ (p.system *ᵥ x) k)
    (i : I) : 0 ≤ x i := by
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_min_image x ⟨i, Finset.mem_univ i⟩
  have avg : x m ≤ (p.weight *ᵥ x) m := by
    calc
      x m = (∑ k, p.weight m k) * x m := by
        rw [Matrix.sum_row_of_mem_rowStochastic p.weight_stochastic, one_mul]
      _ = ∑ k, p.weight m k * x m := Finset.sum_mul _ _ _
      _ ≤ ∑ k, p.weight m k * x k := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hm k hk)
          (Matrix.nonneg_of_mem_rowStochastic p.weight_stochastic)
  have nonneg := hx m
  simp only [system, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at nonneg
  have chain := mul_le_mul_of_nonneg_left avg p.gamma_nonneg
  have prod : 0 ≤ (1 - p.gamma) * x m := by linarith only [nonneg, chain]
  exact (nonneg_of_mul_nonneg_right prod (sub_pos.mpr p.gamma_lt_one)).trans (hm i (Finset.mem_univ i))

theorem system_injective : Function.Injective p.system.mulVec := by
  intro x y h
  have order (u v : I → ℚ) (h' : p.system *ᵥ u = p.system *ᵥ v) (i : I) : v i ≤ u i := by
    have nonneg (k : I) : 0 ≤ (p.system *ᵥ (u - v)) k := by
      rw [Matrix.mulVec_sub, h', sub_self]
      exact le_rfl
    exact sub_nonneg.mp (p.nonneg_of_system_mulVec (u - v) nonneg i)
  exact funext fun i => le_antisymm (order y x h.symm i) (order x y h i)

theorem system_det_unit : IsUnit p.system.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp p.system_injective)

/-- Exact rational coefficients for all implicit rows. -/
noncomputable def coefficients : Matrix I I ℚ := (1 - p.gamma) • p.system⁻¹

theorem coefficients_left : p.system * p.coefficients = (1 - p.gamma) • 1 := by
  rw [coefficients, Matrix.mul_smul, Matrix.mul_nonsing_inv _ p.system_det_unit]

theorem coefficients_right : p.coefficients * p.system = (1 - p.gamma) • 1 := by
  rw [coefficients, Matrix.smul_mul, Matrix.nonsing_inv_mul _ p.system_det_unit]

/-- The right equation uniquely identifies the generated rows. -/
theorem coefficients_unique {V : Matrix I I ℚ}
    (h : V * p.system = (1 - p.gamma) • 1) : V = p.coefficients := by
  rw [← p.coefficients_right] at h
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ p.system_det_unit] using
    congrArg (· * p.system⁻¹) h

theorem coefficients_left_unique {V : Matrix I I ℚ}
    (h : p.system * V = (1 - p.gamma) • 1) : V = p.coefficients := by
  rw [← p.coefficients_left] at h
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ p.system_det_unit] using
    congrArg (p.system⁻¹ * ·) h

theorem coefficients_right_entry (i j : I) :
    p.coefficients i j - p.gamma * ∑ k, p.coefficients i k * p.weight k j =
      if j = i then 1 - p.gamma else 0 := by
  have h := p.coefficients_right
  rw [system, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
  have entry := congrArg (fun V : Matrix I I ℚ => V i j) h
  by_cases e : j = i <;> simpa [Matrix.mul_apply, e, Ne.symm, Matrix.one_apply] using entry

theorem coefficients_stochastic : p.coefficients ∈ Matrix.rowStochastic ℚ I := by
  apply Matrix.mem_rowStochastic.mpr
  constructor
  · intro i j
    apply p.nonneg_of_system_mulVec (fun k => p.coefficients k j) _ i
    intro k
    change 0 ≤ (p.system * p.coefficients) k j
    rw [p.coefficients_left]
    by_cases h : k = j <;> simp [h, sub_nonneg.mpr p.gamma_lt_one.le]
  · apply p.system_injective
    rw [Matrix.mulVec_mulVec, p.coefficients_left, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [system, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.one_vecMul_of_mem_rowStochastic p.weight_stochastic, sub_smul, one_smul]

theorem coefficients_exists_unique :
    ∃! V : Matrix I I ℚ, V ∈ Matrix.rowStochastic ℚ I ∧
      p.system * V = (1 - p.gamma) • 1 ∧ V * p.system = (1 - p.gamma) • 1 :=
  ⟨p.coefficients, ⟨p.coefficients_stochastic, p.coefficients_left, p.coefficients_right⟩,
    fun _ h => p.coefficients_unique h.2.2⟩

theorem coefficients_of_zero (ha : p.a = 0) : p.coefficients = 1 := by
  simp [coefficients, system, gamma, ha]

/-- A sparse row and a full sparse matrix require at most `n` and `n²`
nonzero coefficients, respectively, where `n` counts the forward pieces. -/
theorem coefficients_support_size :
    (∀ i, (Finset.univ.filter fun j => p.coefficients i j ≠ 0).card ≤ Fintype.card I) ∧
    (Finset.univ.filter fun ij : I × I => p.coefficients ij.1 ij.2 ≠ 0).card ≤
      Fintype.card I ^ 2 := by
  constructor
  · intro i
    exact Finset.card_le_univ _
  · simpa [Fintype.card_prod, pow_two] using
      Finset.card_le_univ (Finset.univ.filter fun ij : I × I => p.coefficients ij.1 ij.2 ≠ 0)

end Input
end Max.ImplicitEulerRows

/-- info: 'Max.ImplicitEulerRows.Input.coefficients_exists_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.coefficients_exists_unique

/-- info: 'Max.ImplicitEulerRows.Input.coefficients_right_entry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.coefficients_right_entry

/-- info: 'Max.ImplicitEulerRows.Input.coefficients_support_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.coefficients_support_size
