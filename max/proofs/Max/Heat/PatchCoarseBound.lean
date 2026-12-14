import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Max.Frontiers.MixedPairing

/-! Retained and omitted feasible modes in the supported-test patch kernel. -/

namespace Max.PatchCoarseBound

open Matrix Max.MixedPairing

set_option autoImplicit false

variable {U T : Type*} [Fintype U]

/-- The two-by-two comparison for the nonnegative graph lengths of the two
components. The determinant test allows zero diagonal slack and equality. -/
theorem two_component_bound {a b c target x y : ℝ}
    (retainedSlack : a ≤ target) (omittedSlack : b ≤ target) (couplingNonneg : 0 ≤ c)
    (determinant : c ^ 2 ≤ (target - a) * (target - b)) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x ^ 2 + 2 * c * x * y + b * y ^ 2 ≤ target * (x ^ 2 + y ^ 2) := by
  have ha := sub_nonneg.mpr retainedSlack
  have hb := sub_nonneg.mpr omittedSlack
  have hc : c ≤ √(target - a) * √(target - b) := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_sq couplingNonneg]
    exact Real.sqrt_le_sqrt determinant
  have cross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx) hy
  have square := sq_nonneg (√(target - a) * x - √(target - b) * y)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at square
  linarith only [cross, square]

/-- These three scalar checks are also necessary for the comparison on *all*
nonnegative length pairs. Component estimates for an actual patch may be loose. -/
theorem two_component_bound_iff {a b c target : ℝ} (couplingNonneg : 0 ≤ c) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      a * x ^ 2 + 2 * c * x * y + b * y ^ 2 ≤ target * (x ^ 2 + y ^ 2)) ↔
      a ≤ target ∧ b ≤ target ∧ c ^ 2 ≤ (target - a) * (target - b) := by
  constructor
  · intro bound
    have retained := bound 1 0 zero_le_one le_rfl
    have omitted := bound 0 1 le_rfl zero_le_one
    have polynomial (x : ℝ) :
        0 ≤ (target - a) * (x * x) + (-2 * c) * x + (target - b) := by
      have upper := bound |x| 1 (abs_nonneg x) zero_le_one
      rw [sq_abs] at upper
      have signed := mul_le_mul_of_nonneg_left (le_abs_self x) (mul_nonneg zero_le_two couplingNonneg)
      linarith only [upper, signed]
    have determinant := discrim_le_zero polynomial
    unfold discrim at determinant
    exact ⟨by simpa using retained, by simpa using omitted, by linarith only [determinant]⟩
  · rintro ⟨ha, hb, det⟩ x y hx hy
    exact two_component_bound ha hb couplingNonneg det hx hy

/-- The retained and omitted subspaces together span exactly the feasible
patch kernel. Their graph energies add when the two components are orthogonal.
No uniqueness of the decomposition or positive definiteness is required. -/
structure FeasibleSplit (graph : Matrix U U ℝ) (rows : Matrix T U ℝ)
    (retained omitted : Submodule ℝ (U → ℝ)) : Prop where
  kernel : ∀ q, rows *ᵥ q = 0 ↔ ∃ v ∈ retained, ∃ e ∈ omitted, q = v + e
  orthogonal : ∀ v ∈ retained, ∀ e ∈ omitted, mixed graph v e = 0

/-- The cut bound holds on every supported-test kernel vector when both
component energies and their signed cut coupling pass the scalar comparison. -/
theorem energy_le_on_kernel_of_split (graph cut : Matrix U U ℝ) (rows : Matrix T U ℝ)
    (retained omitted : Submodule ℝ (U → ℝ)) {a b c target : ℝ}
    (graphSymmetric : graph.IsSymm) (cutSymmetric : cut.IsSymm)
    (graphNonnegative : QuadraticNonnegative graph)
    (split : FeasibleSplit graph rows retained omitted)
    (retainedCut : ∀ v ∈ retained, energy cut v ≤ a * energy graph v)
    (omittedCut : ∀ e ∈ omitted, energy cut e ≤ b * energy graph e)
    (coupling : ∀ v ∈ retained, ∀ e ∈ omitted,
      |mixed cut v e| ≤ c * √(energy graph v) * √(energy graph e))
    (retainedSlack : a ≤ target) (omittedSlack : b ≤ target) (couplingNonneg : 0 ≤ c)
    (determinant : c ^ 2 ≤ (target - a) * (target - b)) :
    ∀ q, rows *ᵥ q = 0 → energy cut q ≤ target * energy graph q := by
  intro q hq
  obtain ⟨v, hv, e, he, rfl⟩ := (split.kernel q).mp hq
  have comparison := two_component_bound retainedSlack omittedSlack couplingNonneg determinant
    (Real.sqrt_nonneg (energy graph v)) (Real.sqrt_nonneg (energy graph e))
  rw [Real.sq_sqrt (graphNonnegative v), Real.sq_sqrt (graphNonnegative e)] at comparison
  have cross := (le_abs_self _).trans (coupling v hv e he)
  rw [energy_add_of_isSymm cut cutSymmetric, energy_add_of_isSymm graph graphSymmetric,
    split.orthogonal v hv e he,
    mul_zero, add_zero]
  linarith only [retainedCut v hv, omittedCut e he, cross, comparison]

end Max.PatchCoarseBound

/-- info: 'Max.PatchCoarseBound.two_component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBound.two_component_bound

/-- info: 'Max.PatchCoarseBound.two_component_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBound.two_component_bound_iff

/-- info: 'Max.PatchCoarseBound.energy_le_on_kernel_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBound.energy_le_on_kernel_of_split
