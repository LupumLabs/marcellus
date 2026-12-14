import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Max.Remeshing.PhysicalComplement

/-! Exact controls for the physical complement under a changed mass. -/

namespace Max.PhysicalComplementRegressions

open Matrix Max.MixedPairing Max.PhysicalComplement

set_option autoImplicit false

private abbrev Square := Matrix (Fin 2) (Fin 2) ℝ

private def projector (cross : ℝ) : Square := !![1, cross; 0, 0]

private def mass (cross diagonal : ℝ) : Square := !![1, cross; cross, diagonal]

private theorem range_checks (cross : ℝ) :
    projector 0 * projector cross = projector cross ∧
      projector cross * projector 0 = projector 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two]

private theorem physical_adjoint : (projector 0)ᵀ * 1 = (1 : Square) * projector 0 := by
  rw [Matrix.mul_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem approximate_adjoint (cross diagonal : ℝ) :
    (projector cross)ᵀ * mass cross diagonal = mass cross diagonal * projector cross := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projector, mass, Matrix.mul_apply, Fin.sum_univ_two]

private theorem gradient_gram (cross diagonal : ℝ) :
    (projector 0)ᵀ * mass cross diagonal * projector 0 = (projector 0)ᵀ * (1 : Square) * projector 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projector, mass, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mass_energy (cross diagonal : ℝ) (e : Fin 2 → ℝ) :
    energy (mass cross diagonal) e =
      (e 0 + cross * e 1) ^ 2 + (diagonal - cross ^ 2) * (e 1) ^ 2 := by
  norm_num [mass, energy, mixed, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private theorem mass_positive (cross diagonal : ℝ) (margin : cross ^ 2 < diagonal) :
    (mass cross diagonal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · change (mass cross diagonal)ᵀ = mass cross diagonal
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro e nonzero
    rw [star_trivial]
    change 0 < energy (mass cross diagonal) e
    rw [mass_energy]
    by_cases second : e 1 = 0
    · have first : e 0 ≠ 0 := by
        intro zero
        apply nonzero
        funext j
        fin_cases j
        · exact zero
        · exact second
      simpa only [second, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
        sq_pos_of_ne_zero first
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr margin) (sq_pos_of_ne_zero second))

private theorem cross_sq_lt_one (cross : ℝ) (cross_positive : 0 < cross)
    (cross_lt_one : cross < 1) : cross ^ 2 < 1 := by
  nlinarith only [cross_lt_one, mul_pos cross_positive (sub_pos.mpr cross_lt_one)]

private theorem one_positive : (1 : Square).PosDef := by
  have identity : mass 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mass]
  rw [← identity]
  exact mass_positive _ _ (by norm_num)

private theorem one_energy (e : Fin 2 → ℝ) :
    energy (1 : Square) e = (e 0) ^ 2 + (e 1) ^ 2 := by
  simp [mixed, dotProduct, Fin.sum_univ_two, pow_two]

private theorem one_nonnegative : QuadraticNonnegative (1 : Square) := by
  intro e
  rw [one_energy]
  positivity

private theorem full_mass_defect (cross : ℝ) :
    UniformBound (mass cross 1 - 1) 1 1 (cross ^ 2) := by
  intro i e
  have action : mixed (mass cross 1 - 1) i e = cross * (i 0 * e 1 + i 1 * e 0) := by
    norm_num [mass, mixed, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [action, one_energy, one_energy]
  have inner : (i 0 * e 1 + i 1 * e 0) ^ 2 ≤
      ((i 0) ^ 2 + (i 1) ^ 2) * ((e 0) ^ 2 + (e 1) ^ 2) := by
    nlinarith only [sq_nonneg (i 0 * e 0 - i 1 * e 1)]
  convert mul_le_mul_of_nonneg_left inner (sq_nonneg cross) using 1 <;> ring

private theorem cross_bound (cross diagonal : ℝ) :
    let p := projector 0
    let q := 1 - p
    UniformBound (pᵀ * (mass cross diagonal - 1) * q) (pᵀ * (1 : Square) * p)
      (qᵀ * (1 : Square) * q) (cross ^ 2) := by
  dsimp only
  intro i e
  norm_num [projector, mass, energy, mixed, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring_nf
  exact le_rfl

private theorem complement_unit_energy :
    energy (1 : Square) ((1 - projector 0) *ᵥ ![0, 1]) = 1 := by
  have projected : projector 0 *ᵥ ![0, 1] = 0 := by
    funext j
    fin_cases j <;> norm_num [projector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [sub_mulVec, one_mulVec, projected, sub_zero, one_energy]
  norm_num

private theorem error_unit_energy (cross : ℝ) :
    energy (1 : Square) (((1 - projector cross) - (1 - projector 0)) *ᵥ ![0, 1]) =
      cross ^ 2 := by
  norm_num [one_energy, projector, sub_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Arbitrarily small symmetric mass defects can produce nonzero true
gradient leakage, even though the applied complement is exactly orthogonal
in its positive mass. The unit complementary input attains the cross bound. -/
theorem small_mass_defect_breaks_physical_orthogonality (cross : ℝ)
    (cross_positive : 0 < cross) (cross_lt_one : cross < 1) :
    let p := projector 0
    let applied := projector cross
    let approximate := mass cross 1
    let q := 1 - p
    let d := (1 - applied) - q
    (1 : Square).PosDef ∧ approximate.PosDef ∧
      UniformBound (approximate - 1) 1 1 (cross ^ 2) ∧
      p * applied = applied ∧ applied * p = p ∧
      appliedᵀ * approximate = approximate * applied ∧ pᵀ * (1 - applied) ≠ 0 ∧
      EnergyLe (dᵀ * (1 : Square) * d) (cross ^ 2 • (qᵀ * (1 : Square) * q)) ∧
      energy (1 : Square) (q *ᵥ ![0, 1]) = 1 ∧ energy (1 : Square) (d *ᵥ ![0, 1]) = cross ^ 2 := by
  dsimp only
  obtain ⟨physical_fixes, applied_fixes⟩ := range_checks cross
  have checked := complement_error_energy_bound 1 1 (mass cross 1) (projector 0)
    (projector cross) 1 (cross ^ 2) physical_fixes applied_fixes physical_adjoint
    (approximate_adjoint cross 1) one_nonnegative one_nonnegative zero_lt_one (sq_nonneg _)
    (by rw [one_smul, gradient_gram]; exact fun _ => le_rfl) (cross_bound cross 1)
  refine ⟨one_positive, mass_positive _ _ (cross_sq_lt_one _ cross_positive cross_lt_one),
    full_mass_defect cross, physical_fixes, applied_fixes, approximate_adjoint cross 1, ?_, ?_,
    complement_unit_energy, error_unit_energy cross⟩
  · intro zero
    have entry := congrArg (fun a : Square => a 0 1) zero
    norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two] at entry
    linarith only [entry, cross_positive]
  · simpa only [one_pow, div_one] using checked

/-- An exact positive gradient Gram and common gradient range allow
arbitrarily large true complement error without a cross bound. Both
projectors are orthogonal in their respective positive masses. -/
theorem same_range_without_cross_control_unbounded (boundSq : ℝ) :
    ∃ cross : ℝ,
      let p := projector 0
      let applied := projector cross
      let approximate := mass cross (1 + cross ^ 2)
      let q := 1 - p
      let d := (1 - applied) - q
      (1 : Square).PosDef ∧ approximate.PosDef ∧
        p * applied = applied ∧ applied * p = p ∧
        pᵀ * 1 = (1 : Square) * p ∧ appliedᵀ * approximate = approximate * applied ∧
        pᵀ * (1 : Square) * p = pᵀ * approximate * p ∧
        energy (1 : Square) (q *ᵥ ![0, 1]) = 1 ∧
        boundSq < energy (1 : Square) (d *ᵥ ![0, 1]) := by
  let cross := |boundSq| + 1
  obtain ⟨physical_fixes, applied_fixes⟩ := range_checks cross
  refine ⟨cross, one_positive, mass_positive _ _ (by linarith), physical_fixes, applied_fixes,
    physical_adjoint, approximate_adjoint _ _, (gradient_gram _ _).symm, complement_unit_energy, ?_⟩
  rw [error_unit_energy]
  nlinarith only [le_abs_self boundSq, abs_nonneg boundSq, sq_nonneg |boundSq|]

/-- The mass defect and the approximate complementary field are fixed while
scaling the gradient in its fixed range. With unit scalar mass, the physical
scalar differential is unbounded, even though the approximate differential is zero. -/
theorem fixed_mass_defect_does_not_bound_scalar_differential (cross : ℝ)
    (cross_positive : 0 < cross) (cross_lt_one : cross < 1) :
    let approximate := mass cross 1
    let field : Fin 2 → ℝ := ![-cross, 1]
    approximate.PosDef ∧ UniformBound (approximate - 1) 1 1 (cross ^ 2) ∧
      ∀ bound : ℝ, ∃ gradient : Matrix (Fin 2) (Fin 1) ℝ,
        0 < gradient 0 0 ∧ gradient 1 0 = 0 ∧
        (gradientᵀ * approximate) *ᵥ field = 0 ∧ bound < |(gradientᵀ *ᵥ field) 0| := by
  dsimp only
  refine ⟨mass_positive _ _ (cross_sq_lt_one _ cross_positive cross_lt_one), full_mass_defect _, ?_⟩
  intro bound
  let scale := (|bound| + 1) / cross
  let gradient : Matrix (Fin 2) (Fin 1) ℝ := !![scale; 0]
  have scale_positive : 0 < scale := div_pos (by positivity) cross_positive
  refine ⟨gradient, scale_positive, rfl, ?_, ?_⟩
  · funext j
    fin_cases j
    norm_num [gradient, mass, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have physical_differential : (gradientᵀ *ᵥ ![-cross, 1]) 0 = -(scale * cross) := by
      norm_num [gradient, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have scaled : scale * cross = |bound| + 1 := div_mul_cancel₀ _ cross_positive.ne'
    rw [physical_differential, scaled, abs_neg, abs_of_nonneg (by positivity : 0 ≤ |bound| + 1)]
    linarith only [le_abs_self bound]

end Max.PhysicalComplementRegressions

/-- info: 'Max.PhysicalComplementRegressions.small_mass_defect_breaks_physical_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplementRegressions.small_mass_defect_breaks_physical_orthogonality

/-- info: 'Max.PhysicalComplementRegressions.same_range_without_cross_control_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplementRegressions.same_range_without_cross_control_unbounded

/-- info: 'Max.PhysicalComplementRegressions.fixed_mass_defect_does_not_bound_scalar_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplementRegressions.fixed_mass_defect_does_not_bound_scalar_differential
