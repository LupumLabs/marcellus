import Max.Heat.BranchHeatDropFiber
import Max.Heat.BranchHeatRealControls

/-! End-to-end evidence for the isolated physical singleton at heat one eighth. -/

namespace Max.BranchHeatDropFiber.Regressions

open BranchHeatDropFiber (build)
open BranchHeatFiberEvidence (CandidateKey Evidence check positiveCompliance)
open BranchHeatQuadraticOracle (Coefficients Pair Radicand)
open BranchHeatRealDecision (Limit Query)
open BranchHeatRealProjection (Domain heat)
open BranchHeatRealProjection.Controls (exactPowers exactPowers_real_fit)
open BranchHeatVirtualSubstitution (Candidate Quad RootChoice accepts accepts_sgn feasibleAt orientation sgn)
open BranchHeatVirtualSubstitution.Param
open Polynomial
open private atoms_iff pair threshold affine from Max.Heat.BranchHeatDropFiber
open private checkConstant origin position resolve seedEntries selectorKey from Max.Heat.BranchHeatFiberEvidence
open private unitScale from Max.Heat.BranchHeatRealControls

set_option autoImplicit false

noncomputable section

private def two : Radicand := ⟨2, by decide⟩
private def retained : Pair two := ⟨0, 1 / 4⟩
private def drop : ℝ := Real.sqrt (1 / 8)
private def eighth : Limit := ⟨1 / 8, by norm_num⟩

private theorem drop_sq : drop ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)

@[simp] private theorem value_X (z : ℝ) : value z (X : ℚ[X]) = z := by simp [value]

private def sectionPolynomial : Column :=
  ⟨C 8 * X ^ 2 - C 1, (natDegree_sub_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp))⟩

private theorem bracket_checked : retained.matchesSection (Coefficients.ofColumn sectionPolynomial) (1 / 4) (1 / 2) =
    true := by
  have coefficients : Coefficients.ofColumn sectionPolynomial = ⟨-1, 0, 8, 0, 0⟩ := by
    norm_num [Coefficients.ofColumn, sectionPolynomial, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]
  rw [coefficients]
  decide +kernel

private theorem bracket_unique (x : ℝ)
    (root : (((1 / 4 : ℚ) : ℝ) < x ∧ x < ((1 / 2 : ℚ) : ℝ)) ∧
      value x sectionPolynomial.val = 0) : x = drop := by
  have lower : (0 : ℝ) ≤ x := by linarith [root.1.1]
  have eqn := root.2
  norm_num [sectionPolynomial] at eqn
  apply (sq_eq_sq₀ lower (Real.sqrt_nonneg (1 / 8))).mp
  change x ^ 2 = drop ^ 2
  rw [drop_sq]
  linarith only [eqn]

private theorem section_oracle : retained.oracle = actual drop :=
  retained.oracle_of_unique_root sectionPolynomial (1 / 4) (1 / 2) drop bracket_unique bracket_checked

private theorem positiveUpper (j : Fin 3) : 0 < (exactPowers.reading j).upper := by
  fin_cases j
  · change (0 : ℚ) < 1
    norm_num
  · change (0 : ℚ) < 9 / 8
    norm_num
  · change (0 : ℚ) < 19 / 16
    norm_num

private def atMostFiber := build exactPowers (.atMost eighth) positiveUpper
private def aboveFiber := build exactPowers (.above eighth) positiveUpper

-- Geometry occupies three slots, followed by row-major ordered pair atoms.
private def point : CandidateKey := ⟨8, .quadratic false, .point⟩
private def seed : Requirement := pair exactPowers.scale (exactPowers.reading 1) (exactPowers.reading 2)
private def selector : Selector := .quadratic seed.q false false

private theorem point_resolves : resolve atMostFiber.atoms point = some selector := by
  have atIndex : atMostFiber.atoms[8]? = some seed := rfl
  have nonzero : seed.q.a ≠ 0 := by
    change ((9 / 8 : ℚ) - 19 / 16) * 2 * 6 ≠ 0
    norm_num
  simp only [resolve, point, atIndex, Option.bind_some]
  simp [seedEntries, selectors, nonzero, selectorKey, position, selector]

private theorem seed_specialize : seed.q.specialize drop = ⟨-(3 / 4), -(1 / 2), 7 / 16⟩ := by
  let h : ℚ := 9 / 8 - 19 / 16
  change (⟨((h * 2 * 6 : ℚ) : ℝ), value drop (C (h * (2 + 6))),
    value drop (C h - C (1 * (2 - 6)) * X ^ 2)⟩ : Quad) = _
  norm_num [h, drop_sq]

private theorem point_enabled : (RootChoice.quadratic (seed.q.specialize drop) false).enabled := by
  norm_num [seed_specialize, RootChoice.enabled, Quad.disc]

private theorem point_coord : (RootChoice.quadratic (seed.q.specialize drop) false).coord = 1 / 2 := by
  norm_num [seed_specialize, RootChoice.coord, orientation, Quad.disc]

private theorem bitSign (strict : Bool) (x : ℝ) :
    acceptBit strict (sgn x) = true ↔ (if strict then x < 0 else x ≤ 0) := by
  rw [← accepts_sgn]
  cases strict <;> cases sgn x <;> simp [acceptBit, accepts]

/-- The closed heat threshold keeps the quadratic point at compliance one half. -/
theorem singleton_atMost_fit : check atMostFiber retained.oracle (.fit point) = .fit := by
  rw [section_oracle]
  simp only [check, point_resolves]
  have guard : selector.guard (actual drop) := (guard_correct selector drop).mpr point_enabled
  have physical : Domain (1 / 2) drop ∧ exactPowers.Fits (1 / 2) drop 1 ∧
      heat exactPowers.scale drop = 1 / 8 := exactPowers_real_fit
  have feasible : feasibleAt (atMostFiber.atoms.map (fun p => p.specialize drop)) (1 / 2) :=
    (atoms_iff exactPowers (.atMost eighth) positiveUpper (1 / 2) drop).mpr
      ⟨physical.1, (exactPowers.projected_iff physical.1).mpr ⟨1, physical.2.1⟩,
        by norm_num [Query.allows, eighth, physical.2.2]⟩
  have allAtoms : ∀ p ∈ atMostFiber.atoms, acceptBit p.strict (selector.test (actual drop) p.q) = true := by
    intro p hp
    rw [test_correct _ _ guard]
    change acceptBit p.strict ((RootChoice.quadratic (seed.q.specialize drop) false).signAt _) = true
    rw [RootChoice.signAt_correct _ point_enabled, point_coord, bitSign]
    exact feasible (p.specialize drop) (List.mem_map_of_mem hp)
  simp [guard, List.all_eq_true.mpr allAtoms]

private def strictThreshold : Requirement :=
  (threshold exactPowers.scale (.above eighth)).head (by simp [threshold])

/-- The strict heat threshold at the same drop is refuted by its zero constant. -/
theorem singleton_above_excluded : check aboveFiber retained.oracle (.constantRefutation 15) = .excluded := by
  have atIndex : aboveFiber.atoms[15]? = some strictThreshold := rfl
  rw [section_oracle]
  simp only [check, checkConstant, atIndex]
  norm_num [strictThreshold, threshold, affine, eighth, origin, Selector.test, Selector.code,
    Expression.run, linearCode, actual, linCol, positiveCompliance, exactPowers, unitScale, drop_sq,
    acceptBit]

end

end Max.BranchHeatDropFiber.Regressions
