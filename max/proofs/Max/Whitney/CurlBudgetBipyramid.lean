import Max.Whitney.CurlBudgetBipyramidData
import Max.Whitney.CurlBudgetReplay

/-! Extracted curl-budget verdicts on the signed axial bipyramid.
Every work row and every metric Gram entry is bound to the physical real problem. -/

namespace Max.CurlBudgetBipyramid

open Aeneas Aeneas.Std Result
open MaxCurlBudgetSource
open MaxCurlBudgetSource.curl_budget.kernel (Threshold)
open CurlBudgetBipyramidData CurlBudgetReplay CurlBudgetScans

set_option autoImplicit false
set_option maxRecDepth 4096

def upper : Threshold := ⟨49#u32, 4#u32⟩
def lower : Threshold := ⟨9#u32, 1#u32⟩

theorem registered : Registered columns work metric := by
  constructor <;> decide +kernel

private theorem scan_accepts {run : Result (Option Usize)} {limit : Nat} {pass : Nat → Prop}
    (scan : ∃ out, run = ok out ∧ FirstMismatch limit pass out)
    (checks : ∀ i : Fin limit, pass i.val) : run = ok none := by
  obtain ⟨out, ran, facts⟩ := scan
  cases out with
  | none => exact ran
  | some i => exact False.elim (facts.2.1 (checks ⟨i.val, facts.1⟩))

private theorem primal_work_rows :
    work_curl.kernel.first_primal_mismatch columns work.coefficients work.rhs primal.edge_numerators
      (UScalar.cast .U64 primal.denominator) = ok none := by
  apply scan_accepts (first_primal_mismatch_spec _ _ _ _ _ (by decide) (by decide) (by decide))
  decide +kernel

private theorem image_rows (x : Slice I64) (p : Slice I32)
    (layout : metric.coefficients.length = p.length * columns.val) (shape : x.length = columns.val)
    (checks : ∀ i : Fin p.length, rowPairing columns metric.coefficients x i = entry32 p i) :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients x p = ok none :=
  scan_accepts (first_image_mismatch_spec _ _ _ _ registered.width layout shape) checks

private theorem primal_image :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients primal.edge_numerators
      primal.curl_numerators = ok none := by
  apply image_rows <;> decide +kernel

private theorem adjoint_image :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients adjoint.lift
      adjoint.curl_image = ok none := by
  apply image_rows <;> decide +kernel

private theorem adjoint_columns :
    curl_budget.kernel.first_unbalanced_column columns work.coefficients metric.coefficients
      metric.weights adjoint.curl_image adjoint.work_multipliers = ok none := by
  apply scan_accepts (first_unbalanced_column_spec _ _ _ _ _ _ (by decide) (by decide)
    (by decide) (by decide) (by decide))
  decide +kernel

private theorem image_score (p : Slice I32) (expected : I128)
    (shape : metric.weights.length = p.length) (value : energy metric.weights p = expected.val) :
    curl_budget.kernel.metric_dot p 0#usize 1#usize metric.weights p = ok expected := by
  obtain ⟨out, ran, val, _⟩ := energy_spec metric.weights p registered.curlBound shape
  exact (IScalar.eq_of_val_eq (val.trans value) : out = expected) ▸ ran

private theorem primal_score :
    curl_budget.kernel.metric_dot primal.curl_numerators 0#usize 1#usize metric.weights
      primal.curl_numerators = ok 10851322204800#i128 := by
  apply image_score <;> decide +kernel

private theorem adjoint_score :
    curl_budget.kernel.metric_dot adjoint.curl_image 0#usize 1#usize metric.weights
      adjoint.curl_image = ok 24911208#i128 := by
  apply image_score <;> decide +kernel

private theorem adjoint_pairing :
    work_curl.kernel.dot work.rhs 0#usize 1#usize adjoint.work_multipliers = ok 23760#i128 := by
  obtain ⟨out, ran, val⟩ := WorkCurlArithmetic.dot_spec work.rhs 0#usize 1#usize
    adjoint.work_multipliers (by decide) (by
      intro i hi
      change i < 2 at hi
      change 0 + i * 1 < 2
      simpa using hi)
  have h : out = 23760#i128 := IScalar.eq_of_val_eq (val.trans (by decide +kernel))
  exact h ▸ ran

/-- Both the upper squared budget and equality at the minimum accept the primal. -/
theorem primal_verdicts :
    curl_budget.kernel.primal_failure columns work metric primal upper = ok none ∧
    curl_budget.kernel.primal_failure columns work metric primal minimum = ok none := by
  constructor <;>
    simp only [curl_budget.kernel.primal_failure, lift, bind_tc_ok, primal_work_rows, primal_image,
      primal_score] <;> rfl

/-- Nine is strictly below the lower bound. Equality returns the non-exclusion diagnostic. -/
theorem adjoint_verdicts :
    curl_budget.kernel.adjoint_failure columns work metric adjoint lower = ok none ∧
    curl_budget.kernel.adjoint_failure columns work metric adjoint minimum =
      ok (some .DoesNotExclude) := by
  constructor <;>
    simp only [curl_budget.kernel.adjoint_failure, adjoint_image, adjoint_columns, adjoint_score,
      bind_tc_ok, show (24911208#i128 : I128) ≠ 0#i128 by decide, if_false, adjoint_pairing] <;> rfl

/-- All 25 packed Gram entries determine the same energy as the physical curl form. -/
theorem gram_binding :
    CurlBudgetCertificate.GramBinding (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ)
      (curlMatrix columns metric) (metricWeights metric) metric.denominator.val := by
  apply CurlBudgetCertificate.gramBinding_of_entries
  intro k l
  rw [← gram_matches_physical_real k l]
  simp only [packedGram, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_intCast, mul_assoc, metricWeights, packedWeight,
    curlMatrix, entries, entry32, packedCoefficient]
  rw [← Fin.sum_univ_eq_sum_range]

private noncomputable def unscale : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod ((workScale 0 : ℝ)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    ((workScale 1 : ℝ)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

private theorem unscale_apply (v : Fin 2 → ℝ) :
    unscale v = (v 0 / workScale 0, v 1 / workScale 1) := by
  simp [unscale, div_eq_inv_mul]

private theorem unscale_injective : Function.Injective unscale := by
  intro u v h
  rw [unscale_apply, unscale_apply, Prod.mk.injEq] at h
  have nonzero (i : Fin 2) : (workScale i : ℝ) ≠ 0 := by exact_mod_cast (workScale_pos i).ne'
  funext i
  fin_cases i
  · exact (div_left_inj' (nonzero 0)).mp h.1
  · exact (div_left_inj' (nonzero 1)).mp h.2

private theorem work_basis (i : Fin 2) (k : Fin 5) :
    CurlBudgetCertificate.realRows (I := Fin 2) (K := Fin 5)
      (workMatrix columns work) (Pi.basisFun ℝ (Fin 5) k) i =
      (packedCoefficient work.coefficients i.val k.val : ℝ) := by
  change (∑ l : Fin 5, (packedCoefficient work.coefficients i.val l.val : ℝ) *
    Pi.basisFun ℝ (Fin 5) k l) = _
  simp [Pi.basisFun_apply, Pi.single_apply, mul_ite]

private theorem work_binding :
    unscale.comp (CurlBudgetCertificate.realRows (workMatrix columns work)) =
      WorkCurlBudget.RawAxialBipyramid.work ℝ := by
  apply (Pi.basisFun ℝ (Fin 5)).ext
  intro k
  change unscale (CurlBudgetCertificate.realRows (K := Fin 5) (I := Fin 2) (workMatrix columns work)
    (Pi.basisFun ℝ (Fin 5) k)) = _
  rw [unscale_apply, work_basis 0 k, work_basis 1 k]
  simpa only [unpackedWorkColumn, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    show ((0 : Fin 2) : ℕ) = 0 by rfl, show ((1 : Fin 2) : ℕ) = 1 by rfl]
    using work_and_rhs_match_physical_real.1 k

private theorem rhs_binding :
    unscale (fun i => (workRhs work i : ℝ)) = WorkCurlBudget.RawAxialBipyramid.rhs ℝ := by
  rw [unscale_apply]
  simpa only [unpackedRhs, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, workRhs, entry32,
    show ((0 : Fin 2) : ℕ) = 0 by rfl, show ((1 : Fin 2) : ℕ) = 1 by rfl]
    using work_and_rhs_match_physical_real.2

/-- Clearing the two original work rows by their positive scales preserves the full feasible set. -/
theorem feasible_iff (v : Fin 5 → ℝ) :
    CurlBudgetCertificate.Feasible (workMatrix columns work) (workRhs work) v ↔
      WorkCurlBudget.RawAxialBipyramid.work ℝ v = WorkCurlBudget.RawAxialBipyramid.rhs ℝ := by
  rw [← work_binding, ← rhs_binding]
  exact unscale_injective.eq_iff.symm

/-- The real target represented by the verifier's five signed primal numerators. -/
noncomputable def representedPrimal : Fin 5 → ℝ :=
  CurlBudgetCertificate.represented (edgeVector columns primal.edge_numerators) primal.denominator.val

/-- Accepted primal words give a field for both physical probes at the supplied squared budget. -/
theorem physical_primal (budget : Threshold) (positive : 0 < budget.denominator.val)
    (accepted : curl_budget.kernel.primal_failure columns work metric primal budget = ok none) :
    WorkCurlBudget.RawAxialBipyramid.work ℝ representedPrimal = WorkCurlBudget.RawAxialBipyramid.rhs ℝ ∧
      WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) representedPrimal ≤
        (budget.numerator.val : ℝ) / budget.denominator.val := by
  have cert := primal_certificate columns work metric primal budget registered
    (by decide) (by decide) (by decide) positive accepted
  obtain ⟨feasible, bound⟩ := CurlBudgetCertificate.primal_sound_of_gram gram_binding cert
  exact ⟨(feasible_iff _).mp feasible, bound⟩

/-- The extracted accepted target attains the sharp physical minimum, including equality. -/
theorem physical_primal_minimum :
    WorkCurlBudget.RawAxialBipyramid.work ℝ representedPrimal = WorkCurlBudget.RawAxialBipyramid.rhs ℝ ∧
      WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) representedPrimal =
        3920400 / 345989 := by
  obtain ⟨feasible, bounded⟩ := physical_primal minimum (by decide) primal_verdicts.2
  refine ⟨feasible, le_antisymm bounded ?_⟩
  exact (WorkCurlBudget.RawAxialBipyramid.minimum ℝ).2 ⟨representedPrimal, feasible, rfl⟩

/-- The physical energy of the accepted target also meets the upper squared budget 49/4. -/
theorem physical_primal_upper :
    WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) representedPrimal ≤ 49 / 4 :=
  (physical_primal upper (by decide) primal_verdicts.1).2

/-- The accepted adjoint at nine excludes every real field satisfying the two signed physical probes. -/
theorem physical_exclusion (v : Fin 5 → ℝ)
    (feasible : WorkCurlBudget.RawAxialBipyramid.work ℝ v = WorkCurlBudget.RawAxialBipyramid.rhs ℝ) :
    9 < WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) v := by
  have cert := adjoint_certificate columns work metric adjoint lower registered
    (by decide) (by decide) (by decide) (by decide) adjoint_verdicts.1
  have strict := CurlBudgetCertificate.adjoint_sound_of_gram gram_binding cert ((feasible_iff v).mpr feasible)
  have threshold : (lower.numerator.val : ℝ) / lower.denominator.val = 9 := by
    norm_num [show lower.numerator.val = 9 by decide, show lower.denominator.val = 1 by decide]
  rw [threshold] at strict
  exact strict

end Max.CurlBudgetBipyramid

/-- info: 'Max.CurlBudgetBipyramid.primal_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.primal_verdicts

/-- info: 'Max.CurlBudgetBipyramid.adjoint_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.adjoint_verdicts

/-- info: 'Max.CurlBudgetBipyramid.gram_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.gram_binding

/-- info: 'Max.CurlBudgetBipyramid.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.feasible_iff

/-- info: 'Max.CurlBudgetBipyramid.physical_primal_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.physical_primal_minimum

/-- info: 'Max.CurlBudgetBipyramid.physical_primal_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.physical_primal_upper

/-- info: 'Max.CurlBudgetBipyramid.physical_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetBipyramid.physical_exclusion
