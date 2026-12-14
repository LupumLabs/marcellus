import Max.Whitney.WorkCurlCondensationComposition
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Linarith

/-! Exact controls for reachability and energy after eliminating two patches. -/

namespace Max.WorkCurlCondensation.Regressions

set_option autoImplicit false

open LinearMap (BilinForm)

private abbrev Pair := ℚ × ℚ

private def trace : Pair →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

private def second : Pair →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ

-- The left patch has only one independent trace and work coordinate.
private def leftPort : Pair →ₗ[ℚ] Pair := trace.prod trace

private def rightPort : Pair →ₗ[ℚ] Pair := trace.prod (second - trace)

private def patchEnergy : BilinForm ℚ Pair :=
  (LinearMap.mul ℚ ℚ).compl₁₂ second second

private theorem patchEnergy_psd : patchEnergy.IsPosSemidef :=
  ⟨⟨fun x y => mul_comm x.2 y.2⟩, ⟨fun x => mul_self_nonneg x.2⟩⟩

private def energy : BilinForm ℚ (Pair × Pair) := sumForm patchEnergy patchEnergy

private theorem energy_psd : energy.IsPosSemidef :=
  sumForm_isPosSemidef patchEnergy_psd patchEnergy_psd

private def reachablePorts : Pair × Pair →ₗ[ℚ] leftPort.range × rightPort.range :=
  leftPort.rangeRestrict.prodMap rightPort.rangeRestrict

private def assembleRows : leftPort.range × rightPort.range →ₗ[ℚ] Pair :=
  let left := leftPort.range.subtype.comp (LinearMap.fst ℚ leftPort.range rightPort.range)
  let right := rightPort.range.subtype.comp (LinearMap.snd ℚ leftPort.range rightPort.range)
  (trace.comp left - trace.comp right).prod (second.comp left + second.comp right)

private theorem rightSecond_eq_work {x : Pair × Pair} {work : ℚ}
    (rows : assembleRows (reachablePorts x) = (0, work)) : x.2.2 = work := by
  change (x.1.1 - x.2.1, x.1.1 + (x.2.2 - x.2.1)) = (0, work) at rows
  have matchTrace := congrArg Prod.fst rows
  have matchWork := congrArg Prod.snd rows
  linarith only [matchTrace, matchWork]

private theorem assembled_budget_iff (work budget : ℚ) :
    (∃ x, assembleRows (reachablePorts x) = (0, work) ∧ energy x x ≤ budget) ↔
      work ^ 2 ≤ budget := by
  constructor
  · rintro ⟨x, rows, bound⟩
    have lower : x.2.2 * x.2.2 ≤ energy x x :=
      le_add_of_nonneg_left (mul_self_nonneg x.1.2)
    simpa only [rightSecond_eq_work rows, pow_two] using lower.trans bound
  · intro bound
    refine ⟨((0, 0), (0, work)), ?_, ?_⟩
    · change ((0 : ℚ) - 0, 0 + (work - 0)) = (0, work)
      simp only [sub_zero, zero_add]
    · change (0 : ℚ) * 0 + work * work ≤ budget
      simpa only [zero_mul, zero_add, pow_two] using bound

/-- Both energy blocks may be singular. The product of their reachable port
summaries still gives the sharp squared budget, including equality. -/
theorem condensed_budget_iff (work budget : ℚ) :
    ∃ (left : StationarySection patchEnergy leftPort.rangeRestrict)
      (right : StationarySection patchEnergy rightPort.rangeRestrict),
      (∃ s, assembleRows s = (0, work) ∧
        sumForm left.reducedForm right.reducedForm s s ≤ budget) ↔ work ^ 2 ≤ budget := by
  obtain ⟨left⟩ := exists_stationarySection_rangeRestrict leftPort patchEnergy_psd
  obtain ⟨right⟩ := exists_stationarySection_rangeRestrict rightPort patchEnergy_psd
  refine ⟨left, right, ?_⟩
  have verdict := (left.prod right).budget_iff energy_psd assembleRows (0, work) budget
  rw [StationarySection.prod_reducedForm] at verdict
  exact verdict.symm.trans (assembled_budget_iff work budget)

/-- Two stages reconstruct a minimizer for the joint rows. The left patch
can carry additional curl while presenting exactly the same port data. -/
theorem two_stage_attains (work : ℚ) :
    ∃ x y, assembleRows (reachablePorts x) = (0, work) ∧ energy x x = work ^ 2 ∧
      reachablePorts y = reachablePorts x ∧ energy x x < energy y y := by
  obtain ⟨left⟩ := exists_stationarySection_rangeRestrict leftPort patchEnergy_psd
  obtain ⟨right⟩ := exists_stationarySection_rangeRestrict rightPort patchEnergy_psd
  let localSections := left.prod right
  obtain ⟨outer⟩ :=
    exists_stationarySection_rangeRestrict assembleRows
      (localSections.reducedForm_isPosSemidef energy_psd)
  let combined := localSections.comp outer
  obtain ⟨x, rows, bound⟩ := (assembled_budget_iff work (work ^ 2)).mpr le_rfl
  let data := assembleRows.rangeRestrict (reachablePorts x)
  let lift := combined.lift data
  have projects := congrArg Subtype.val (combined.project data)
  change assembleRows (reachablePorts lift) = assembleRows (reachablePorts x) at projects
  have liftRows := projects.trans rows
  have upper : energy lift lift ≤ work ^ 2 :=
    (combined.minimal energy_psd x).trans bound
  have lower := (assembled_budget_iff work (energy lift lift)).mp ⟨lift, liftRows, le_rfl⟩
  have attained := le_antisymm upper lower
  let extraCurl : Pair × Pair := ((lift.1.1, 1), lift.2)
  refine ⟨lift, extraCurl, liftRows, attained, Prod.ext (Subtype.ext rfl) rfl, ?_⟩
  rw [attained]
  change work ^ 2 < (1 : ℚ) * 1 + lift.2.2 * lift.2.2
  rw [rightSecond_eq_work liftRows, one_mul, pow_two]
  linarith

/-- Using different zero-energy lifts for trace and work accepts a false
zero budget. The joint rows force unit energy. -/
theorem separated_witnesses_false_admit :
    (∃ a b c d : Pair,
      (leftPort a).1 = (rightPort c).1 ∧
      (leftPort b).2 + (rightPort d).2 = 1 ∧
      patchEnergy a a = 0 ∧ patchEnergy b b = 0 ∧ patchEnergy c c = 0 ∧ patchEnergy d d = 0) ∧
    ¬ ∃ x, assembleRows (reachablePorts x) = (0, 1) ∧ energy x x ≤ 0 := by
  constructor
  · refine ⟨(0, 0), (1, 0), (0, 0), (0, 0), rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 : ℚ) + (0 - 0) = 1
      norm_num
    all_goals exact mul_zero (0 : ℚ)
  · rw [assembled_budget_iff]
    norm_num

end Max.WorkCurlCondensation.Regressions

/-- info: 'Max.WorkCurlCondensation.Regressions.two_stage_attains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.Regressions.two_stage_attains

/-- info: 'Max.WorkCurlCondensation.Regressions.separated_witnesses_false_admit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WorkCurlCondensation.Regressions.separated_witnesses_false_admit
