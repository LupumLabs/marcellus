import Navier.SharedPriorContrast.ProjectivePrior
import Navier.SharedPriorContrast.AffineChart

/-! Bind share certificates to the original law and the two report rows. -/

namespace Navier.SharedPriorContrast.ProjectivePrior

set_option autoImplicit false
open scoped BigOperators

variable {F Atom Inequality Equality : Type*}
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Atom]

namespace Law

variable (law : Law F Atom Inequality Equality) (first second : ReportRows F Atom)

def fixedShareRows : FixedShareRows F Atom Inequality Equality where
  inequality i atom := law.upperRow i atom - law.upperBound i
  equality i atom := law.equalityRow i atom - law.equalityValue i
  reportSum atom := first.report atom + second.report atom
  report := first.report
  hit := first.jointHit
  otherHit := second.jointHit

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem homogeneous_value (row weights : Atom → F) (bound : F) :
    rowValue (fun atom => row atom - bound) weights = evaluate row weights - bound * total weights := by
  simp only [rowValue, evaluate, total, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem Lifted.fixedShare_feasible {weights : Atom → F} (lifted : law.Lifted first second weights) :
    (law.fixedShareRows first second).feasible (evaluate first.report weights) weights := by
  refine ⟨lifted.nonnegative, ?_, ?_, ?_, rfl⟩
  · intro i
    change rowValue (fun atom => law.upperRow i atom - law.upperBound i) weights ≤ 0
    rw [homogeneous_value, sub_nonpos]
    exact lifted.upper i
  · intro i
    change rowValue (fun atom => law.equalityRow i atom - law.equalityValue i) weights = 0
    rw [homogeneous_value, lifted.equality, sub_self]
  · simpa only [fixedShareRows, rowValue, add_mul, Finset.sum_add_distrib,
      ReportRows.sumMass, evaluate] using lifted.normalized

variable [Fintype Inequality] [Fintype Equality]

/-- Verify the outer share interval on the original law, then check its
chart cover using rows derived from that same law. -/
theorem contrast_le_of_charts {charts : List (AffineDualChart F Inequality Equality)}
    {lo hi e : F}
    (shareBounds : ∀ w, law.Feasible w →
      lo * first.sumMass second w ≤ evaluate first.report w ∧
      evaluate first.report w ≤ hi * first.sumMass second w)
    (accepted : checkChartCover (law.fixedShareRows first second) charts lo hi e = true)
    {w : Atom → F} (feasible : law.Feasible w) (both : first.CommonPositive second w) :
    first.contrast second w ≤ e := by
  have scale : 0 < first.sumMass second w := add_pos both.1 both.2
  let x := divide w (first.sumMass second w)
  let u := evaluate first.report x
  have lifted : law.Lifted first second x := law.lift first second feasible scale
  have both' : first.CommonPositive second x := (first.commonPositive_divide second scale).2 both
  have otherMass : 1 - u = evaluate second.report x := by
    have totalOne := lifted.normalized
    change u + evaluate second.report x = 1 at totalOne
    linarith only [totalOne]
  have below : u < 1 := by
    apply sub_pos.mp
    rw [otherMass]
    exact both'.2
  have interval : u ∈ Set.Icc lo hi := by
    change lo ≤ evaluate first.report (divide w (first.sumMass second w)) ∧
      evaluate first.report (divide w (first.sumMass second w)) ≤ hi
    rw [evaluate_divide, le_div_iff₀ scale, div_le_iff₀ scale]
    exact shareBounds w feasible
  have upper := Navier.SharedPriorContrast.contrast_le_of_chart_cover accepted interval
    both'.1 below (Lifted.fixedShare_feasible law first second lifted)
  rw [otherMass] at upper
  change first.contrast second x ≤ e at upper
  exact (first.contrast_divide second scale both) ▸ upper

end Law

namespace TimedControl

private def law : Law ℚ (Fin 4) Empty (Fin 2) where
  upperRow := Empty.elim
  upperBound := Empty.elim
  equalityRow := ![![-3, 1, 0, 0], ![0, 0, -1, 1]]
  equalityValue := ![0, 0]

private def first : ReportRows ℚ (Fin 4) where
  report := ![1, 1, 1, 1]
  jointHit := ![1, 1, 0, 0]
  contained := by intro atom; fin_cases atom <;> norm_num

private def second : ReportRows ℚ (Fin 4) where
  report := ![1, 0, 1, 0]
  jointHit := ![1, 0, 0, 0]
  contained := by intro atom; fin_cases atom <;> norm_num

private def chart : AffineDualChart ℚ Empty (Fin 2) where
  interval := ⟨2 / 3, 4 / 5⟩
  inequalityPrice := Empty.elim
  equalityPrice := ![⟨-1, 3 / 2⟩, ⟨-2, 5 / 2⟩]
  sumPrice := ⟨-4, 5⟩
  sharePrice := ⟨6, -15 / 2⟩

private theorem share_bounds (w : Fin 4 → ℚ) (feasible : law.Feasible w) :
    (2 / 3) * first.sumMass second w ≤ evaluate first.report w ∧
      evaluate first.report w ≤ (4 / 5) * first.sumMass second w := by
  have one := feasible.one
  have eq₁ := feasible.equality 0
  have eq₂ := feasible.equality 1
  norm_num [total, law, evaluate, Fin.sum_univ_succ] at one eq₁ eq₂
  have r : evaluate first.report w = 1 := by
    norm_num [evaluate, first, Fin.sum_univ_succ]
    linarith only [one]
  have r' : evaluate second.report w = w 0 + w 2 := by
    norm_num [evaluate, second, Fin.sum_univ_succ]
  rw [ReportRows.sumMass, r, r']
  constructor <;> linarith only [one, eq₁, eq₂, feasible.nonnegative 0, feasible.nonnegative 2]

/-- Exact upper bound from the finite report pair's single supplied chart. -/
theorem upper {w : Fin 4 → ℚ} (feasible : law.Feasible w) (both : first.CommonPositive second w) :
    first.contrast second w ≤ 7 / 40 := by
  exact law.contrast_le_of_charts first second share_bounds (charts := [chart])
    (by decide +kernel) feasible both

private def witness : Fin 4 → ℚ := ![3 / 20, 9 / 20, 1 / 5, 1 / 5]

theorem rational_witness :
    law.Feasible witness ∧ first.CommonPositive second witness ∧
      first.contrast second witness = 6 / 35 ∧
      (7 / 40 : ℚ) - first.contrast second witness = 1 / 280 := by
  refine ⟨⟨?_, ?_, fun i => i.elim, ?_⟩, ?_, ?_, ?_⟩
  · intro atom
    fin_cases atom <;> norm_num [witness]
  · norm_num [total, witness, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [evaluate, law, witness, Fin.sum_univ_succ]
  · norm_num [ReportRows.CommonPositive, evaluate, first, second, witness, Fin.sum_univ_succ]
  · norm_num [ReportRows.contrast, evaluate, first, second, witness, Fin.sum_univ_succ]
  · norm_num [ReportRows.contrast, evaluate, first, second, witness, Fin.sum_univ_succ]

end TimedControl

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.Law.contrast_le_of_charts' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.contrast_le_of_charts

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.TimedControl.upper' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TimedControl.upper

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.TimedControl.rational_witness' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TimedControl.rational_witness


end Navier.SharedPriorContrast.ProjectivePrior
