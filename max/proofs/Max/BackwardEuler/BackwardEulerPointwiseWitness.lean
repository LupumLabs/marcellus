import Max.BackwardEuler.BackwardEulerPointwiseReflection

/-! # The rational backward Euler pointwise witness -/

namespace Max.BackwardEulerCoupled

open Matrix Set
open scoped BigOperators NNReal

set_option autoImplicit false
noncomputable section

/-- The first-basis coordinates in the rational pointwise fixture. -/
def paperPointState : Fin 3 → ℝ := ![2507, 589, -302]

/-- The four base pairs with their weights in submitted order. -/
def paperPointAtoms : Fin 4 → ℚ × ℚ × ℚ :=
  ![(1114531 / 6400000, 1,
      105475838043621671308885093836800000 / 4319051071603899894890650445062312106337),
    (1, 1,
      12957909157144992800508127793573888370403 / 82061970360474098002922358456183930020403),
    (29501 / 200000, 1,
      4374748999775978463367002954062512293950000 / 100614348455338413585716849643266745463617813),
    (737525 / 1921319, 1921319 / 5000000,
      2517291893401083171875000000000 / 3152165589131130511269641905527)]

/-- One normalized law with four positive weights meets the product cutoff
and gives all three ordered endpoint rows for the submitted state. -/
theorem paperPoint_checks :
    let u (k : Fin 4) : ℝ := (paperPointAtoms k).1
    let v (k : Fin 4) : ℝ := (paperPointAtoms k).2.1
    let w (k : Fin 4) : ℝ := (paperPointAtoms k).2.2
    (29501 / 200000 : ℝ) ∈ Ioc 0 1 ∧
      (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      (∀ k, u k ∈ Ioc 0 1 ∧ v k ∈ Ioc 0 1 ∧ 29501 / 200000 ≤ u k * v k) ∧
      (∀ j, ∑ k, w k *
        coordinateRowResidual reflection paperPointState Fin.val Fin.val 1 (1, 1) (u k) (v k) j = 0) := by
  dsimp only
  refine ⟨by norm_num [Set.mem_Ioc], ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [paperPointAtoms, Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [paperPointAtoms, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro k
    fin_cases k <;> norm_num [paperPointAtoms, Set.mem_Ioc, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro j
    fin_cases j <;>
      norm_num [coordinateRowResidual, paperPointState, reflection, paperPointAtoms,
        Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff]

/-- The exact chronological endpoint mixture for `(2507, 589, -302)`
fits the total window `-log (29501 / 200000)`. -/
theorem paperPoint :
    unitEulerPair firstGenerator secondGenerator (WithLp.toLp 2 paperPointState) ∈
      pointwiseTimeHull firstGenerator secondGenerator (WithLp.toLp 2 paperPointState)
        (-Real.log (29501 / 200000)) := by
  obtain ⟨hq, hw, mass, support, rows⟩ := paperPoint_checks
  exact reflected_euler_mem_pointwiseTimeHull_of_rows paperPointState
    (fun k : Fin 4 => ((paperPointAtoms k).2.2 : ℝ))
    (fun k => ((paperPointAtoms k).1 : ℝ))
    (fun k => ((paperPointAtoms k).2.1 : ℝ))
    (fun k => (support k).1) (fun k => (support k).2.1) (fun k => (hw k).le)
    mass hq.1 (fun k _ => (support k).2.2) rows

/-- At the same deadline, the operator hull excludes the unit Euler pair. -/
theorem paperPoint_operator_excluded :
    unitEulerPair firstGenerator secondGenerator ∉
      totalTimeHull firstGenerator secondGenerator (-Real.log (29501 / 200000)) := by
  rw [reflected_sharp_total_time]
  intro bound
  have cutoff : (1 / 9 : ℝ) < 29501 / 200000 := by norm_num
  have logs := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 9) cutoff
  rw [one_div, Real.log_inv] at logs
  linarith only [bound, logs]

/-- info: 'Max.BackwardEulerCoupled.paperPoint_checks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paperPoint_checks

/-- info: 'Max.BackwardEulerCoupled.paperPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paperPoint

/-- info: 'Max.BackwardEulerCoupled.paperPoint_operator_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paperPoint_operator_excluded

end

end Max.BackwardEulerCoupled
