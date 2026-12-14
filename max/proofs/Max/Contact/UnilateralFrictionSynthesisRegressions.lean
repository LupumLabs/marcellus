import Max.Contact.UnilateralFrictionGramReplay

/-! Exact controls for force and moment replay at a tight unequal split. -/

namespace Max.UnilateralFrictionSynthesisRegressions

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
open UnilateralFrictionSynthesis UnilateralWrenchEnergy
open UnilateralFrictionGram UnilateralFrictionGramReplay

set_option autoImplicit false

private def sites : Fin 2 → Vec3 ℚ := ![![2, 0, 0], ![0, 0, 0]]
private def coefficients : Fin 2 → ℚ := ![3/2, 3/4]
private def target : Vec3 ℚ := ![1, 0, 0]
private def shiftedTarget : Vec3 ℚ := ![1, 1, 0]
private def blocks : Fin 2 → Block ℚ :=
  ![diagonal ![1/3, 1/2, 1/2], diagonal ![2/3, 1/2, 1/2]]

private def witnesses (_ : Fin 2) : RationalWitness := ⟨1/4, 0, 0⟩

theorem tight_wrench_accepted : checkWrenchScatter 1 coefficients sites target blocks witnesses = true := by
  decide +kernel

theorem shifted_target_rejected : checkWrenchScatter 1 coefficients sites shiftedTarget blocks witnesses = false := by
  decide +kernel

private def rankOneGram (_ : Fin 2) : RationalGram where
  gram := !![1, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 1]
  rows := !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  pivots := ![1, 0, 0, 0]

/-- Both singular Gram blocks decode to the accepted multiplier blocks. -/
theorem tight_gram_accepted :
    checkGramScatter 1 coefficients sites target rankOneGram = true ∧
      (fun i => reconstruct 1 (coefficients i) (rankOneGram i).gram) = blocks ∧
      checkGramScatter 1 coefficients sites shiftedTarget rankOneGram = false := by
  decide +kernel

private def indefiniteGram : RationalGram where
  gram := !![1, 0, 0, 2; 0, 0, -1, 0; 0, -1, 0, 0; 2, 0, 0, 1]
  rows := !![1, 0, 0, 2; 0, 1, -1, 0; 0, 1, 1, 0; 0, 0, 0, 1]
  pivots := ![1, 1/2, -1/2, -3]

/-- Changing the skew part of the off-diagonal block keeps the decoded
scatter. Its exact signed factor has negative pivots. -/
theorem indefinite_gram_rejected :
    let proposal : Fin 2 → RationalGram := ![indefiniteGram, rankOneGram 1]
    indefiniteGram.gram = energyGram (diagonal indefiniteGram.pivots) indefiniteGram.rows ∧
      (fun i => reconstruct 1 (coefficients i) (proposal i).gram) = blocks ∧
      checkGramScatter 1 coefficients sites target proposal = false := by
  decide +kernel

/-- Moving the target off the normal line rules out every real scatter. -/
theorem off_axis_infeasible :
    ¬ ∃ A : Fin 2 → Block ℝ, Feasible 1 (fun i => (coefficients i : ℝ))
      (fun i => realPoint (sites i)) (realPoint shiftedTarget) A := by
  rintro ⟨A, _, moment, _⟩
  have source_zero (i : Fin 2) (j : Fin 3) : momentMatrix (realPoint (sites i)) 0 j = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [momentMatrix, realPoint, sites, Matrix.cons_val_two]
  have row := congrFun (congrFun moment 0) 2
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, source_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at row
  norm_num [shiftedTarget, realPoint, momentMatrix, Matrix.cons_val_two] at row

/-- Every feasible solution saturates both friction bounds on the same rim load. -/
theorem tight_wrench_saturates (A : Fin 2 → Block ℝ)
    (feasible : Feasible 1 (fun i => (coefficients i : ℝ))
      (fun i => realPoint (sites i)) (realPoint target) A) :
    let f : Vec3 ℝ := ![1, 0, 1]
    ∀ i, ((A i *ᵥ f) 1)^2 + ((A i *ᵥ f) 2)^2 = ((coefficients i : ℝ) * (A i *ᵥ f) 0)^2 := by
  let f : Vec3 ℝ := ![1, 0, 1]
  let u := A 0 *ᵥ f
  let v := A 1 *ᵥ f
  change ∀ i, ((A i *ᵥ f) 1)^2 + ((A i *ᵥ f) 2)^2 = ((coefficients i : ℝ) * (A i *ᵥ f) 0)^2
  have inCone : InCone (1 : ℝ) f := by norm_num [f, InCone, Matrix.cons_val_two]
  obtain ⟨force, moment, cones⟩ := feasible
  have resultant := (conservesResultant_iff (A := A)).mp force f
  have normal : u 0 + v 0 = 1 := by
    simpa only [Fin.sum_univ_two, Pi.add_apply, show f 0 = 1 from rfl] using congrFun resultant 0
  have tangent : u 2 + v 2 = 1 := by
    simpa only [Fin.sum_univ_two, Pi.add_apply, show f 2 = 1 from rfl] using congrFun resultant 2
  have torque := (preservesTorque_iff 1 (by norm_num) (fun i => realPoint (sites i))
    (realPoint target) 0 A force).mpr moment f inCone
  have torqueRow := congrFun torque 1
  simp only [Fin.sum_univ_two, Pi.add_apply, sub_zero] at torqueRow
  change cross (realPoint (sites 0)) u 1 + cross (realPoint (sites 1)) v 1 =
    cross (realPoint target) f 1 at torqueRow
  have t₀ : u 2 = 1/2 := by
    norm_num [cross, f, sites, target, realPoint, Matrix.cons_val_two] at torqueRow
    linarith only [torqueRow]
  have t₁ : v 2 = 1/2 := by linarith only [t₀, tangent]
  have first : InCone (3/2 : ℝ) u := by simpa [coefficients, u] using cones 0 f inCone
  have second : InCone (3/4 : ℝ) v := by simpa [coefficients, v] using cones 1 f inCone
  have lower₀ : 1/3 ≤ u 0 := by
    have cap := first.2
    have sq : (1/2 : ℝ)^2 ≤ ((3/2 : ℝ) * u 0)^2 := by
      nlinarith only [cap, t₀, sq_nonneg (u 1)]
    have bound := (sq_le_sq₀ (by norm_num) (mul_nonneg (by norm_num) first.1)).mp sq
    linarith only [bound]
  have lower₁ : 2/3 ≤ v 0 := by
    have cap := second.2
    have sq : (1/2 : ℝ)^2 ≤ ((3/4 : ℝ) * v 0)^2 := by
      nlinarith only [cap, t₁, sq_nonneg (v 1)]
    have bound := (sq_le_sq₀ (by norm_num) (mul_nonneg (by norm_num) second.1)).mp sq
    linarith only [bound]
  have u₀ : u 0 = 1/3 := by linarith only [normal, lower₀, lower₁]
  have v₀ : v 0 = 2/3 := by linarith only [normal, lower₀, lower₁]
  intro i
  fin_cases i
  · change u 1 ^ 2 + u 2 ^ 2 = ((coefficients 0 : ℝ) * u 0)^2
    have cap := first.2
    rw [u₀, t₀] at cap ⊢
    norm_num [coefficients] at cap ⊢
    nlinarith only [cap, sq_nonneg (u 1)]
  · change v 1 ^ 2 + v 2 ^ 2 = ((coefficients 1 : ℝ) * v 0)^2
    have cap := second.2
    rw [v₀, t₁] at cap ⊢
    norm_num [coefficients] at cap ⊢
    nlinarith only [cap, sq_nonneg (v 1)]

end Max.UnilateralFrictionSynthesisRegressions

/-- info: 'Max.UnilateralFrictionSynthesisRegressions.tight_wrench_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionSynthesisRegressions.tight_wrench_accepted

/-- info: 'Max.UnilateralFrictionSynthesisRegressions.tight_gram_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionSynthesisRegressions.tight_gram_accepted

/-- info: 'Max.UnilateralFrictionSynthesisRegressions.indefinite_gram_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionSynthesisRegressions.indefinite_gram_rejected

/-- info: 'Max.UnilateralFrictionSynthesisRegressions.off_axis_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionSynthesisRegressions.off_axis_infeasible

/-- info: 'Max.UnilateralFrictionSynthesisRegressions.tight_wrench_saturates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionSynthesisRegressions.tight_wrench_saturates
