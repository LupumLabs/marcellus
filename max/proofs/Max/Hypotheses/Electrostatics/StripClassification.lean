import Max.Hypotheses.Electrostatics.KernelJetsClassification
import Max.Hypotheses.Electrostatics.StripCapture

/-! # Interpreting the captured comparison over degree budgets -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open Aeneas Aeneas.Std Result MaxStripSource.strip

set_option autoImplicit false

private theorem feasible_iff (a b : U32) :
    quartic_sextic_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧ (a.val : ℝ) / b.val < threshold := by
  rw [strip_verdict]
  simp only [sharp_threshold (by positivity : 0 ≤ (a.val : ℝ) / b.val)]
  split_ifs <;> simp_all <;> omega

/-- Every budget admitting degrees four and six has the same cutoff. -/
theorem strip_any_budget_iff (a b : U32) {D : ℕ} (low : 6 ≤ D) :
    quartic_sextic_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧
        ∃ i j, i ≤ j ∧ j < D ∧ StripPair i j ((a.val : ℝ) / b.val) := by
  rw [feasible_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun lt => ⟨3,5,by decide,low,below_threshold (by positivity) lt⟩
  · rintro ⟨i,j,order,_,pair⟩
    exact (unrestricted_threshold (by positivity)).mp ⟨i,j,order,pair⟩

/-- For any degree budget from six through eleven, the extracted
comparison decides existence over the entire budget. -/
theorem strip_budget_iff (a b : U32) {D : ℕ} (low : 6 ≤ D) (high : D < 12) :
    quartic_sextic_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧
        ∃ i j, i ≤ j ∧ j < D ∧ StripPair i j ((a.val : ℝ) / b.val) := by
  rw [feasible_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun lt => ⟨3,5,by decide,low,below_threshold (by positivity) lt⟩
  · rintro ⟨i,j,order,budget,pair⟩
    by_contra! lo
    have := (pair.degrees order lo).2.2
    omega

/-- Interface for any family of finite Gram certificates. -/
theorem strip_unbounded_iff_of_witnesses (a b : U32)
    (finite : ∀ j : ℕ, Even (j+1) → 12 ≤ j+1 → j+1 ≤ 110 → Nonempty (OuterWitness j)) :
    quartic_sextic_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧
        ∃ i j, i ≤ j ∧ StripPair i j ((a.val : ℝ) / b.val) := by
  rw [feasible_iff, pair_iff_of_witnesses (by positivity) finite]

/-- A valid width is feasible exactly when some pair of positive degrees works. -/
theorem strip_unbounded_iff (a b : U32) :
    quartic_sextic_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧
        ∃ i j, i ≤ j ∧ StripPair i j ((a.val : ℝ) / b.val) :=
  strip_unbounded_iff_of_witnesses a b Certificate.witnesses

open scoped Classical in
/-- All three outcomes of the extracted program, with no degree cap. -/
theorem strip_unbounded_verdict (a b : U32) :
    quartic_sextic_strip a b = ok (if b.val = 0 ∨ b.val < a.val then .InvalidWidth
      else if ∃ i j, i ≤ j ∧ StripPair i j ((a.val : ℝ) / b.val)
        then .Feasible else .Excluded) := by
  have hs : 0 ≤ (a.val : ℝ) / b.val := by positivity
  rw [strip_verdict]
  simp only [sharp_threshold hs, unrestricted_threshold hs]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
