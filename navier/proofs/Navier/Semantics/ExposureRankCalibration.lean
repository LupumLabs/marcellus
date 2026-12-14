import Mathlib.Probability.Distributions.Uniform

/-! S14 core without order statistics. For scores `S : Fin (n + 1) → ℝ` and a rank
`r ≤ n + 1`, at least `r` positions `j` have fewer than `r` scores strictly below `S j`.
Ties are allowed. Under a uniformly random position the closed coverage event therefore
has probability at least `r / (n + 1)`. -/

namespace Navier.Semantics.ExposureRankCalibration

open scoped ENNReal

set_option autoImplicit false

noncomputable section

open Classical in
/-- `#{i | S i < S j}`. -/
def strictlyBelow {n : ℕ} (S : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i => S i < S j).card

/-- The closed coverage event at rank `r` for position `j`. -/
def Covered {n : ℕ} (S : Fin (n + 1) → ℝ) (r : ℕ) (j : Fin (n + 1)) : Prop :=
  strictlyBelow S j < r

open Classical in
def coveredCount {n : ℕ} (S : Fin (n + 1) → ℝ) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun j => Covered S r j).card

theorem coveredCount_ge {n : ℕ} (S : Fin (n + 1) → ℝ) {r : ℕ} (hr : r ≤ n + 1) :
    r ≤ coveredCount S r := by
  classical
  by_contra hlt
  push Not at hlt
  set A := Finset.univ.filter fun j => Covered S r j with hA
  have hcount : A.card < r := by
    simpa only [coveredCount, hA] using hlt
  set T := Finset.univ.filter fun j => ¬ Covered S r j with hT
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      by_contra hj
      have : j ∈ T := by
        rw [hT, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun hc => hj (by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩)⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcount
    omega
  obtain ⟨j, hjT, hmin⟩ := Finset.exists_min_image T S hTne
  have hjA : ¬ Covered S r j := (Finset.mem_filter.mp hjT).2
  apply hjA
  have hsub : (Finset.univ.filter fun i => S i < S j) ⊆ A := by
    intro i hi
    have hlt' : S i < S j := (Finset.mem_filter.mp hi).2
    rw [hA, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hci
    have := hmin i (by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hci⟩)
    linarith
  calc strictlyBelow S j = (Finset.univ.filter fun i => S i < S j).card := by
        unfold strictlyBelow; congr
    _ ≤ A.card := Finset.card_le_card hsub
    _ < r := hcount

/-- Under a uniform position the closed coverage event has probability at least `r / (n + 1)`. -/
theorem uniform_coverage_ge {n : ℕ} (S : Fin (n + 1) → ℝ) {r : ℕ} (hr : r ≤ n + 1) :
    (r : ℝ≥0∞) / (n + 1 : ℕ) ≤
      (PMF.uniformOfFintype (Fin (n + 1))).toOuterMeasure {j | Covered S r j} := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin]
  apply ENNReal.div_le_div_right
  have hcard : Fintype.card {j | Covered S r j} = coveredCount S r := by
    rw [coveredCount, ← Fintype.card_subtype]
    rfl
  rw [hcard]
  exact_mod_cast coveredCount_ge S hr

end
end Navier.Semantics.ExposureRankCalibration

/-- info: 'Navier.Semantics.ExposureRankCalibration.coveredCount_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibration.coveredCount_ge

/-- info: 'Navier.Semantics.ExposureRankCalibration.uniform_coverage_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibration.uniform_coverage_ge
