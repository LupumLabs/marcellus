import Navier.Semantics.DiffusionEnergy
import Navier.Semantics.FixedObservation

/-! Signed implicit defects control concentrations and observations on the same graph. -/

namespace Navier.Semantics.FixedDiffusion.Model

open Finset

noncomputable section

variable {cells faces : ℕ} (m : Model cells faces)

def stepDefect (dt saturation : ℝ) (old next : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  (m.volume i : ℝ) * (next i - old i) - dt * m.robin saturation next i

theorem stepDefect_sub (dt saturation : ℝ) (old₁ old₂ next₁ next₂ : Fin cells → ℝ) :
    m.stepDefect dt 0 (fun i => old₁ i - old₂ i) (fun i => next₁ i - next₂ i) =
      fun i => m.stepDefect dt saturation old₁ next₁ i -
        m.stepDefect dt saturation old₂ next₂ i := by
  funext i
  simp only [stepDefect, ← m.robin_sub saturation next₁ next₂]
  ring

theorem signed_defect_error [NeZero cells] {dt initialError residualError : ℝ}
    {old next : Fin cells → ℝ} (time : 0 ≤ dt)
    (initial_nonneg : 0 ≤ initialError) (residual_nonneg : 0 ≤ residualError)
    (initial : ∀ i, |old i| ≤ initialError)
    (residual : ∀ i, |m.stepDefect dt 0 old next i| ≤ (m.volume i : ℝ) * residualError) :
    ∀ i, |next i| ≤ initialError + residualError := by
  obtain ⟨lo, _, lower⟩ := exists_min_image (univ : Finset (Fin cells)) next univ_nonempty
  obtain ⟨hi, _, upper⟩ := exists_max_image (univ : Finset (Fin cells)) next univ_nonempty
  have minimum : ∀ j, next lo ≤ next j := fun j => lower j (mem_univ j)
  have maximum : ∀ j, next j ≤ next hi := fun j => upper j (mem_univ j)
  have below : -(initialError + residualError) ≤ next lo := by
    by_contra h
    have negative : next lo < 0 := by linarith [lt_of_not_ge h]
    have rhs : 0 ≤ dt * m.robin 0 next lo := mul_nonneg time
      (add_nonneg (m.diffusion_at_minimum next lo minimum)
        (mul_nonneg (m.surface lo).property (by linarith)))
    have jump : next lo - old lo < -residualError := by
      linarith [(abs_le.mp (initial lo)).1, lt_of_not_ge h]
    have scaled := mul_lt_mul_of_pos_left jump (m.volume lo).property
    have bound := (abs_le.mp (residual lo)).1
    dsimp [stepDefect] at bound
    nlinarith
  have above : next hi ≤ initialError + residualError := by
    by_contra h
    have positive : 0 < next hi := by linarith [lt_of_not_ge h]
    have rhs : dt * m.robin 0 next hi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos time
      (add_nonpos (m.diffusion_at_maximum next hi maximum)
        (mul_nonpos_of_nonneg_of_nonpos (m.surface hi).property (by linarith)))
    have jump : residualError < next hi - old hi := by
      linarith [(abs_le.mp (initial hi)).2, lt_of_not_ge h]
    have scaled := mul_lt_mul_of_pos_left jump (m.volume hi).property
    have bound := (abs_le.mp (residual hi)).2
    dsimp [stepDefect] at bound
    nlinarith
  exact fun i => abs_le.mpr ⟨below.trans (minimum i), (maximum i).trans above⟩

theorem paired_defect_error [NeZero cells] {dt saturation initialError residualError : ℝ}
    {old₁ old₂ next₁ next₂ : Fin cells → ℝ} (time : 0 ≤ dt)
    (initial_nonneg : 0 ≤ initialError) (residual_nonneg : 0 ≤ residualError)
    (initial : ∀ i, |old₁ i - old₂ i| ≤ initialError)
    (residual : ∀ i, |m.stepDefect dt saturation old₁ next₁ i -
      m.stepDefect dt saturation old₂ next₂ i| ≤ (m.volume i : ℝ) * residualError) :
    ∀ i, |next₁ i - next₂ i| ≤ initialError + residualError := by
  apply m.signed_defect_error time initial_nonneg residual_nonneg initial
  simpa only [m.stepDefect_sub dt saturation old₁ old₂ next₁ next₂] using residual

theorem window_defect_error [NeZero cells] (w : Window m)
    {dt saturation initialError residualError : ℝ} {old₁ old₂ next₁ next₂ : Fin cells → ℝ}
    (time : 0 ≤ dt) (initial_nonneg : 0 ≤ initialError) (residual_nonneg : 0 ≤ residualError)
    (initial : ∀ i, |old₁ i - old₂ i| ≤ initialError)
    (residual : ∀ i, |m.stepDefect dt saturation old₁ next₁ i -
      m.stepDefect dt saturation old₂ next₂ i| ≤ (m.volume i : ℝ) * residualError) :
    |w.mean next₁ - w.mean next₂| ≤ initialError + residualError :=
  w.mean_error (m.paired_defect_error time initial_nonneg residual_nonneg initial residual)

end
end Navier.Semantics.FixedDiffusion.Model

/-- info: 'Navier.Semantics.FixedDiffusion.Model.stepDefect_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.stepDefect_sub

/-- info: 'Navier.Semantics.FixedDiffusion.Model.signed_defect_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.signed_defect_error

/-- info: 'Navier.Semantics.FixedDiffusion.Model.paired_defect_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.paired_defect_error

/-- info: 'Navier.Semantics.FixedDiffusion.Model.window_defect_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.window_defect_error
