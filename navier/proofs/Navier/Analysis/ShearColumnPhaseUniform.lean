import Navier.Analysis.ShearColumnPhaseCertified
import Navier.Analysis.ShearColumnPhaseBoundOverlap
import Navier.Analysis.ShearColumnPhaseFlip

/-!
# A supporting line for both signs of the reading

The transverse spend is capped per column. Scalar launch energy is
charged on the line and may vary freely across a mixture.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Certificate

set_option autoImplicit false
noncomputable section

variable {a b c d T : ℝ} {f : ℝ → Sector} {u : ℝ → Physical.RealScalar}

/-- At small first amplitude, either parity alone suffices or the drift
charge pays the excess. No upper bound on the scalar launch enters. -/
private theorem parity_price (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (ha : |a| ≤ 0.8) (cut : |a| ≤ 0.6 ∨ 4 ≤ d^2) :
    (f T 1).re - 0.192 * (a^2 + b^2 + c^2 + d^2/2 + ‖f 0‖^2) ≤ 1.6611 := by
  have h := (Complex.re_le_norm _).trans ((flow.first_bound peak.mem.1).trans
    (Small.peak_price peak _ le_rfl a))
  unfold Small.price at h
  have launch := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖f 0‖)
  rcases cut with small | small <;>
    linarith only [h, ha, launch, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg ‖f 0‖, small]

theorem Evolution.support (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    (f T 1).re - 0.192 * (a^2 + b^2 + c^2 + d^2/2 + ‖f 0‖^2) ≤ 1.6611 := by
  have ha : a ∈ Icc (-2:ℝ) 2 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  rcases le_total a (-0.8) with left | lo
  · have h := dominate_left (ranges .left peak a b c d) ⟨ha.1,left⟩ budget
    exact ((flow.price peak .left).trans h).trans (by norm_num)
  rcases le_total 1.55 a with high | hi
  · exact (flow.price peak .high).trans (dominate_overlap (ranges .high peak a b c d)
      ⟨high,ha.2⟩ budget)
  rcases le_total 0.8 a with mid | top
  · exact (flow.price peak .mid).trans (dominate_mid_overlap (ranges .mid peak a b c d)
      ⟨mid,hi⟩ budget)
  have small : |a| ≤ 0.8 := abs_le.mpr ⟨lo,top⟩
  rcases le_total 4 (d^2) with large | hd
  · exact parity_price flow peak small (.inr large)
  rcases le_total a (-0.6) with neg | pos
  · exact (flow.price peak .left).trans (left_inner (ranges .left peak a b c d) ⟨lo,neg⟩ hd)
  rcases le_total 0.6 a with right | center
  · exact (flow.price peak .mid).trans (mid_inner (ranges .mid peak a b c d) ⟨right,top⟩ hd)
  exact parity_price flow peak small (.inl (abs_le.mpr ⟨pos,center⟩))

theorem Evolution.absolute (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    |(f T 1).re| ≤ 1.6611 + 0.192 * (a^2 + b^2 + c^2 + d^2/2 + ‖f 0‖^2) := by
  obtain ⟨g,turn,launch,reading⟩ := flow.flip
  have h := turn.support peak (by rwa [neg_sq])
  rw [launch, reading, neg_sq] at h
  exact abs_le.mpr ⟨by linarith only [h], sub_le_iff_le_add.mp (flow.support peak budget)⟩

theorem ClassicalSolution.support (sol : ClassicalSolution a b c d T u)
    (peak : LinearPeak T) (budget : spend a b c d ≤ 4) :
    |Physical.observation (u T)| ≤ 1.6611 + 0.192 * (spend a b c d + Physical.launch (u 0)) := by
  obtain ⟨f,flow,energy,reading⟩ := sol.sector
  rw [spend_eq] at budget ⊢
  rw [reading]
  linarith only [flow.absolute peak budget, energy]

theorem ClassicalSolution.absolute (sol : ClassicalSolution a b c d T u)
    (peak : LinearPeak T) (budget : spend a b c d + Physical.launch (u 0) ≤ 4) :
    |Physical.observation (u T)| ≤ 2.4291 := by
  obtain ⟨f,_,energy,_⟩ := sol.sector
  have h := (le_add_of_nonneg_right ((sq_nonneg _).trans energy)).trans budget
  linarith only [sol.support peak h, budget]

theorem ClassicalSolution.absolute_polar {ρ θ : ℝ}
    (sol : ClassicalSolution a (ρ*Real.cos θ) (ρ*Real.sin θ) d T u)
    (peak : LinearPeak T) (budget : a^2 + ρ^2 + d^2/2 + Physical.launch (u 0) ≤ 4) :
    |Physical.observation (u T)| ≤ 2.4291 :=
  sol.absolute peak (by rwa [spend_polar])

/-- The stronger mean of absolute readings permits different signs and
different phases in the individual columns. -/
theorem mixture {ι : Type*} {s : Finset ι} {w A B C D : ι → ℝ}
    {U : ι → ℝ → Physical.RealScalar} (peak : LinearPeak T)
    (sol : ∀ i ∈ s, ClassicalSolution (A i) (B i) (C i) (D i) T (U i))
    (localCost : ∀ i ∈ s, spend (A i) (B i) (C i) (D i) ≤ 4)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (spend (A i) (B i) (C i) (D i) + Physical.launch (U i 0)) ≤ 4) :
    ∑ i ∈ s, w i * |Physical.observation (U i T)| ≤ 2.4291 := by
  refine (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((sol i hi).support peak (localCost i hi)) (hw i hi)).trans ?_
  simp only [mul_add (w _) (1.6611:ℝ), mul_left_comm (w _) (0.192:ℝ), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, mass, one_mul]
  linarith only [budget]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.support

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.absolute_polar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.absolute_polar

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.mixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.mixture
