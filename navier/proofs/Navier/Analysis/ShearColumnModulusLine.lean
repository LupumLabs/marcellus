import Navier.Analysis.ShearColumnModulus

/-!
# From the bounded detector check to arbitrary physical mixtures

Work in coordinates in which the leading wave is a cosine. Translation
of the detector then gives a unit projection of the complex reading.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Real Small

set_option autoImplicit false
noncomputable section

variable {a b c d T : ℝ} {f : ℝ → Sector} {u : ℝ → Physical.RealScalar}

/-- No detector calculation is needed at large spend. -/
theorem Evolution.exterior_price (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (big : 25 ≤ a^2+b^2+c^2+d^2/2) :
    ‖f T 1‖ ≤ 1.63 + 0.192*(a^2+b^2+c^2+d^2/2 + ‖f 0‖^2) := by
  have bound : ‖total f T‖ ≤ 6*exp T + ‖f 0‖ := by
    refine Small.compare (g := fun s => 6*exp s + ‖f 0‖) (total_cont flow)
      (by fun_prop) ?_ (fun _ _ => by positivity) ?_ (right_mem_Icc.mpr peak.mem.1)
    · simp only [total, exp_zero, one_smul, mul_one]
      exact (norm_add_le _ _).trans (by rw [bg_norm, add_comm])
    intro t ht _
    obtain ⟨w,hw,row⟩ := total_row flow ht
    exact ⟨_,_,hw,((hasDerivAt_exp t).const_mul 6).add_const _,row.work⟩
  have coord := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (f T + background) 1
  rw [lp.coeFn_add, Pi.add_apply, show background 1 = 0 by simp [background], add_zero] at coord
  rw [total, norm_smul, Real.norm_of_nonneg (exp_pos T).le] at bound
  have h := mul_le_mul_of_nonneg_left bound (exp_pos (-T)).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, mul_add,
    mul_left_comm, ← exp_add, neg_add_cancel, exp_zero] at h
  linarith only [h, coord, big, mul_le_mul_of_nonneg_right peak.coordinate.2.le
    (norm_nonneg (f 0)), sq_nonneg (0.384*‖f 0‖-0.523), norm_nonneg (f 0)]

/-- The analytic interface to the numerical cover. In particular the
quantifier includes points between nodes. -/
def Covered (T upper : ℝ) : Prop :=
  ∀ a b c : ℝ, a^2+b^2+c^2 < 25 → ∃ W, Detector a b c T W ∧
    Detector.triangle T W - 0.192*(a^2+b^2+c^2) ≤ upper

def reading (u : Physical.RealScalar) := Physical.project (Physical.embed u) 1

theorem ClassicalSolution.modulus (sol : ClassicalSolution a b c d T u)
    (peak : LinearPeak T) (cover : Covered T 1.63) :
    ‖reading (u T)‖ ≤ 1.63 + 0.192*(spend a b c d + Physical.launch (u 0)) := by
  have energy : ‖Physical.project (Physical.embed (u 0))‖^2 ≤ Physical.launch (u 0) := by
    rw [Physical.launch_eq]
    exact Physical.energy_le (fun _ _ => Complex.conj_ofReal _)
  rw [spend_eq, reading]
  rcases lt_or_ge (a^2+b^2+c^2) 25 with small|big
  · obtain ⟨W,h,price⟩ := cover a b c small
    linarith only [h.modulus sol.evolution peak.mem.1, energy, price, sq_nonneg d]
  linarith only [sol.evolution.exterior_price peak (by linarith only [big, sq_nonneg d]), energy]

theorem modulus_mixture {ι : Type*} {s : Finset ι} {w A B C D : ι → ℝ}
    {U : ι → ℝ → Physical.RealScalar} (peak : LinearPeak T) (cover : Covered T 1.63)
    (sol : ∀ i ∈ s, ClassicalSolution (A i) (B i) (C i) (D i) T (U i))
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (spend (A i) (B i) (C i) (D i) + Physical.launch (U i 0)) ≤ 4) :
    ∑ i ∈ s, w i * ‖reading (U i T)‖ ≤ 2.398 := by
  refine (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((sol i hi).modulus peak cover) (hw i hi)).trans ?_
  simp only [mul_add (w _) (1.63:ℝ), mul_left_comm (w _) (0.192:ℝ), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, mass, one_mul]
  linarith only [budget]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.exterior_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.exterior_price

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.modulus

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.modulus_mixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.modulus_mixture
