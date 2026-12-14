import Navier.Analysis.ShearColumnAccount
import Navier.Analysis.ShearColumnExterior
import Navier.Analysis.ShearColumnPhysicalClassical

/-!
# Physical observation at the linear peak for a two-harmonic velocity

All four enclosures use the same time grid and the same two paths.
The scalar may have arbitrary other vertical frequencies at launch.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Set Replay

set_option autoImplicit false
noncomputable section

variable {a b T : ℝ} {f : ℝ → Sector} {u : ℝ → Physical.RealScalar}

theorem Evolution.peak_bound (flow : Evolution a b T f) (peak : LinearPeak T)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38)) :
    (f T 1).re ≤ 1.668531522548 + 0.192 * (a^2 + b^2 + ‖f 0‖^2) := by
  obtain ⟨ll,hl,lh,hh⟩ := corners peak
  exact flow.rectangle (S := strip) mem_strip (support peak false) (support peak true)
    (ll.mono (by norm_num)) (hl.mono (by norm_num)) lh (hh.mono (by norm_num)) ha hb

namespace Physical

theorem ClassicalSolution.peak_bound (sol : ClassicalSolution a b T u) (peak : LinearPeak T)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38)) :
    observation (u T) ≤ 1.668531522548 + 0.192 * (spend a b + launch (u 0)) := by
  obtain ⟨f,flow,energy,reading⟩ := sol.sector
  rw [reading, spend_eq]
  linarith only [energy, flow.peak_bound peak ha hb]

theorem ClassicalSolution.budget_four (sol : ClassicalSolution a b T u) (peak : LinearPeak T)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38))
    (budget : spend a b + launch (u 0) ≤ 4) :
    observation (u T) ≤ 2.436531522548 := by
  linarith only [budget, sol.peak_bound peak ha hb]

end Physical
end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.peak_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Evolution.peak_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.ClassicalSolution.budget_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.ClassicalSolution.budget_four
