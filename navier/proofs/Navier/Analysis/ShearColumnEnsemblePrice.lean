import Navier.Analysis.ShearColumnEnsemble
import Navier.Analysis.ShearColumnEnsembleExistence
import Navier.Analysis.ShearColumnEnsembleReplay

/-!
# A family floor, not a physical price

The two atoms have identical launch costs and total energy. At the
switch their sensor-band variance jumps. A physical constant-velocity
path cannot do this. The averaged quadratic storage cannot detect it.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

set_option autoImplicit false

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  {T C : ℝ} {D : ℝ → ℝ}

/-- Includes the entire allowance for a time-dependent generator defect. -/
theorem separation (test : Certificate X T C D) (time : T ∈ Set.Icc 0.64829497290 0.64829497291)
    (valid : Replay.first.Valid ∧ Replay.second.Valid) :
    1.7431988743 < C + (D T - D 0) := by
  have pos : 0 < T := by linarith only [time.1]
  obtain ⟨s,r,A,left,right,hs,hr,ha⟩ := witness pos
  have h := obstruction test (show T/2 ∈ Set.Ioo 0 T from
    ⟨by linarith only [pos],by linarith only [pos]⟩) left right
  rw [hs,hr,ha] at h
  linarith only [h,(Replay.endpoints valid time left right hs hr ha).1]

theorem floor (test : Certificate X T C D) (time : T ∈ Set.Icc 0.64829497290 0.64829497291) :
    1.7431988743 < C + (D T - D 0) :=
  separation test time Replay.budgets

/-- Two one-sided values at the same time cannot both equal the
sensor energy of a continuous scalar path. -/
theorem switch_jump (time : T ∈ Set.Icc 0.64829497290 0.64829497291) :
    ∃ s r A : ℝ → ℝ, Slab s r A (18/5) (-12/13) (5/13) 0 (T/2) ∧
      Slab s r A (18/5) (-3/5) (4/5) (T/2) T ∧
      s 0 = 6.93 ∧ r 0 = 0.19 ∧ A 0 = 0.17 ∧
      11.91 < (r (T/2)^2 + (A (T/2)*(4/5))^2) - (r (T/2)^2 + (A (T/2)*(5/13))^2) := by
  obtain ⟨s,r,A,left,right,hs,hr,ha⟩ := witness (show 0 < T by linarith only [time.1])
  exact ⟨s,r,A,left,right,hs,hr,ha,(Replay.endpoints Replay.budgets time left right hs hr ha).2.2⟩

end Navier.Shear.Nonlinear.Column.Ensemble

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.separation

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.floor

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.switch_jump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.switch_jump
