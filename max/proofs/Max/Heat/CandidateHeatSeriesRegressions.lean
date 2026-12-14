import Max.Heat.CandidateHeatSeries
import Max.Heat.CandidateHeatRegressions

/-!
# Series-split regressions

The source triangle has free cell `x`, electrodes `(a, b)` at `(1, 0)` V and faces
`a→x`, `x→b`, `a→b` with resistances `(1, 1, 2)` Ω, motional voltages `(1/2, 1/2, −1/2)` V
and injection `1` A. Its steady heat is `21/8` W.
-/

namespace Max.CandidateHeat.SeriesRegressions

open Max.CurrentCertificate (Circuit Node)

set_option autoImplicit false

/-- The source triangle. -/
def source : Circuit 1 2 3 where
  tail := ![.electrode 0, .cell 0, .electrode 0]
  head := ![.cell 0, .electrode 1, .electrode 1]
  conductance := ![1, 1, 1 / 2]
  conductance_pos := by decide +kernel
  electrodePotential := ![1, 0]
  motionalVoltage := ![1 / 2, 1 / 2, -1 / 2]
  portInflow := ![1]

/-- Cancel and near probe rows on the source, in volts. -/
def cancel : Fin 3 → Rat := ![3, -1, 0]
def near : Fin 3 → Rat := ![3, -1, 1 / 8]

/-- Split `a→x` into two half-ohm segments, each with `1/4` V of motional drop. -/
def splitNear : SeriesSplit source where
  face := 0
  firstConductance := 2
  secondConductance := 2
  first_pos := by decide +kernel
  second_pos := by decide +kernel
  resistance_sum := by decide +kernel
  firstDrive := 1 / 4
  secondDrive := 1 / 4
  drive_sum := by decide +kernel

/-- Split the electrode-to-electrode face `a→b` into two one-ohm segments. -/
def splitTerminal : SeriesSplit source where
  face := 2
  firstConductance := 1
  secondConductance := 1
  first_pos := by decide +kernel
  second_pos := by decide +kernel
  resistance_sum := by decide +kernel
  firstDrive := -1 / 4
  secondDrive := -1 / 4
  drive_sum := by decide +kernel

private def isElectrode {cells electrodes : Nat} : Node cells electrodes → Bool
  | .cell _ => false
  | .electrode _ => true

private theorem source_heat : source.IsSteadyHeat (21 / 8) :=
  ⟨![1], (source.checkFeasible_iff _).mp (by decide +kernel), by decide +kernel⟩

private theorem source_work (w : Fin 3 → Rat) (W : Rat) (h : Max.SteadyDriveResponse.driveWork w
    (source.replay ![1]) = W) : IsSteadyWork source w W :=
  ⟨![1], (source.checkFeasible_iff _).mp (by decide +kernel), h⟩

/-- Splitting `a→x` keeps heat `21/8` W, cancel work `0` W and near work `1/32` W when each
probe drop of `3` V is split as `3/2 + 3/2`. -/
theorem splitNear_reuse :
    splitNear.target.IsSteadyHeat (21 / 8) ∧
    IsSteadyWork splitNear.target (splitNear.probe cancel (3 / 2) (3 / 2)) 0 ∧
    IsSteadyWork splitNear.target (splitNear.probe near (3 / 2) (3 / 2)) (1 / 32) := by
  refine ⟨(splitNear.isSteadyHeat_iff _).mpr source_heat,
    (splitNear.isSteadyWork_iff cancel (by decide +kernel) _).mpr
      (source_work _ _ (by decide +kernel)),
    (splitNear.isSteadyWork_iff near (by decide +kernel) _).mpr
      (source_work _ _ (by decide +kernel))⟩

/-- Splitting the electrode-to-electrode face keeps heat `21/8` W. After the split no face
joins two electrodes and none is a self-loop, as Rust admission requires. -/
theorem splitTerminal_reuse :
    splitTerminal.target.IsSteadyHeat (21 / 8) ∧
    isElectrode (source.tail 2) = true ∧ isElectrode (source.head 2) = true ∧
    (∀ e, !(isElectrode (splitTerminal.target.tail e) && isElectrode (splitTerminal.target.head e)))
      ∧ (∀ e, splitTerminal.target.tail e ≠ splitTerminal.target.head e) :=
  ⟨(splitTerminal.isSteadyHeat_iff _).mpr source_heat, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

open Max.CandidateHeat.Regressions (reweighted series steadyPotential)

/-- The subdivision target's segments `a→y`, `y→x` are the conductances of `splitNear`. No
split of the source face `a→x` has the reweighted target's segment conductances, and no
steady heat of the source is a steady heat of the reweighted target. -/
theorem reweighting_isNotSeries :
    splitNear.face = 0 ∧ splitNear.firstConductance = series.conductance 0 ∧
    splitNear.secondConductance = series.conductance 1 ∧
    (∀ s : SeriesSplit source, s.face = 0 →
      ¬ (s.firstConductance = reweighted.conductance 0 ∧
        s.secondConductance = reweighted.conductance 1)) ∧
    ∀ H : Rat, source.IsSteadyHeat H → ¬ reweighted.IsSteadyHeat H := by
  have hHeat : reweighted.IsSteadyHeat (345 / 136) :=
    ⟨steadyPotential, (reweighted.checkFeasible_iff _).mp (by decide +kernel), by decide +kernel⟩
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rintro s hFace ⟨h₁, h₂⟩
    have hSum := s.resistance_sum
    rw [h₁, h₂, hFace] at hSum
    exact absurd hSum (by decide +kernel)
  · intro H hSource hTarget
    rw [source.isSteadyHeat_unique hSource source_heat] at hTarget
    exact absurd (reweighted.isSteadyHeat_unique hTarget hHeat) (by decide +kernel)

end Max.CandidateHeat.SeriesRegressions

/-- info: 'Max.CandidateHeat.SeriesRegressions.splitNear_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesRegressions.splitNear_reuse

/-- info: 'Max.CandidateHeat.SeriesRegressions.splitTerminal_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesRegressions.splitTerminal_reuse

/-- info: 'Max.CandidateHeat.SeriesRegressions.reweighting_isNotSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesRegressions.reweighting_isNotSeries
