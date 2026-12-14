import Max.Heat.CandidateHeat

/-!
# Replayable candidate certificate

The checker replays only finite sums and comparisons: every free row of the candidate,
every free row of each adjoint, the primal residual energy, each adjoint residual energy,
and the squared radius. It forms no square root and solves nothing. Probe rows are
ordered fixed voltages supplied beside the circuit.
-/

namespace Max.CandidateHeat

open Max.CurrentCertificate (Circuit finiteSum)
open Max.SteadyDriveResponse (Balanced driveWork)

set_option autoImplicit false

/-- Candidate evidence: a current, a potential, one adjoint pair per observable and radii. -/
structure Evidence (cells faces probes : Nat) where
  current : Fin faces → Rat
  potential : Fin cells → Rat
  heatAdjoint : Fin faces → Rat
  heatMultiplier : Fin cells → Rat
  probeAdjoint : Fin probes → Fin faces → Rat
  probeMultiplier : Fin probes → Fin cells → Rat
  energy : Rat
  adjointEnergy : Rat
  radius : Rat

/-- Exact rational heat and ordered probe-work intervals. -/
structure Enclosure (probes : Nat) where
  heatLower : Rat
  heatUpper : Rat
  workLower : Fin probes → Rat
  workUpper : Fin probes → Rat

/-- The first failed replay stage. -/
inductive Refusal where
  | rowImbalance
  | adjointImbalance
  | residual
  | adjointResidual
  | radius
  deriving DecidableEq, Repr

namespace Evidence

variable {cells electrodes faces probes : Nat} (c : Circuit cells electrodes faces)
  (W : Fin probes → Fin faces → Rat) (ev : Evidence cells faces probes)

/-- Every free row of the current has zero outflow. -/
def checkBalanced (a : Fin faces → Rat) : Bool :=
  (List.ofFn fun v : Fin cells => v).all fun v => decide (c.outflow a v = 0)

theorem checkBalanced_iff (a : Fin faces → Rat) : checkBalanced c a = true ↔ Balanced c a := by
  simp [checkBalanced, Balanced, List.mem_ofFn]

/-- `A j = q` on every free row. -/
def checkRows : Bool := c.checkFeasible ev.current

/-- `A a = 0` on every free row for the heat adjoint and each probe adjoint. -/
def checkAdjoints : Bool :=
  checkBalanced c ev.heatAdjoint &&
    (List.ofFn fun k : Fin probes => k).all fun k => checkBalanced c (ev.probeAdjoint k)

/-- `E ≥ Σ g r²` for the primal residual. -/
def checkResidual : Bool := decide (dualEnergy c (residual c ev.current ev.potential) ≤ ev.energy)

/-- `Z ≥ Σ g t²` for the heat adjoint residual and each probe adjoint residual. -/
def checkAdjointResiduals : Bool :=
  decide (dualEnergy c (adjointResidual c c.offset ev.heatAdjoint ev.heatMultiplier) ≤
      ev.adjointEnergy) &&
    (List.ofFn fun k : Fin probes => k).all fun k =>
      decide (dualEnergy c (adjointResidual c (W k) (ev.probeAdjoint k) (ev.probeMultiplier k)) ≤
        ev.adjointEnergy)

/-- `μ ≥ 0` and `μ² ≥ E Z`. -/
def checkRadius : Bool := decide (0 ≤ ev.radius) && decide (ev.energy * ev.adjointEnergy ≤ ev.radius ^ 2)

/-- The candidate intervals, meaningful only after every check passes. -/
def enclosure : Enclosure probes where
  heatLower := max 0 (c.heat ev.current - ev.energy -
    2 * correction c ev.heatAdjoint ev.current - 2 * ev.radius)
  heatUpper := c.heat ev.current - 2 * correction c ev.heatAdjoint ev.current + 2 * ev.radius
  workLower k := driveWork (W k) ev.current - correction c (ev.probeAdjoint k) ev.current - ev.radius
  workUpper k := driveWork (W k) ev.current - correction c (ev.probeAdjoint k) ev.current + ev.radius

/-- Replay the checks in order and return the intervals or the first refusal. -/
def certify : Except Refusal (Enclosure probes) :=
  if !checkRows c ev then .error .rowImbalance
  else if !checkAdjoints c ev then .error .adjointImbalance
  else if !checkResidual c ev then .error .residual
  else if !checkAdjointResiduals c W ev then .error .adjointResidual
  else if !checkRadius ev then .error .radius
  else .ok (enclosure c W ev)

/-- Checker-shaped candidate enclosure. Every hypothesis is a finite sum compared with a
rational, or a sign. The conclusion is that of `candidateHeat_enclosure` and
`candidateWork_enclosure` with one shared `E`, `Z` and `μ`. -/
theorem enclosure_of_replay
    (hRows : ∀ v, finiteSum (fun e => c.incidence v e * ev.current e) = c.portInflow v)
    (hHeatBalanced : ∀ v, finiteSum (fun e => c.incidence v e * ev.heatAdjoint e) = 0)
    (hProbeBalanced : ∀ k v, finiteSum (fun e => c.incidence v e * ev.probeAdjoint k e) = 0)
    (hEnergy : finiteSum (fun e => c.conductance e *
      (ev.current e / c.conductance e - c.offset e - c.gradient ev.potential e) ^ 2) ≤ ev.energy)
    (hHeatAdjoint : finiteSum (fun e => c.conductance e *
      (ev.heatAdjoint e / c.conductance e - c.offset e - c.gradient ev.heatMultiplier e) ^ 2) ≤
        ev.adjointEnergy)
    (hProbeAdjoint : ∀ k, finiteSum (fun e => c.conductance e *
      (ev.probeAdjoint k e / c.conductance e - W k e - c.gradient (ev.probeMultiplier k) e) ^ 2) ≤
        ev.adjointEnergy)
    (hRadius : 0 ≤ ev.radius) (hProduct : ev.energy * ev.adjointEnergy ≤ ev.radius ^ 2) :
    (∃! H : Rat, c.IsSteadyHeat H ∧
      max 0 (c.heat ev.current - ev.energy - 2 * correction c ev.heatAdjoint ev.current -
        2 * ev.radius) ≤ H ∧
      H ≤ c.heat ev.current - 2 * correction c ev.heatAdjoint ev.current + 2 * ev.radius) ∧
    ∀ k, ∃! V : Rat, IsSteadyWork c (W k) V ∧
      driveWork (W k) ev.current - correction c (ev.probeAdjoint k) ev.current - ev.radius ≤ V ∧
      V ≤ driveWork (W k) ev.current - correction c (ev.probeAdjoint k) ev.current + ev.radius := by
  have hj : c.Feasible ev.current := hRows
  have hE : c.gap ev.potential ev.current ≤ ev.energy :=
    (dualEnergy_residual_eq_gap c _ _).symm.le.trans hEnergy
  exact ⟨candidateHeat_enclosure c hj hE hHeatBalanced hHeatAdjoint hRadius hProduct,
    fun k => candidateWork_enclosure c hj hE (hProbeBalanced k) (hProbeAdjoint k) hRadius hProduct⟩

/-- Passing every check yields the certified enclosure. -/
theorem certify_eq_ok {c : Circuit cells electrodes faces} {W : Fin probes → Fin faces → Rat}
    {ev : Evidence cells faces probes} (hRows : checkRows c ev = true)
    (hAdj : checkAdjoints c ev = true) (hRes : checkResidual c ev = true)
    (hAdjRes : checkAdjointResiduals c W ev = true) (hRad : checkRadius ev = true) :
    certify c W ev = .ok (enclosure c W ev) := by
  simp [certify, hRows, hAdj, hRes, hAdjRes, hRad]

/-- Refusal order: a row imbalance is reported first. -/
theorem certify_eq_rowImbalance {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes}
    (hRows : checkRows c ev = false) : certify c W ev = .error .rowImbalance := by
  simp [certify, hRows]

/-- Refusal order: with balanced rows, an adjoint imbalance is reported next. -/
theorem certify_eq_adjointImbalance {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes}
    (hRows : checkRows c ev = true) (hAdj : checkAdjoints c ev = false) :
    certify c W ev = .error .adjointImbalance := by
  simp [certify, hRows, hAdj]

/-- Refusal order: with balanced rows and adjoints, the primal residual check is next. -/
theorem certify_eq_residual {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes}
    (hRows : checkRows c ev = true) (hAdj : checkAdjoints c ev = true)
    (hRes : checkResidual c ev = false) : certify c W ev = .error .residual := by
  simp [certify, hRows, hAdj, hRes]

/-- Refusal order: after the primal residual, the adjoint residual checks are next. -/
theorem certify_eq_adjointResidual {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes}
    (hRows : checkRows c ev = true) (hAdj : checkAdjoints c ev = true)
    (hRes : checkResidual c ev = true) (hAdjRes : checkAdjointResiduals c W ev = false) :
    certify c W ev = .error .adjointResidual := by
  simp [certify, hRows, hAdj, hRes, hAdjRes]

/-- Refusal order: the radius check is last. -/
theorem certify_eq_radius {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes}
    (hRows : checkRows c ev = true) (hAdj : checkAdjoints c ev = true)
    (hRes : checkResidual c ev = true) (hAdjRes : checkAdjointResiduals c W ev = true)
    (hRad : checkRadius ev = false) : certify c W ev = .error .radius := by
  simp [certify, hRows, hAdj, hRes, hAdjRes, hRad]

/-- Every refusal names the first failed stage, and every earlier stage passed. -/
theorem certify_eq_error {c : Circuit cells electrodes faces}
    {W : Fin probes → Fin faces → Rat} {ev : Evidence cells faces probes} {r : Refusal}
    (h : certify c W ev = .error r) :
    match r with
    | .rowImbalance => checkRows c ev = false
    | .adjointImbalance => checkRows c ev = true ∧ checkAdjoints c ev = false
    | .residual => checkRows c ev = true ∧ checkAdjoints c ev = true ∧ checkResidual c ev = false
    | .adjointResidual => checkRows c ev = true ∧ checkAdjoints c ev = true ∧
        checkResidual c ev = true ∧ checkAdjointResiduals c W ev = false
    | .radius => checkRows c ev = true ∧ checkAdjoints c ev = true ∧ checkResidual c ev = true ∧
        checkAdjointResiduals c W ev = true ∧ checkRadius ev = false := by
  unfold certify at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ <;> cases h <;>
    simp_all only [Bool.not_eq_true', Bool.not_eq_false, and_self]

/-- Soundness of the replay: an accepted record encloses the steady heat and every probe. -/
theorem certify_sound {c : Circuit cells electrodes faces} {W : Fin probes → Fin faces → Rat}
    {ev : Evidence cells faces probes} {enc : Enclosure probes} (h : certify c W ev = .ok enc) :
    (∃! H : Rat, c.IsSteadyHeat H ∧ enc.heatLower ≤ H ∧ H ≤ enc.heatUpper) ∧
    ∀ k, ∃! V : Rat, IsSteadyWork c (W k) V ∧ enc.workLower k ≤ V ∧ V ≤ enc.workUpper k := by
  unfold certify at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅
  cases h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h₁ h₂ h₃ h₄ h₅
  simp only [checkAdjoints, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, checkBalanced_iff] at h₂
  simp only [checkAdjointResiduals, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at h₄
  simp only [checkRadius, Bool.and_eq_true, decide_eq_true_eq] at h₅
  simp only [checkResidual, decide_eq_true_eq] at h₃
  have hj : c.Feasible ev.current := (c.checkFeasible_iff _).mp h₁
  exact enclosure_of_replay c W ev hj h₂.1 h₂.2 h₃ h₄.1 h₄.2 h₅.1 h₅.2

end Evidence

end Max.CandidateHeat

/-- info: 'Max.CandidateHeat.Evidence.enclosure_of_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.enclosure_of_replay

/-- info: 'Max.CandidateHeat.Evidence.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_sound

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_rowImbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_rowImbalance

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_adjointImbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_adjointImbalance

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_residual

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_adjointResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_adjointResidual

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_radius

/-- info: 'Max.CandidateHeat.Evidence.certify_eq_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Evidence.certify_eq_error
