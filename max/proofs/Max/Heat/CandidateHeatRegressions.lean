import Max.Heat.CandidateHeatChecker
import Max.Heat.CandidateHeatDual

/-!
# Exact candidate-certificate regressions

The fixture is the reweighted two-row target: free rows `(x, y)`, electrodes `(a, b)` at
`(1, 0)` V, faces `a→y`, `y→x`, `x→b`, `a→b` with resistances `(1/2, 5/8, 1, 2)` Ω,
motional voltages `(1/4, 1/4, 1/2, −1/2)` V and injection `(1, 0)` A. The probes are
cancel, near and drive reference. The exact subdivision has `5/8` replaced by `1/2`.
The face `a→b` joins two electrodes, which `Circuit::new` in Rust refuses.
-/

namespace Max.CandidateHeat.Regressions

open Max.CurrentCertificate (Circuit Node PortResponseData)
open Max.SteadyDriveResponse (Balanced driveWork)
open Max.CandidateHeat.Evidence

set_option autoImplicit false

/-- The reweighted two-row target. -/
def reweighted : Circuit 2 2 4 where
  tail := ![.electrode 0, .cell 1, .cell 0, .electrode 0]
  head := ![.cell 1, .cell 0, .electrode 1, .electrode 1]
  conductance := ![2, 8 / 5, 1, 1 / 2]
  conductance_pos := by decide +kernel
  electrodePotential := ![1, 0]
  motionalVoltage := ![1 / 4, 1 / 4, 1 / 2, -1 / 2]
  portInflow := ![1, 0]

/-- The exact series subdivision of the source edge `a→x`. -/
def series : Circuit 2 2 4 :=
  { reweighted with conductance := ![2, 2, 1, 1 / 2], conductance_pos := by decide +kernel }

/-- Cancel, near and drive-reference probe rows, in volts. -/
def probes : Fin 3 → Fin 4 → Rat :=
  ![![3 / 2, 3 / 2, -1, 0], ![3 / 2, 3 / 2, -1, 1 / 8], ![1 / 4, 1 / 4, 1 / 2, -1 / 2]]

/-- The transported source current and potential. -/
def candidate : Fin 4 → Rat := ![1 / 2, 1 / 2, 3 / 2, 1 / 4]
def candidatePotential : Fin 2 → Rat := ![1, 1]

/-- An exact steady potential of the reweighted target. -/
def steadyPotential : Fin 2 → Rat := ![33 / 34, 69 / 68]

/-- The exact reweighted probe works. -/
def fixtureWork : Fin 3 → Rat := ![-1 / 17, -15 / 544, 115 / 136]

/-- The fixture's candidate with its four exact adjoints and `E = 1/160` W. -/
def fixtureEvidence : Evidence 2 4 3 where
  current := candidate
  potential := candidatePotential
  heatAdjoint := ![16 / 17, 16 / 17, 16 / 17, 1 / 4]
  heatMultiplier := ![15 / 34, 53 / 68]
  probeAdjoint := ![![16 / 17, 16 / 17, 16 / 17, 0], ![16 / 17, 16 / 17, 16 / 17, 1 / 16],
    ![8 / 17, 8 / 17, 8 / 17, -1 / 4]]
  probeMultiplier := ![![33 / 17, 35 / 34], ![33 / 17, 35 / 34], ![-1 / 34, 1 / 68]]
  energy := 1 / 160
  adjointEnergy := 0
  radius := 0

private theorem steadyHeat_of_check {cells electrodes faces : Nat}
    {c : Circuit cells electrodes faces} {p : Fin cells → Rat} {H : Rat}
    (hCheck : c.checkFeasible (c.replay p) = true) (hHeat : c.heat (c.replay p) = H) :
    c.IsSteadyHeat H :=
  ⟨p, (c.checkFeasible_iff _).mp hCheck, hHeat⟩

private theorem steadyWork_of_check {cells electrodes faces : Nat}
    {c : Circuit cells electrodes faces} {p : Fin cells → Rat} {w : Fin faces → Rat} {W : Rat}
    (hCheck : c.checkFeasible (c.replay p) = true) (hWork : driveWork w (c.replay p) = W) :
    IsSteadyWork c w W :=
  ⟨p, (c.checkFeasible_iff _).mp hCheck, hWork⟩

private theorem reweighted_heat : reweighted.IsSteadyHeat (345 / 136) :=
  steadyHeat_of_check (p := steadyPotential) (by decide +kernel) (by decide +kernel)

private theorem candidate_feasible : reweighted.Feasible candidate :=
  (reweighted.checkFeasible_iff _).mp (by decide +kernel)

/-- The checker accepts the fixture and returns heat `[861/340, 1381/544]` W and the three
probes as the exact points `−1/17`, `−15/544` and `115/136` W. The steady heat is `345/136`. -/
theorem fixture_candidateEnclosure :
    certify reweighted probes fixtureEvidence = .ok (enclosure reweighted probes fixtureEvidence) ∧
    (enclosure reweighted probes fixtureEvidence).heatLower = 861 / 340 ∧
    (enclosure reweighted probes fixtureEvidence).heatUpper = 1381 / 544 ∧
    (1381 / 544 : Rat) - 861 / 340 = 1 / 160 ∧
    (∃! H : Rat, reweighted.IsSteadyHeat H ∧ 861 / 340 ≤ H ∧ H ≤ 1381 / 544) ∧
    reweighted.IsSteadyHeat (345 / 136) ∧
    ∀ k, IsSteadyWork reweighted (probes k) (fixtureWork k) := by
  have hOk : certify reweighted probes fixtureEvidence =
      .ok (enclosure reweighted probes fixtureEvidence) :=
    certify_eq_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hLower : (enclosure reweighted probes fixtureEvidence).heatLower = 861 / 340 := by
    decide +kernel
  have hUpper : (enclosure reweighted probes fixtureEvidence).heatUpper = 1381 / 544 := by
    decide +kernel
  have hWorkLower : ∀ k, (enclosure reweighted probes fixtureEvidence).workLower k =
      fixtureWork k := by decide +kernel
  have hWorkUpper : ∀ k, (enclosure reweighted probes fixtureEvidence).workUpper k =
      fixtureWork k := by decide +kernel
  obtain ⟨hHeat, hWork⟩ := certify_sound hOk
  rw [hLower, hUpper] at hHeat
  refine ⟨hOk, hLower, hUpper, by decide +kernel, hHeat, reweighted_heat, fun k => ?_⟩
  obtain ⟨V, ⟨hV, hLo, hHi⟩, _⟩ := hWork k
  rw [hWorkLower k] at hLo
  rw [hWorkUpper k] at hHi
  rwa [le_antisymm hHi hLo] at hV

/-- The port potential `L⁻¹ q` of the reweighted target. -/
def portPotential : Fin 2 → Rat := ![9 / 17, 4 / 17]

/-- The exact port potential as a one-column response at unit amplitude. -/
def portResponse : PortResponseData 2 4 1 where
  pattern := fun _ => ![1, 0]
  trial := fun _ => portPotential
  residualFlow := 0

/-- Exact adjoints on both sides: current centre `1381/544`, potential centre `216/85`,
gap `1/160`, and the dual centre is the steady heat `345/136`. The one-sided intervals meet
in `[1379/544, 1381/544]`, of width `1/272`. Both raw lower ends are positive, so clamping at
zero leaves them unchanged. -/
theorem fixture_dualPair :
    currentCentre reweighted fixtureEvidence.heatAdjoint candidate = 1381 / 544 ∧
    potentialCentre reweighted candidatePotential portPotential = 216 / 85 ∧
    reweighted.gap candidatePotential candidate = 1 / 160 ∧
    dualCentre reweighted fixtureEvidence.heatAdjoint candidate candidatePotential portPotential =
      345 / 136 ∧
    reweighted.IsSteadyHeat
      (dualCentre reweighted fixtureEvidence.heatAdjoint candidate candidatePotential portPotential) ∧
    max ((1381 / 544 : Rat) - 1 / 160) (216 / 85 - 1 / 160) = 1379 / 544 ∧
    min (1381 / 544 : Rat) (216 / 85) = 1381 / 544 ∧ (1381 / 544 : Rat) - 1379 / 544 = 1 / 272 := by
  have hBal : Balanced reweighted fixtureEvidence.heatAdjoint :=
    (checkBalanced_iff _ _).mp (by decide +kernel)
  have hk : ∀ v, reweighted.outflow (reweighted.gradientCurrent portPotential + 0) v =
      reweighted.portInflow v := by decide +kernel
  have hExact := dualPair_exact reweighted (u := candidatePotential) candidate_feasible hBal hk
    (ψ := fixtureEvidence.heatMultiplier) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hExact,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The current-side interval, `correctedHeatEnclosure` with the port response, and the dual
pair, all at zero adjoint radii, hold for the same steady heat. -/
theorem fixture_threeEnclosures :
    ∃! H : Rat, reweighted.IsSteadyHeat H ∧
      (861 / 340 ≤ H ∧ H ≤ 1381 / 544) ∧ (1379 / 544 ≤ H ∧ H ≤ 216 / 85) ∧
      (345 / 136 ≤ H ∧ H ≤ 345 / 136) := by
  have hValid : portResponse.Valid reweighted := (portResponse.check_iff _).mp (by decide +kernel)
  have hLoad : portResponse.load (fun _ => 1) = reweighted.portInflow :=
    funext (show ∀ v, portResponse.load (fun _ => 1) v = reweighted.portInflow v by decide +kernel)
  have hBal : Balanced reweighted fixtureEvidence.heatAdjoint :=
    (checkBalanced_iff _ _).mp (by decide +kernel)
  have h := dualPair_correctedHeat_enclosure reweighted portResponse hValid (fun _ => 1) hLoad
    (u := candidatePotential) (ψ := fixtureEvidence.heatMultiplier) (E := 1 / 160) (Z := 0)
    (μ := 0) (ρ := 0) (ν := 0) candidate_feasible (by decide +kernel) hBal (by decide +kernel)
    le_rfl (by decide +kernel) le_rfl (by decide +kernel) le_rfl (by decide +kernel)
  have h₁ : max 0 (reweighted.heat candidate - 1 / 160 -
      2 * correction reweighted fixtureEvidence.heatAdjoint candidate - 2 * 0) = 861 / 340 := by
    decide +kernel
  have h₂ : reweighted.heat candidate -
      2 * correction reweighted fixtureEvidence.heatAdjoint candidate + 2 * 0 = 1381 / 544 := by
    decide +kernel
  have h₃ : max 0 (portResponse.correctedCenter reweighted (fun _ => 1) candidatePotential -
      1 / 160 - 2 * 0) = 1379 / 544 := by decide +kernel
  have h₄ : portResponse.correctedCenter reweighted (fun _ => 1) candidatePotential + 2 * 0 =
      216 / 85 := by decide +kernel
  have h₅ : dualCentre reweighted fixtureEvidence.heatAdjoint candidate candidatePotential
      (portResponse.trialPotential fun _ => 1) - 0 = 345 / 136 := by decide +kernel
  have h₆ : dualCentre reweighted fixtureEvidence.heatAdjoint candidate candidatePotential
      (portResponse.trialPotential fun _ => 1) + 0 = 345 / 136 := by decide +kernel
  rwa [h₁, h₂, h₃, h₄, h₅, h₆] at h

/-- Without the drive-row adjoint, the energy-only route (`a = 0`, `ψ = 0`, `E = 1/144`,
`Z = 4`, `μ = 1/6`) leaves heat `[667/288, 287/96]` W unresolved at `41/16` W and wider
than `1/64` W. The exact probe adjoints resolve both `≤ 0` limits as points. -/
theorem workResolved_heatUnresolved :
    (∃! H : Rat, reweighted.IsSteadyHeat H ∧ 667 / 288 ≤ H ∧ H ≤ 287 / 96) ∧
    (667 / 288 : Rat) ≤ 41 / 16 ∧ (41 / 16 : Rat) < 287 / 96 ∧
    (1 / 64 : Rat) < 287 / 96 - 667 / 288 ∧
    (∃! V : Rat, IsSteadyWork reweighted (probes 0) V ∧ -1 / 17 ≤ V ∧ V ≤ -1 / 17) ∧
    (∃! V : Rat, IsSteadyWork reweighted (probes 1) V ∧ -15 / 544 ≤ V ∧ V ≤ -15 / 544) ∧
    (-1 / 17 : Rat) ≤ 0 ∧ (-15 / 544 : Rat) ≤ 0 := by
  have hHeat := candidateHeat_enclosure reweighted (u := candidatePotential) (ψ := 0)
    (E := 1 / 144) (Z := 4) (μ := 1 / 6) candidate_feasible (by decide +kernel)
    (balanced_zero reweighted) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl : max 0 (reweighted.heat candidate - 1 / 144 - 2 * correction reweighted 0 candidate -
      2 * (1 / 6)) = 667 / 288 := by decide +kernel
  have hu : reweighted.heat candidate - 2 * correction reweighted 0 candidate + 2 * (1 / 6) =
      287 / 96 := by decide +kernel
  rw [hl, hu] at hHeat
  have hWork (k : Fin 3) :
      ∃! V : Rat, IsSteadyWork reweighted (probes k) V ∧
        driveWork (probes k) candidate - correction reweighted (fixtureEvidence.probeAdjoint k)
          candidate - 0 ≤ V ∧
        V ≤ driveWork (probes k) candidate -
          correction reweighted (fixtureEvidence.probeAdjoint k) candidate + 0 :=
    candidateWork_enclosure reweighted (u := candidatePotential)
      (ψ := fixtureEvidence.probeMultiplier k) (E := 1 / 160) (Z := 0) candidate_feasible
      (by decide +kernel) ((checkBalanced_iff _ _).mp (by revert k; decide +kernel))
      (by revert k; decide +kernel) le_rfl (by decide +kernel)
  have h0 := hWork 0
  have h1 := hWork 1
  have e0l : driveWork (probes 0) candidate -
      correction reweighted (fixtureEvidence.probeAdjoint 0) candidate - 0 = -1 / 17 := by
    decide +kernel
  have e0u : driveWork (probes 0) candidate -
      correction reweighted (fixtureEvidence.probeAdjoint 0) candidate + 0 = -1 / 17 := by
    decide +kernel
  have e1l : driveWork (probes 1) candidate -
      correction reweighted (fixtureEvidence.probeAdjoint 1) candidate - 0 = -15 / 544 := by
    decide +kernel
  have e1u : driveWork (probes 1) candidate -
      correction reweighted (fixtureEvidence.probeAdjoint 1) candidate + 0 = -15 / 544 := by
    decide +kernel
  rw [e0l, e0u] at h0
  rw [e1l, e1u] at h1
  exact ⟨hHeat, by decide +kernel, by decide +kernel, by decide +kernel, h0, h1,
    by decide +kernel, by decide +kernel⟩

/-- The steady current plus `10⁻³ (1, 1, 1, 0)` A. -/
def perturbed : Fin 4 → Rat := ![8017 / 17000, 8017 / 17000, 25017 / 17000, 1 / 4]

/-- A probe with zero exact work on the reweighted target. -/
def zeroProbe : Fin 4 → Rat := ![3 / 2, 3 / 2, -1, 4 / 17]

/-- The intake control. Zero adjoints with the exact multipliers, `E = 9/4000000`,
`Z = 9/4` and `μ = 9/4000` settle heat below `41/16` W within `1/64` W, while the
zero-work probe stays in `[−1/4000, 17/4000]` W. Its centre is `1/500` W and its exact work
is zero, so every sound radius about that centre straddles zero. -/
theorem heatResolved_zeroWorkUnresolved :
    (∃! H : Rat, reweighted.IsSteadyHeat H ∧
      344931983 / 136000000 ≤ H ∧ H ≤ 346156289 / 136000000) ∧
    (346156289 / 136000000 : Rat) ≤ 41 / 16 ∧
    (346156289 / 136000000 : Rat) - 344931983 / 136000000 ≤ 1 / 64 ∧
    (∃! V : Rat, IsSteadyWork reweighted zeroProbe V ∧ -1 / 4000 ≤ V ∧ V ≤ 17 / 4000) ∧
    IsSteadyWork reweighted zeroProbe 0 ∧
    ∀ ν V : Rat, IsSteadyWork reweighted zeroProbe V → 1 / 500 - ν ≤ V → V ≤ 1 / 500 + ν →
      1 / 500 - ν ≤ 0 ∧ 0 < 1 / 500 + ν := by
  have hFeasible : reweighted.Feasible perturbed :=
    (reweighted.checkFeasible_iff _).mp (by decide +kernel)
  have hHeat := candidateHeat_enclosure reweighted (u := steadyPotential) (ψ := ![15 / 34, 53 / 68])
    (E := 9 / 4000000) (Z := 9 / 4) (μ := 9 / 4000) hFeasible (by decide +kernel)
    (balanced_zero reweighted) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl : max 0 (reweighted.heat perturbed - 9 / 4000000 - 2 * correction reweighted 0 perturbed -
      2 * (9 / 4000)) = 344931983 / 136000000 := by decide +kernel
  have hu : reweighted.heat perturbed - 2 * correction reweighted 0 perturbed + 2 * (9 / 4000) =
      346156289 / 136000000 := by decide +kernel
  rw [hl, hu] at hHeat
  have hWork := candidateWork_enclosure reweighted (w := zeroProbe) (u := steadyPotential)
    (ψ := ![33 / 17, 35 / 34]) (E := 9 / 4000000) (Z := 9 / 4) (μ := 9 / 4000) hFeasible
    (by decide +kernel) (balanced_zero reweighted) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have wl : driveWork zeroProbe perturbed - correction reweighted 0 perturbed - 9 / 4000 =
      -1 / 4000 := by decide +kernel
  have wu : driveWork zeroProbe perturbed - correction reweighted 0 perturbed + 9 / 4000 =
      17 / 4000 := by decide +kernel
  rw [wl, wu] at hWork
  have hZero : IsSteadyWork reweighted zeroProbe 0 :=
    steadyWork_of_check (p := steadyPotential) (by decide +kernel) (by decide +kernel)
  refine ⟨hHeat, by decide +kernel, by decide +kernel, hWork, hZero, fun ν V hV hLo hHi => ?_⟩
  rw [isSteadyWork_unique reweighted hV hZero] at hLo hHi
  constructor <;> linarith

/-- The objective gap `1/1088` W and twice it understate the heat error `65/544` W, because
`hᵀ e = 1/17` W. No symmetric interval of radius below `65/544` about `H(j)` holds the
steady heat, nor does `H(j) − gap`. Restoring `2 hᵀ e` gives the exact heat. -/
theorem objectiveGap_missesHeat :
    objective reweighted candidate - objective reweighted (reweighted.replay steadyPotential) =
      1 / 1088 ∧
    reweighted.heat candidate - reweighted.heat (reweighted.replay steadyPotential) = 65 / 544 ∧
    reweighted.heat (candidate - reweighted.replay steadyPotential) = 1 / 544 ∧
    driveWork reweighted.offset (candidate - reweighted.replay steadyPotential) = 1 / 17 ∧
    (∀ B : Rat, B < 65 / 544 → ¬ ∃ H : Rat, reweighted.IsSteadyHeat H ∧
      reweighted.heat candidate - B ≤ H ∧ H ≤ reweighted.heat candidate + B) ∧
    ¬ (∃ H : Rat, reweighted.IsSteadyHeat H ∧
      reweighted.heat candidate - reweighted.gap candidatePotential candidate ≤ H) := by
  have hHeat : reweighted.heat candidate = 85 / 32 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rintro B hB ⟨H, hH, hLo, _⟩
    rw [reweighted.isSteadyHeat_unique hH reweighted_heat, hHeat] at hLo
    linarith
  · rintro ⟨H, hH, hLo⟩
    rw [reweighted.isSteadyHeat_unique hH reweighted_heat,
      show reweighted.heat candidate - reweighted.gap candidatePotential candidate = 53 / 20 by
        decide +kernel] at hLo
    exact absurd hLo (by decide +kernel)

/-- The source-certified adjoints for the exact subdivision. -/
def seriesEvidence : Evidence 2 4 3 where
  current := candidate
  potential := candidatePotential
  heatAdjoint := ![1, 1, 1, 1 / 4]
  heatMultiplier := ![1 / 2, 3 / 4]
  probeAdjoint := ![![1, 1, 1, 0], ![1, 1, 1, 1 / 16], ![1 / 2, 1 / 2, 1 / 2, -1 / 4]]
  probeMultiplier := ![![2, 1], ![2, 1], ![0, 0]]
  energy := 0
  adjointEnergy := 0
  radius := 0

/-- Certified against the subdivision resistances, the transported record is exact:
heat `21/8` W. Replayed against the reweighted resistances it passes every row and adjoint
balance but fails the residual check with gap `1/160` W, and `21/8` is not the steady heat. -/
theorem staleResistance_rejectsCandidate :
    certify series probes seriesEvidence = .ok (enclosure series probes seriesEvidence) ∧
    (enclosure series probes seriesEvidence).heatLower = 21 / 8 ∧
    (enclosure series probes seriesEvidence).heatUpper = 21 / 8 ∧
    series.IsSteadyHeat (21 / 8) ∧
    checkRows reweighted seriesEvidence = true ∧ checkAdjoints reweighted seriesEvidence = true ∧
    checkResidual reweighted seriesEvidence = false ∧
    checkAdjointResiduals reweighted probes seriesEvidence = false ∧
    certify reweighted probes seriesEvidence = .error .residual ∧
    reweighted.gap candidatePotential candidate = 1 / 160 ∧
    ¬ reweighted.IsSteadyHeat (21 / 8) := by
  have hRows : checkRows reweighted seriesEvidence = true := by decide +kernel
  have hAdj : checkAdjoints reweighted seriesEvidence = true := by decide +kernel
  have hRes : checkResidual reweighted seriesEvidence = false := by decide +kernel
  have hSeries : series.IsSteadyHeat (21 / 8) :=
    steadyHeat_of_check (p := candidatePotential) (by decide +kernel) (by decide +kernel)
  refine ⟨certify_eq_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel, hSeries,
    hRows, hAdj, hRes, by decide +kernel, by simp [certify, hRows, hAdj, hRes], by decide +kernel,
    fun stale => ?_⟩
  exact absurd (reweighted.isSteadyHeat_unique stale reweighted_heat) (by decide +kernel)

/-- The single-cell complement example at `ε = t = 1/100`: free cell `u`, electrodes `a, b`, faces
`u→a`, `a→u`, `b→u` with resistances `(1, ε, ε)` and drive `t` on `b→u`. -/
def coupled : Circuit 1 2 3 where
  tail := ![.cell 0, .electrode 0, .electrode 1]
  head := ![.electrode 0, .cell 0, .cell 0]
  conductance := ![1, 100, 100]
  conductance_pos := by decide +kernel
  electrodePotential := 0
  motionalVoltage := ![0, 0, 1 / 100]
  portInflow := 0

/-- Retained and omitted balanced directions. -/
def retained : Fin 3 → Rat := ![1, 1, 0]
def omitted : Fin 3 → Rat := ![1, 0, 1]

/-- For `j = 0` the Gram blocks are `P = Q = 101/100`, `C = 1`, with `r_U = 0` and
`r_N = −1/100`. The complement `r_N² / (Q − C²/P)` is the exact squared error `101/20100` W,
the uncoupled `r_N²/Q = 1/10100` W is too small by `10201/201`, and the residual check
refuses `E = 1/10100` for every potential. -/
theorem coupledComplement :
    coupled.IsSteadyHeat (101 / 20100) ∧ Balanced coupled retained ∧ Balanced coupled omitted ∧
    coupled.heat retained = 101 / 100 ∧ coupled.heat omitted = 101 / 100 ∧
    coupled.weightedInner retained omitted = 1 ∧
    correction coupled retained 0 = 0 ∧ correction coupled omitted 0 = -1 / 100 ∧
    (correction coupled omitted 0) ^ 2 /
        (coupled.heat omitted - (coupled.weightedInner retained omitted) ^ 2 /
          coupled.heat retained) = 101 / 20100 ∧
    (correction coupled omitted 0) ^ 2 / coupled.heat omitted = 1 / 10100 ∧
    (101 / 20100 : Rat) / (1 / 10100) = 10201 / 201 ∧
    coupled.gap ![1 / 201] 0 = 101 / 20100 ∧
    ∀ u : Fin 1 → Rat, ¬ coupled.gap u 0 ≤ 1 / 10100 := by
  have hSteady : coupled.Steady ![1 / 201] := (coupled.checkFeasible_iff _).mp (by decide +kernel)
  have hZero : coupled.Feasible 0 := (coupled.checkFeasible_iff _).mp (by decide +kernel)
  have hError : coupled.heat (0 - coupled.replay ![1 / 201]) = 101 / 20100 := by decide +kernel
  refine ⟨⟨_, hSteady, by decide +kernel⟩, (checkBalanced_iff _ _).mp (by decide +kernel),
    (checkBalanced_iff _ _).mp (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun u hu => ?_⟩
  have h := error_heat_le_gap coupled hSteady hZero u
  rw [hError] at h
  exact absurd (h.trans hu) (by decide +kernel)

/-- Accepted at the boundary `E Z = μ²` with `E = 1/160`, `Z = 5/2` and `μ = 1/8`: zero
adjoints and exact multipliers leave adjoint residual energies `273/136`, `32/17`,
`4113/2176` and `81/136`. -/
def boundaryEvidence : Evidence 2 4 3 where
  current := candidate
  potential := candidatePotential
  heatAdjoint := 0
  heatMultiplier := ![15 / 34, 53 / 68]
  probeAdjoint := 0
  probeMultiplier := ![![33 / 17, 35 / 34], ![33 / 17, 35 / 34], ![-1 / 34, 1 / 68]]
  energy := 1 / 160
  adjointEnergy := 5 / 2
  radius := 1 / 8

/-- The boundary evidence with one millionth less radius. -/
def belowEvidence : Evidence 2 4 3 := { boundaryEvidence with radius := 1 / 8 - 1 / 1000000 }

/-- The checker accepts at `E Z = μ²` with positive residual bounds, returning heat
`[12/5, 93/32]` and works `[−1/8, 1/8]`, `[−3/32, 5/32]`, `[3/4, 1]`. One millionth less
radius is refused at the radius check. -/
theorem boundary_radius :
    (1 / 160 : Rat) * (5 / 2) = (1 / 8) ^ 2 ∧
    certify reweighted probes boundaryEvidence = .ok (enclosure reweighted probes boundaryEvidence) ∧
    (enclosure reweighted probes boundaryEvidence).heatLower = 12 / 5 ∧
    (enclosure reweighted probes boundaryEvidence).heatUpper = 93 / 32 ∧
    (∀ k, (enclosure reweighted probes boundaryEvidence).workLower k = ![-1 / 8, -3 / 32, 3 / 4] k ∧
      (enclosure reweighted probes boundaryEvidence).workUpper k = ![1 / 8, 5 / 32, 1] k) ∧
    (∃! H : Rat, reweighted.IsSteadyHeat H ∧ 12 / 5 ≤ H ∧ H ≤ 93 / 32) ∧
    certify reweighted probes belowEvidence =
      .error .radius := by
  have hOk : certify reweighted probes boundaryEvidence =
      .ok (enclosure reweighted probes boundaryEvidence) :=
    certify_eq_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hLower : (enclosure reweighted probes boundaryEvidence).heatLower = 12 / 5 := by
    decide +kernel
  have hUpper : (enclosure reweighted probes boundaryEvidence).heatUpper = 93 / 32 := by
    decide +kernel
  have hHeat := (certify_sound hOk).1
  rw [hLower, hUpper] at hHeat
  have hRows : checkRows reweighted belowEvidence =
    true := by decide +kernel
  have hAdj : checkAdjoints reweighted belowEvidence =
    true := by decide +kernel
  have hRes : checkResidual reweighted belowEvidence =
    true := by decide +kernel
  have hAdjRes : checkAdjointResiduals reweighted probes
    belowEvidence = true := by decide +kernel
  have hRad : checkRadius belowEvidence = false := by
    decide +kernel
  exact ⟨by decide +kernel, hOk, hLower, hUpper, by decide +kernel, hHeat,
    by simp [certify, hRows, hAdj, hRes, hAdjRes, hRad]⟩

/-- The fixture record with `1` A instead of `3/2` A on `x→b`, unbalancing row `x`. -/
def rowEvidence : Evidence 2 4 3 := { fixtureEvidence with current := ![1 / 2, 1 / 2, 1, 1 / 4] }

/-- The fixture record with an unbalanced heat adjoint. -/
def adjointEvidence : Evidence 2 4 3 := { fixtureEvidence with heatAdjoint := ![1, 0, 0, 0] }

/-- The fixture record with `E = 1/161`, below the gap `1/160`. -/
def residualEvidence : Evidence 2 4 3 := { fixtureEvidence with energy := 1 / 161 }

/-- The fixture record with a zero heat multiplier while `Z = 0`. -/
def adjointResidualEvidence : Evidence 2 4 3 := { fixtureEvidence with heatMultiplier := 0 }

/-- A row imbalance is refused first. -/
theorem refusal_rowImbalance :
    checkRows reweighted rowEvidence = false ∧
    certify reweighted probes rowEvidence = .error .rowImbalance :=
  have hRows : checkRows reweighted rowEvidence = false := by decide +kernel
  ⟨hRows, certify_eq_rowImbalance hRows⟩

/-- With every row balanced, an unbalanced adjoint is refused next. -/
theorem refusal_adjointImbalance :
    checkRows reweighted adjointEvidence = true ∧ checkAdjoints reweighted adjointEvidence = false ∧
    certify reweighted probes adjointEvidence = .error .adjointImbalance :=
  have hRows : checkRows reweighted adjointEvidence = true := by decide +kernel
  have hAdj : checkAdjoints reweighted adjointEvidence = false := by decide +kernel
  ⟨hRows, hAdj, certify_eq_adjointImbalance hRows hAdj⟩

/-- With rows and adjoints balanced, `E` below the gap is refused at the residual. -/
theorem refusal_residual :
    checkRows reweighted residualEvidence = true ∧ checkAdjoints reweighted residualEvidence = true ∧
    checkResidual reweighted residualEvidence = false ∧
    certify reweighted probes residualEvidence = .error .residual :=
  have hRows : checkRows reweighted residualEvidence = true := by decide +kernel
  have hAdj : checkAdjoints reweighted residualEvidence = true := by decide +kernel
  have hRes : checkResidual reweighted residualEvidence = false := by decide +kernel
  ⟨hRows, hAdj, hRes, certify_eq_residual hRows hAdj hRes⟩

/-- With the primal stages passed, an adjoint residual above `Z` is refused. -/
theorem refusal_adjointResidual :
    checkRows reweighted adjointResidualEvidence = true ∧
    checkAdjoints reweighted adjointResidualEvidence = true ∧
    checkResidual reweighted adjointResidualEvidence = true ∧
    checkAdjointResiduals reweighted probes adjointResidualEvidence = false ∧
    certify reweighted probes adjointResidualEvidence = .error .adjointResidual :=
  have hRows : checkRows reweighted adjointResidualEvidence = true := by decide +kernel
  have hAdj : checkAdjoints reweighted adjointResidualEvidence = true := by decide +kernel
  have hRes : checkResidual reweighted adjointResidualEvidence = true := by decide +kernel
  have hAdjRes : checkAdjointResiduals reweighted probes adjointResidualEvidence = false := by
    decide +kernel
  ⟨hRows, hAdj, hRes, hAdjRes, certify_eq_adjointResidual hRows hAdj hRes hAdjRes⟩

/-- With every earlier stage passed, a radius below `√(E Z)` is refused last. -/
theorem refusal_radius :
    checkRows reweighted belowEvidence = true ∧ checkAdjoints reweighted belowEvidence = true ∧
    checkResidual reweighted belowEvidence = true ∧
    checkAdjointResiduals reweighted probes belowEvidence = true ∧
    checkRadius belowEvidence = false ∧
    certify reweighted probes belowEvidence = .error .radius :=
  have hRows : checkRows reweighted belowEvidence = true := by decide +kernel
  have hAdj : checkAdjoints reweighted belowEvidence = true := by decide +kernel
  have hRes : checkResidual reweighted belowEvidence = true := by decide +kernel
  have hAdjRes : checkAdjointResiduals reweighted probes belowEvidence = true := by decide +kernel
  have hRad : checkRadius belowEvidence = false := by decide +kernel
  ⟨hRows, hAdj, hRes, hAdjRes, hRad, certify_eq_radius hRows hAdj hRes hAdjRes hRad⟩

/-- One unit-conductance face from a cell to a grounded electrode, with no drive or load. -/
def clampCircuit : Circuit 1 1 1 where
  tail := fun _ => .cell 0
  head := fun _ => .electrode 0
  conductance := fun _ => 1
  conductance_pos := fun _ => by decide +kernel
  electrodePotential := 0
  motionalVoltage := 0
  portInflow := 0

/-- The reviewer's evidence: `j = a = ψ = 0`, `u = 1`, `E = 1`, `Z = μ = 0`. -/
def clampEvidence : Evidence 1 1 0 where
  current := 0
  potential := ![1]
  heatAdjoint := 0
  heatMultiplier := 0
  probeAdjoint := fun k => Fin.elim0 k
  probeMultiplier := fun k => Fin.elim0 k
  energy := 1
  adjointEnergy := 0
  radius := 0

/-- With `g = 1`, `Z = 0` and `K = 1/16`, the unclamped criterion holds and the dual interval
`[0, 1/2]` from `z = −1/4`, `k = 1/4` is narrower than the unclamped current-side width `1`.
The raw lower end `−1` is negative, the checker returns `[0, 0]`, and that clamped interval
is strictly narrower than the dual one. -/
theorem unclampedCriterion_isNotClamped :
    4 * (1 / 16 : ℝ) < 1 + 12 * 0 + 8 * Real.sqrt (1 * 0) ∧
    2 * Real.sqrt ((1 : ℝ) * (0 + 1 / 16)) < 1 + 4 * Real.sqrt (1 * 0) ∧
    clampCircuit.heat 0 - 1 - 2 * correction clampCircuit 0 0 - 2 * 0 < 0 ∧
    certify clampCircuit (fun k => Fin.elim0 k) clampEvidence =
      .ok (enclosure clampCircuit (fun k => Fin.elim0 k) clampEvidence) ∧
    (enclosure clampCircuit (fun k => Fin.elim0 k) clampEvidence).heatLower = 0 ∧
    (enclosure clampCircuit (fun k => Fin.elim0 k) clampEvidence).heatUpper = 0 ∧
    clampCircuit.gap ![1] 0 = 1 ∧ clampCircuit.heat ![1 / 4] = 1 / 16 ∧
    dualCentre clampCircuit 0 0 ![1] ![-1 / 4] = 1 / 4 ∧
    (∃! H : Rat, clampCircuit.IsSteadyHeat H ∧ 1 / 4 - 1 / 4 ≤ H ∧ H ≤ 1 / 4 + 1 / 4) ∧
    (0 : Rat) - 0 < (1 / 4 + 1 / 4) - (1 / 4 - 1 / 4) := by
  have hCrit : 4 * (1 / 16 : ℝ) < 1 + 12 * 0 + 8 * Real.sqrt (1 * 0) := by
    norm_num [Real.sqrt_zero]
  have hNarrow := (dualPair_narrower_than_unclamped_iff (g := 1) (Z := 0) (K := 1 / 16)
    (by norm_num) le_rfl (by norm_num)).mpr hCrit
  have hFeasible : clampCircuit.Feasible 0 :=
    (clampCircuit.checkFeasible_iff _).mp (by decide +kernel)
  have hk : ∀ v, clampCircuit.outflow (clampCircuit.gradientCurrent ![-1 / 4] + ![1 / 4]) v =
      clampCircuit.portInflow v := by decide +kernel
  have hDual := dualPair_enclosure clampCircuit (u := ![1]) (ψ := 0) (E := 1) (Z := 0)
    (K := 1 / 16) (ν := 1 / 4) hFeasible (balanced_zero clampCircuit) hk (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hCentre : dualCentre clampCircuit 0 0 ![1] ![-1 / 4] = 1 / 4 := by decide +kernel
  rw [hCentre] at hDual
  exact ⟨hCrit, hNarrow, by decide +kernel,
    certify_eq_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hCentre, hDual,
    by decide +kernel⟩

end Max.CandidateHeat.Regressions

/-- info: 'Max.CandidateHeat.Regressions.fixture_candidateEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.fixture_candidateEnclosure

/-- info: 'Max.CandidateHeat.Regressions.fixture_dualPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.fixture_dualPair

/-- info: 'Max.CandidateHeat.Regressions.fixture_threeEnclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.fixture_threeEnclosures

/-- info: 'Max.CandidateHeat.Regressions.workResolved_heatUnresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.workResolved_heatUnresolved

/-- info: 'Max.CandidateHeat.Regressions.heatResolved_zeroWorkUnresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.heatResolved_zeroWorkUnresolved

/-- info: 'Max.CandidateHeat.Regressions.objectiveGap_missesHeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.objectiveGap_missesHeat

/-- info: 'Max.CandidateHeat.Regressions.staleResistance_rejectsCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.staleResistance_rejectsCandidate

/-- info: 'Max.CandidateHeat.Regressions.coupledComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.coupledComplement

/-- info: 'Max.CandidateHeat.Regressions.boundary_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.boundary_radius

/-- info: 'Max.CandidateHeat.Regressions.unclampedCriterion_isNotClamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.unclampedCriterion_isNotClamped

/-- info: 'Max.CandidateHeat.Regressions.refusal_rowImbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.refusal_rowImbalance

/-- info: 'Max.CandidateHeat.Regressions.refusal_adjointImbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.refusal_adjointImbalance

/-- info: 'Max.CandidateHeat.Regressions.refusal_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.refusal_residual

/-- info: 'Max.CandidateHeat.Regressions.refusal_adjointResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.refusal_adjointResidual

/-- info: 'Max.CandidateHeat.Regressions.refusal_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.Regressions.refusal_radius
