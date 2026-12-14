import Max.Remeshing.RemeshingWhitneyRotationResetObstruction

/-! Exact probes on the registered native remaps. -/

namespace Max.RemeshingWhitneyRotationReset

set_option autoImplicit false

noncomputable section

open RemeshingWhitneyNoDwellGeometry
  (boundaryEntry vertex point lineIntegral affineEdgeIntegral whitney whitneyQ)
open NeutralQuadraticEnvelope (Label)
open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)

theorem registered_cfl {p q : Bool} (e : RegisteredEdge p q) :
    VariableStepStability.CFL (registeredMenu.mass p) (registeredMenu.magnetic p)
      (registeredMenu.curl p) (registeredMenu.tau p q e) (1 / 8) := cfl p

theorem registered_primal_commutes {p q : Bool} (e : RegisteredEdge p q) (x : Electric p) :
    registeredMenu.curl q ((registeredMenu.transfer p q e (x, 0)).1) =
      (registeredMenu.transfer p q e (0, registeredMenu.curl p x)).2 :=
  LinearMap.congr_fun (primal_commutes p q e.label) x

/-- Each translated Whitney coefficient has its original directed edge trace. -/
theorem translated_edge_trace (i : Geometry.Component) (f : Bool) (k : Fin (Geometry.BSize f))
    (a b : Fin (Geometry.ESize f))
    (incident : boundaryEntry ((Geometry.mesh f).face k) ((Geometry.mesh f).edge a) ≠ 0) :
    let t := (Geometry.mesh f).face k
    let edge := (Geometry.mesh f).edge a
    lineIntegral (Geometry.place i (point (vertex edge.1))) (Geometry.place i (point (vertex edge.2)))
      (fun x => whitney t ((Geometry.mesh f).edge b) (x - Geometry.offset i)) =
      (if a = b then 1 else 0 : ℝ) := by
  dsimp only
  rw [Geometry.lineIntegral_place, RemeshingWhitneyNoDwellGeometry.lineIntegral_whitney]
  have trace : affineEdgeIntegral ((Geometry.mesh f).edge a)
      (whitneyQ ((Geometry.mesh f).face k) ((Geometry.mesh f).edge b)) =
      if a = b then 1 else 0 := by
    cases f
    · exact RemeshingWhitneyNoDwellControls.oriented_edge_traces.1 k a b incident
    · exact RemeshingWhitneyNoDwellControls.oriented_edge_traces.2 k a b incident
  rw [trace]
  split <;> norm_num

/-- The native electric reset attains its contraction bound on either mesh. -/
theorem native_electric_reset_probe (p : Bool) :
    let x := liftE p electricResetProbe
    let y := (registeredMenu.transfer p (!p) (chooseEdge p .reset) (x, 0)).1
    mass p x x = 17 / 8 ∧ mass (!p) y y = (17 / 25) * mass p x x := by
  dsimp only
  change mass p (liftE p electricResetProbe) (liftE p electricResetProbe) = 17 / 8 ∧
    mass (!p) (transferE p (!p) .reset (liftE p electricResetProbe))
      (transferE p (!p) .reset (liftE p electricResetProbe)) = _
  simpa only [transferE, LinearMap.comp_apply, readE_liftE, mass_liftE] using electric_reset_probe

/-- The native magnetic reset attains its contraction bound in the original material metric. -/
theorem native_magnetic_reset_probe (p : Bool) :
    let x := liftB p magneticResetProbe
    let y := (registeredMenu.transfer p (!p) (chooseEdge p .reset) (0, x)).2
    magnetic p x x = 153 / 112 ∧ magnetic (!p) y y = (1377 / 1400) * magnetic p x x := by
  dsimp only
  change magnetic p (liftB p magneticResetProbe) (liftB p magneticResetProbe) = 153 / 112 ∧
    magnetic (!p) (transferB p (!p) .reset (liftB p magneticResetProbe))
      (transferB p (!p) .reset (liftB p magneticResetProbe)) = _
  simpa only [transferB, LinearMap.comp_apply, readB_liftB, magnetic_liftB] using magnetic_reset_probe

private def heavyFluxProbe : FieldAmplitude := ![![0, 0], ![0, 0], ![0, 1]]

/-- The last channel's light triangle distinguishes the two adjoint compositions. -/
theorem adjoint_probe (p : Bool) (l : Label) :
    let b := liftB p heavyFluxProbe
    let e := chooseEdge p l
    readE (!p) (adjoint (!p) ((registeredMenu.transfer p (!p) e (0, b)).2)) 2 0 = -2 / 5 ∧
      readE (!p) ((registeredMenu.transfer p (!p) e (adjoint p b, 0)).1) 2 0 = -7 / 5 := by
  dsimp only
  have scale (i : Fin 3) (j : Fin 2) :
      readE p (adjoint p (liftB p heavyFluxProbe)) i j = Geometry.material j * heavyFluxProbe i j := by
    rw [readE_adjoint, readB_liftB]
  constructor
  · change readE (!p) (adjoint (!p) (transferB p (!p) l (liftB p heavyFluxProbe))) 2 0 = _
    simp only [readE_adjoint, transferB, LinearMap.comp_apply, readB_liftB, fieldMix_apply]
    cases l <;> norm_num [Geometry.material, channelMatrix, Fin.sum_univ_three, heavyFluxProbe,
      Matrix.cons_val, Matrix.cons_val_two]
  · change readE (!p) (transferE p (!p) l (adjoint p (liftB p heavyFluxProbe))) 2 0 = _
    simp only [transferE, LinearMap.comp_apply, readE_liftE, fieldMix_apply, scale]
    cases l <;> norm_num [Geometry.material, channelMatrix, Fin.sum_univ_three, heavyFluxProbe,
      Matrix.cons_val, Matrix.cons_val_two]

/-- The two mass-adjoint curl compositions differ on each registered remap. -/
theorem registered_fails_adjoint_commutation (p : Bool) (l : Label) :
    ¬ ∀ b : Magnetic p,
      adjoint (!p) ((registeredMenu.transfer p (!p) (chooseEdge p l) (0, b)).2) =
        (registeredMenu.transfer p (!p) (chooseEdge p l) (adjoint p b, 0)).1 := by
  intro commute
  have h := congrArg (fun x => readE (!p) x 2 0) (commute (liftB p heavyFluxProbe))
  change readE (!p) _ 2 0 = readE (!p) _ 2 0 at h
  rw [(adjoint_probe p l).1, (adjoint_probe p l).2] at h
  norm_num at h

/-- Two and four rotation steps give distinct native states on the same coarse mesh. -/
theorem rotation_history_continues :
    let out := chooseEdge false .rotation
    let back := chooseEdge true .rotation
    let two := (Path.nil : Path RegisteredEdge false false).snoc out |>.snoc back
    let four := (two.snoc out).snoc back
    let x := neutralLift false ((1 : ℂ), 0)
    propagate registeredMenu.action two x ≠ propagate registeredMenu.action four x := by
  dsimp only
  simp only [RemeshingPhaseCertificate.propagate_snoc, RemeshingPhaseCertificate.propagate_nil,
    registered_action, chooseEdge, neutral_intertwines, NeutralQuadraticEnvelope.step]
  intro same
  have h := congrArg (fun y : NeutralQuadraticEnvelope.State => y.1.re)
    (neutral_lift_injective false same)
  norm_num [NeutralQuadraticEnvelope.rotate_coordinates] at h

end

end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.translated_edge_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.translated_edge_trace

/-- info: 'Max.RemeshingWhitneyRotationReset.native_electric_reset_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.native_electric_reset_probe

/-- info: 'Max.RemeshingWhitneyRotationReset.native_magnetic_reset_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.native_magnetic_reset_probe

/-- info: 'Max.RemeshingWhitneyRotationReset.registered_fails_adjoint_commutation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.registered_fails_adjoint_commutation

/-- info: 'Max.RemeshingWhitneyRotationReset.rotation_history_continues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.rotation_history_continues
