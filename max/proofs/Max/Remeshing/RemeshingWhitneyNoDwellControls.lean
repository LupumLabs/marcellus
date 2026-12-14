import Max.Remeshing.RemeshingWhitneyNoDwell

/-! # Exact probes for the changing Whitney obstruction -/

namespace Max.RemeshingWhitneyNoDwellControls

set_option autoImplicit false

open Matrix
open RemeshingWhitneyNoDwellGeometry
  (Point PointQ Face Edge Mesh coarseMesh fineMesh boundaryEntry affineEdgeIntegral
    whitneyQ whitney point whitney_cartesian whitney_interpolation electricLift rotationQ rotation
    rotation_interpolation vertex facePoint faceChart affineInterpolation referenceBarycentric
    localMesh ElectricSize MagneticSize triangleArea curlMatrix componentPoint componentOffset
    lineIntegral lineIntegral_componentPoint lineIntegral_whitney)

private def unitEdgeTraces {e f : ℕ} (mesh : Mesh e f) : Prop :=
  ∀ (k : Fin f) (i j : Fin e), boundaryEntry (mesh.face k) (mesh.edge i) ≠ 0 →
     affineEdgeIntegral (mesh.edge i) (whitneyQ (mesh.face k) (mesh.edge j)) =
       if i = j then 1 else 0

/-- Edge coefficients give the directed segment integral on each incident triangle. -/
theorem oriented_edge_traces : unitEdgeTraces coarseMesh ∧ unitEdgeTraces fineMesh := by
  unfold unitEdgeTraces
  decide +kernel

/-- The native electric basis is dual to the directed edge integrals on each incident face. -/
theorem directed_whitney_integral (fine : Bool) (component : Fin 3) (k : Fin (MagneticSize fine))
    (i j : Fin (ElectricSize fine))
    (incident : boundaryEntry ((localMesh fine).face k) ((localMesh fine).edge i) ≠ 0) :
    let mesh := localMesh fine
    let edge := mesh.edge i
    lineIntegral (componentPoint component (point (vertex edge.1)))
      (componentPoint component (point (vertex edge.2)))
      (fun x => whitney (mesh.face k) (mesh.edge j) (x - componentOffset component)) =
      (if i = j then 1 else 0 : ℝ) := by
  have traces : unitEdgeTraces (localMesh fine) := by
    cases fine
    · exact oriented_edge_traces.1
    · exact oriented_edge_traces.2
  dsimp only
  rw [lineIntegral_componentPoint, lineIntegral_whitney, traces k i j incident]
  split <;> simp

private def rotationSamples {e f : ℕ} (mesh : Mesh e f) : Prop :=
  ∀ (k : Fin f) (i : Fin 3),
    let p := vertex (mesh.face k i)
    ∑ j, electricLift mesh j • whitneyQ (mesh.face k) (mesh.edge j) p = rotationQ p

/-- The lifted coefficients reconstruct the affine rotation at every local vertex. -/
theorem rotation_samples : rotationSamples coarseMesh ∧ rotationSamples fineMesh := by
  unfold rotationSamples
  decide +kernel

noncomputable section

private theorem rotation_samples_real {e f : ℕ} (mesh : Mesh e f) (trace : rotationSamples mesh)
    (k : Fin f) (i : Fin 3) :
    ∑ j, (electricLift mesh j : ℝ) • point (whitneyQ (mesh.face k) (mesh.edge j) (facePoint (mesh.face k) i)) =
      point (rotationQ (facePoint (mesh.face k) i)) := by
  have h := trace k i
  apply Prod.ext
  · have hx := congrArg (fun v : PointQ => (v.1 : ℝ)) h
    simpa only [point, facePoint, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
      using hx
  · have hy := congrArg (fun v : PointQ => (v.2 : ℝ)) h
    simpa only [point, facePoint, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
      using hy

/-- The reconstructed Whitney field agrees with the physical rotation on the whole face. -/
theorem rotation_lift_on_face (fine : Bool) (k : Fin (MagneticSize fine)) (p : Point) :
    let mesh := localMesh fine
    let t := mesh.face k
    ∑ j, (electricLift mesh j : ℝ) • whitney t (mesh.edge j) (faceChart t p) =
      rotation (faceChart t p) := by
  dsimp only
  have trace : rotationSamples (localMesh fine) := by
    cases fine
    · exact rotation_samples.1
    · exact rotation_samples.2
  rw [rotation_interpolation]
  simp only [whitney_interpolation, affineInterpolation]
  trans ∑ i, referenceBarycentric p i •
    ∑ j, (electricLift (localMesh fine) j : ℝ) •
      point (whitneyQ ((localMesh fine).face k) ((localMesh fine).edge j)
        (facePoint ((localMesh fine).face k) i))
  · simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  · exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (rotation_samples_real _ trace k i)

private def xSlope (t : Face) (e : Edge) : PointQ := whitneyQ t e (1, 0) - whitneyQ t e (0, 0)

private def ySlope (t : Face) (e : Edge) : PointQ := whitneyQ t e (0, 1) - whitneyQ t e (0, 0)

private theorem whitney_derivatives (t : Face) (e : Edge) (p : Point) :
    deriv (fun x => (whitney t e (x, p.2)).2) p.1 -
      deriv (fun y => (whitney t e (p.1, y)).1) p.2 =
      ((xSlope t e).2 : ℝ) - ((ySlope t e).1 : ℝ) := by
  simp_rw [whitney_cartesian, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul, point, xSlope, ySlope]
  have left (x a b c : ℝ) : deriv (fun z => a + z * b + c) x = b := by
    simpa only [id_eq, one_mul] using
      ((((hasDerivAt_id x).mul_const b).const_add a).add_const c).deriv
  have right (x a b : ℝ) : deriv (fun z => a + z * b) x = b := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id x).mul_const b).const_add a).deriv
  rw [left p.1, right p.2]

private theorem curl_coefficients (fine : Bool) (k : Fin (MagneticSize fine))
    (j : Fin (ElectricSize fine)) :
    let mesh := localMesh fine
    let t := mesh.face k
    let e := mesh.edge j
    (xSlope t e).2 - (ySlope t e).1 = curlMatrix mesh k j / triangleArea t := by
  cases fine <;> revert k j <;> decide +kernel

/-- The signed face boundary represents the Cartesian curl in the unit-integral face basis. -/
theorem primal_curl_is_cartesian (fine : Bool) (k : Fin (MagneticSize fine))
    (j : Fin (ElectricSize fine)) (p : Point) :
    let mesh := localMesh fine
    let t := mesh.face k
    let e := mesh.edge j
    deriv (fun x => (whitney t e (x, p.2)).2) p.1 -
      deriv (fun y => (whitney t e (p.1, y)).1) p.2 =
      (curlMatrix mesh k j / triangleArea t : ℚ) := by
  dsimp only
  rw [whitney_derivatives]
  exact_mod_cast curl_coefficients fine k j

open RemeshingWhitneyNoDwellLocal
  (fineHighElectric fineHighMagnetic fine_high_curl fine_high_adjoint fine_high_readE
    fine_high_mass fine_high_stiffness)

/-- Putting the bisection on the weight-two component loses every positive unit-time margin. -/
theorem wrong_component_fails_strict_cfl {η : ℝ} (hη : 0 < η) :
    ¬ VariableStepStability.CFL (RemeshingWhitneyNoDwellLocal.mass true)
      (RemeshingWhitneyNoDwellLocal.magnetic true 2)
      (RemeshingWhitneyNoDwellLocal.curl true) 1 η := by
  intro cfl
  have h := cfl fineHighElectric
  rw [fine_high_stiffness, fine_high_mass] at h
  linarith

/-- The timed step turns the zero-read electric mode into opposite magnetic child fluxes. -/
theorem fine_probe_timed_step :
    RemeshingWhitneyNoDwellLocal.advance true 1 (fineHighElectric, 0) =
      (0, -(1 / 2 : ℝ) • fineHighMagnetic) := by
  rw [RemeshingWhitneyNoDwellLocal.advance_apply]
  have hhalf : VariableStepLeapfrog.magneticHalf (RemeshingWhitneyNoDwellLocal.curl true)
      1 (fineHighElectric, 0) = -(1 / 2 : ℝ) • fineHighMagnetic := by
    change (0 : RemeshingWhitneyNoDwellLocal.Magnetic true) -
      (1 / 2 : ℝ) • RemeshingWhitneyNoDwellLocal.curl true fineHighElectric = _
    rw [fine_high_curl, zero_sub, neg_smul]
  simp only [hhalf]
  rw [map_smul, fine_high_adjoint, smul_smul]
  norm_num

private def fineProbe : RemeshingWhitneyNoDwell.State true :=
  (fun i => if h : i = 0 then by
    subst i
    exact fineHighElectric
  else 0, 0)

private theorem fine_probe_read : RemeshingWhitneyNoDwell.read true fineProbe = 0 := by
  apply Prod.ext
  · funext i
    change RemeshingWhitneyNoDwellLocal.readE _ (fineProbe.1 i) = 0
    by_cases hi : i = 0
    · subst i
      exact fine_high_readE
    · simp only [fineProbe, dif_neg hi, map_zero]
  · exact map_zero (RemeshingWhitneyNoDwell.readB true)

/-- Both actual coarsenings erase the extra oscillator after the native timed step. -/
theorem coarsening_erases_fine_probe (b : Bool) :
    RemeshingWhitneyNoDwell.edge true false b fineProbe = 0 := by
  rw [RemeshingWhitneyNoDwell.edge_eq_lift, fine_probe_read, map_zero, map_zero]

private def thirdFlux : Fin 3 → ℚ := ![0, 0, 1]

open RemeshingWhitneyNoDwell (readB liftB transferB)
open RemeshingPrimalNeutralControl (fieldTransfer transferBlock)
open RemeshingWhitneyControls (realVec realMat realMat_mulVec)

/-- A unit flux on component two induces the selected signed flux on each child of component zero. -/
theorem refinement_child_flux (b : Bool) (child : Fin 2) :
    let source := liftB false (realVec thirdFlux)
    transferB false true b source 0 child =
      (if b then 1 / 20 else -(1 / 20) : ℝ) := by
  dsimp only
  have total : readB false (liftB false (realVec thirdFlux)) = realVec thirdFlux := by
    funext i
    exact RemeshingWhitneyNoDwellLocal.readB_liftB _ _
  have mixed : transferBlock b *ᵥ thirdFlux =
      ![if b then 1 / 10 else -(1 / 10), if b then 1 / 10 else -(1 / 10), 0] := by
    cases b <;> decide +kernel
  simp only [transferB, LinearMap.comp_apply, total]
  change (fieldTransfer b (realVec thirdFlux) 0) *
      (realVec RemeshingWhitneyNoDwellGeometry.fineLiftB child) = _
  rw [fieldTransfer, toLin'_apply, realMat_mulVec, mixed, RemeshingWhitneyNoDwellGeometry.fineLiftB_eq]
  cases b <;> fin_cases child <;> norm_num [realVec, Matrix.cons_val, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

end

end Max.RemeshingWhitneyNoDwellControls

/-- info: 'Max.RemeshingWhitneyNoDwellControls.oriented_edge_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RemeshingWhitneyNoDwellControls.oriented_edge_traces

/-- info: 'Max.RemeshingWhitneyNoDwellControls.directed_whitney_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.directed_whitney_integral

/-- info: 'Max.RemeshingWhitneyNoDwellControls.rotation_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RemeshingWhitneyNoDwellControls.rotation_samples

/-- info: 'Max.RemeshingWhitneyNoDwellControls.rotation_lift_on_face' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.rotation_lift_on_face

/-- info: 'Max.RemeshingWhitneyNoDwellControls.primal_curl_is_cartesian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.primal_curl_is_cartesian

/-- info: 'Max.RemeshingWhitneyNoDwellControls.wrong_component_fails_strict_cfl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.wrong_component_fails_strict_cfl

/-- info: 'Max.RemeshingWhitneyNoDwellControls.fine_probe_timed_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.fine_probe_timed_step

/-- info: 'Max.RemeshingWhitneyNoDwellControls.coarsening_erases_fine_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.coarsening_erases_fine_probe

/-- info: 'Max.RemeshingWhitneyNoDwellControls.refinement_child_flux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellControls.refinement_child_flux
