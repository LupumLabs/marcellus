import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Physical

/-! A wet active one-wave profile with exact unmatched work of either sign. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization FreeSurfaceModeFamily
open FreeSurfaceCellCertificate (PhaseVector)
open GraphFlux (graphFlux)
open GraphFlux.Controls (controlHeight controlVelocity controlOrder controlRate)
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

def witnessHeight : Heights (Fin 3) := ![![1 / 8, 0], 0, 0]

def reverseVelocity (v : Transport.SlabVelocity) : Transport.SlabVelocity :=
  fun z x i => -v z x i

theorem graphFlux_reverse (v : Transport.SlabVelocity) (ζ : Horizontal → ℝ) (x : Horizontal) :
    graphFlux (reverseVelocity v) ζ x = -graphFlux v ζ x := by
  simp only [graphFlux, reverseVelocity, neg_mul, Finset.sum_neg_distrib]
  ring

theorem mismatch_reverse (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (ζ : Horizontal → ℝ) (a : Heights ι) (u : Transport.SlabVelocity) :
    mismatch p band ζ a (reverseVelocity u) = -mismatch p band ζ a u := by
  have density (x : Horizontal) :
      pressure p band a x * (graphFlux (reverseVelocity u) ζ x - graphFlux (reverseVelocity u) 0 x) =
      (-1 : ℝ) * (pressure p band a x * (graphFlux u ζ x - graphFlux u 0 x)) := by
    simp only [graphFlux_reverse]
    ring
  unfold mismatch
  simp_rw [density, GraphKinetic.normalizedMean_const_mul, neg_one_mul]

theorem reverse_control_active (p : Parameters) :
    reverseVelocity (controlVelocity p) =
      Projection.activeVelocity p controlOrder (fun s m ph i => -(controlRate s m ph i : ℝ)) := by
  change (fun z x i => -controlVelocity p z x i) = _
  rw [GraphFlux.Controls.controlVelocity_active]
  symm
  simpa only [neg_one_mul] using
    Projection.activeVelocity_scale p controlOrder (fun s m ph i => (controlRate s m ph i : ℝ)) (-1)

theorem witness_surface (p : Parameters) :
    surface p responseBand witnessHeight = controlHeight p := by
  change physicalHeight p (fun m => WithLp.toLp 2 (witnessHeight m)) = _
  unfold controlHeight
  congr 1
  funext m
  fin_cases m <;> rfl

private def harmonic (n : ℤ) (a : ℝ) : Horizontal → ℝ :=
  height ![n, 0] (WithLp.toLp 2 ![a, 0])

private theorem harmonic_eq (n : ℤ) (a : ℝ) (x : Horizontal) :
    harmonic n a x = Real.sqrt 2 * (a * Real.cos ((n : ℝ) * x 0)) := by
  simp [harmonic, height_apply, angle]

private theorem firstPhase_eq (p : Parameters) (unit : p.fundamental = 1) :
    phaseField p responseBand 0 0 = harmonic 1 1 := by
  funext x
  simp [phaseField, phase, harmonic, height_apply, angle, unit, catalogue_words]

private theorem harmonic_orthogonal (n : ℤ) (a : ℝ)
    (nonopposite : (![n, 0] : Wavevector) ≠ -(![1, 0] : Wavevector)) :
    patchMean (fun x => harmonic n a x * harmonic 1 1 x) =
      if (![n, 0] : Wavevector) = (![1, 0] : Wavevector) then a else 0 := by
  unfold harmonic
  rw [patchMean_height_product, if_neg nonopposite, add_zero]
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

private theorem witness_rate (p : Parameters) (depth : p.physical.1.depth = 1)
    (unit : p.fundamental = 1) (x : Horizontal) :
    graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x =
      harmonic 1 (1 / 128) x + harmonic 2 (Real.sqrt 2 / 4) x + harmonic 3 (3 / 128) x := by
  rw [GraphFlux.Controls.control_flux_sub_flat p depth unit, harmonic_eq, harmonic_eq, harmonic_eq]
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem witness_projectedProduct (p : Parameters) (depth : p.physical.1.depth = 1)
    (unit : p.fundamental = 1) :
    normalizedMean p (fun x =>
      (graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x) *
        phaseField p responseBand 0 0 x) = 1 / 128 := by
  simp only [witness_rate p depth unit, firstPhase_eq p unit, normalizedMean, unit, inv_one, one_smul, add_mul]
  have continuous (n : ℤ) (a : ℝ) : Continuous (fun x => harmonic n a x * harmonic 1 1 x) :=
    (height_continuous _ _).mul (height_continuous _ _)
  change patchMean (((fun x => harmonic 1 (1 / 128) x * harmonic 1 1 x) +
    (fun x => harmonic 2 (Real.sqrt 2 / 4) x * harmonic 1 1 x)) +
    (fun x => harmonic 3 (3 / 128) x * harmonic 1 1 x)) = _
  rw [patchMean_add ((continuous 1 (1 / 128)).add (continuous 2 (Real.sqrt 2 / 4)))
    (continuous 3 (3 / 128)), patchMean_add (continuous 1 (1 / 128)) (continuous 2 (Real.sqrt 2 / 4)),
    harmonic_orthogonal 1 _ (by decide), harmonic_orthogonal 2 _ (by decide), harmonic_orthogonal 3 _ (by decide),
    if_pos rfl, if_neg (show (![2, 0] : Wavevector) ≠ ![1, 0] by decide),
    if_neg (show (![3, 0] : Wavevector) ≠ ![1, 0] by decide), add_zero, add_zero]

/-- The native normalized first cosine coefficient changes by 1/128 m/s. -/
theorem witness_fundamental_rate_difference (p : Parameters) (depth : p.physical.1.depth = 1)
    (unit : p.fundamental = 1) :
    projectedFlux p responseBand (controlHeight p) (controlVelocity p) 0 0 -
      projectedFlux p responseBand 0 (controlVelocity p) 0 0 = 1 / 128 := by
  rw [projectedFlux, projectedFlux, project, project]
  have graphSmooth : ContDiff ℝ ∞ (controlHeight p) := GraphFlux.physicalHeight_smooth p _
  have smooth : Transport.SmoothVelocity (controlVelocity p) := by
    rw [GraphFlux.Controls.controlVelocity_active]
    exact Projection.activeVelocity_smooth _ _ _
  have graph := GraphKinetic.graphFlux_continuous graphSmooth (fun i => (smooth i).continuous)
  have flat := GraphKinetic.graphFlux_continuous (show ContDiff ℝ ∞ (0 : Horizontal → ℝ) from contDiff_const)
    (fun i => (smooth i).continuous)
  have phase := phaseField_continuous p responseBand 0 0
  have split := GraphKinetic.normalizedMean_sub p
    (f := fun x => graphFlux (controlVelocity p) (controlHeight p) x * phaseField p responseBand 0 0 x)
    (g := fun x => graphFlux (controlVelocity p) 0 x * phaseField p responseBand 0 0 x)
    (graph.mul phase) (flat.mul phase)
  rw [← split]
  simpa only [sub_mul] using witness_projectedProduct p depth unit

private theorem witness_pressure (p : Parameters) (unit : p.fundamental = 1) (x : Horizontal) :
    pressure p responseBand witnessHeight x =
      ((p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension) / 8) *
        phaseField p responseBand 0 0 x := by
  norm_num [pressure, surface_eq_sum, witnessHeight, stiffness, Parameters.waveSquare,
    FreeSurfaceModeFamily.waveSquare, catalogue_words, unit, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.cons_val_two, Matrix.tail_cons]
  apply Or.inl
  ring

theorem wet_witness_unmatched_work (p : Parameters) (depth : p.physical.1.depth = 1)
    (unit : p.fundamental = 1) :
    (∀ x, -p.physical.1.depth < controlHeight p x) ∧
    mismatch p responseBand (controlHeight p) witnessHeight (controlVelocity p) =
      (p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension) / 1024 ∧
    mismatch p responseBand (controlHeight p) witnessHeight (reverseVelocity (controlVelocity p)) =
      -(p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension) / 1024 := by
  have value : mismatch p responseBand (controlHeight p) witnessHeight (controlVelocity p) =
      (p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension) / 1024 := by
    unfold mismatch
    simp only [witness_pressure p unit, mul_assoc]
    have commute (x : Horizontal) : phaseField p responseBand 0 0 x *
        (graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x) =
        (graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x) *
          phaseField p responseBand 0 0 x := mul_comm _ _
    simp only [commute, GraphKinetic.normalizedMean_const_mul, witness_projectedProduct p depth unit]
    ring
  refine ⟨GraphFlux.Controls.control_wet p depth, value, ?_⟩
  rw [mismatch_reverse, value, neg_div]

theorem wet_witness_signs (p : Parameters) (depth : p.physical.1.depth = 1) (unit : p.fundamental = 1) :
    0 < mismatch p responseBand (controlHeight p) witnessHeight (controlVelocity p) ∧
    mismatch p responseBand (controlHeight p) witnessHeight (reverseVelocity (controlVelocity p)) < 0 := by
  have values := (wet_witness_unmatched_work p depth unit).2
  have pos : 0 < p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension :=
    add_pos (mul_pos p.physical.2.density p.physical.2.gravity) p.physical.2.surfaceTension
  rw [values.1, values.2]
  exact ⟨div_pos pos (by norm_num), div_neg_of_neg_of_pos (neg_neg_of_pos pos) (by norm_num)⟩

/-- A concrete wet witness with unit physical parameters. -/
theorem unit_wet_witness :
    let p := GraphWindImpulse.Controls.unitParameters.parameters
    (∀ x, -p.physical.1.depth < controlHeight p x) ∧
    mismatch p responseBand (controlHeight p) witnessHeight (controlVelocity p) = 1 / 512 ∧
    mismatch p responseBand (controlHeight p) witnessHeight (reverseVelocity (controlVelocity p)) = -(1 / 512) := by
  let p := GraphWindImpulse.Controls.unitParameters.parameters
  have depth : p.physical.1.depth = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have unit : p.fundamental = 1 := depth
  have stiffness : p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension = 2 := by
    change ((1 : ℚ) : ℝ) * ((1 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) = 2
    norm_num
  have result := wet_witness_unmatched_work p depth unit
  rw [stiffness] at result
  norm_num at result ⊢
  exact result

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
