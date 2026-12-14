import Navier.FreeSurfaceResponseCurl.GraphKinetic.ControlsBasis

/-! The constant Fourier component of volume defect does not determine kinetic
power. The three interacting waves are all in the original response band. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Transport
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

private def waveCos (k : Wavevector) (x : Horizontal) : ℝ := Real.cos (angle k x)

private theorem waveCos_continuous (k : Wavevector) : Continuous (waveCos k) := by
  unfold waveCos angle
  fun_prop

private def cosineMean (k : Wavevector) : ℝ := if k = 0 then 1 else 0

private theorem waveCos_mean (k : Wavevector) : patchMean (waveCos k) = cosineMean k :=
  patchMean_cos k

private theorem waveCos_product (a b : Wavevector) (x : Horizontal) :
    waveCos a x * waveCos b x = (1 / 2 : ℝ) * (waveCos (a - b) x + waveCos (a + b) x) := by
  have plus : angle (a + b) x = angle a x + angle b x := by
    simp only [angle, Pi.add_apply, Int.cast_add]
    ring
  have minus : angle (a - b) x = angle a x - angle b x := by
    simp only [angle, Pi.sub_apply, Int.cast_sub]
    ring
  unfold waveCos
  rw [plus, minus, ← Real.two_mul_cos_mul_cos]
  ring

private theorem waveCos_pair_mean (a b : Wavevector) :
    patchMean (fun x => waveCos a x * waveCos b x) =
      (1 / 2 : ℝ) * (cosineMean (a - b) + cosineMean (a + b)) := by
  simp only [waveCos_product]
  change patchMean ((1 / 2 : ℝ) • (waveCos (a - b) + waveCos (a + b))) = _
  rw [patchMean_smul, patchMean_add (waveCos_continuous _) (waveCos_continuous _), waveCos_mean, waveCos_mean]

private theorem waveCos_triple_mean (a b c : Wavevector) :
    patchMean (fun x => waveCos a x * waveCos b x * waveCos c x) =
      (cosineMean (a - b - c) + cosineMean (a - b + c) +
        (cosineMean (a + b - c) + cosineMean (a + b + c))) / 4 := by
  let f (k : Wavevector) : Horizontal → ℝ := fun x => waveCos k x * waveCos c x
  have cf (k : Wavevector) : Continuous (f k) := (waveCos_continuous k).mul (waveCos_continuous c)
  have eq (x : Horizontal) : waveCos a x * waveCos b x * waveCos c x =
      (1 / 2 : ℝ) * (f (a - b) x + f (a + b) x) := by
    rw [waveCos_product a b]
    simp only [f]
    ring
  simp only [eq]
  change patchMean ((1 / 2 : ℝ) • (f (a - b) + f (a + b))) = _
  rw [patchMean_smul, patchMean_add (cf _) (cf _)]
  simp only [f, waveCos_pair_mean]
  ring

private theorem dimensionless_mean (p : Parameters) (f : Horizontal → ℝ) :
    normalizedMean p (fun x => f (p.fundamental • x)) = patchMean f := by
  simp only [normalizedMean, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]

private def aWave : Wavevector := ![1, 0]
private def bWave : Wavevector := ![0, 2]
private def cWave : Wavevector := ![1, 2]

private theorem requested_triad_moments :
    patchMean (fun x => waveCos aWave x * waveCos aWave x * waveCos bWave x) = 0 ∧
    patchMean (fun x => waveCos aWave x * waveCos cWave x * waveCos bWave x) = 1 / 4 ∧
    patchMean (fun x => waveCos cWave x * waveCos cWave x * waveCos bWave x) = 0 := by
  rw [waveCos_triple_mean, waveCos_triple_mean, waveCos_triple_mean]
  unfold cosineMean
  simp (disch := decide) only [if_pos, if_neg]
  norm_num

/-- At unit fundamental this is `r [cos(x) e_y + cos(x+2y) (-2,1,0)]`. -/
def slipVelocity (p : Parameters) : SlabVelocity := transverseVelocity p ![1, 0, 1]

theorem slipVelocity_eq (p : Parameters) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    slipVelocity p z x i = depthCoordinate p z *
      ![-2 * cosine p 2 x, cosine p 0 x + cosine p 2 x, 0] i := by
  fin_cases i <;> norm_num [slipVelocity, transverseVelocity_eq, transverseDirection, catalogue_words,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]

/-- Zero mean volume defect can coexist with the exact nonzero kinetic cost
`ρ/4`, even as the entire unweighted graph-normal velocity vanishes. -/
theorem mean_zero_defect_has_kinetic_power (p : Parameters) :
    (∀ x, GraphFlux.graphFlux (slipVelocity p) 0 x = 0) ∧
    normalizedMean p (heightRate p) = 0 ∧
    surfaceSlip p (slipVelocity p) 0 (heightRate p) = p.physical.1.density / 4 := by
  have noFlux (x : Horizontal) : GraphFlux.graphFlux (slipVelocity p) 0 x = 0 :=
    transverseVelocity_flat_flux p _ x
  have heightContact (x : Horizontal) : heightRate p x = waveCos bWave (p.fundamental • x) := by
    rw [heightRate_eq]
    rfl
  refine ⟨noFlux, ?_, ?_⟩
  · rw [show heightRate p = _ from funext heightContact, dimensionless_mean p (waveCos bWave), waveCos_mean]
    have nonzero : bWave ≠ 0 := by decide
    exact if_neg nonzero
  · let A := waveCos aWave
    let B := waveCos bWave
    let C := waveCos cWave
    have cosA (x : Horizontal) : cosine p 0 x = A (p.fundamental • x) := rfl
    have cosC (x : Horizontal) : cosine p 2 x = C (p.fundamental • x) := rfl
    have depthTop : depthCoordinate p 0 = 1 := by simp [depthCoordinate, p.physical.2.depth.ne']
    have density (x : Horizontal) :
        kineticDensity p.physical.1.density (slipVelocity p) (0 : ℝ) x * heightRate p x =
        p.physical.1.density / 2 *
          ((A (p.fundamental • x) * A (p.fundamental • x) * B (p.fundamental • x)) +
           2 * (A (p.fundamental • x) * C (p.fundamental • x) * B (p.fundamental • x)) +
           5 * (C (p.fundamental • x) * C (p.fundamental • x) * B (p.fundamental • x))) := by
      simp only [kineticDensity, heightContact, Fin.sum_univ_three, slipVelocity_eq, depthTop, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cosA, cosC]
      dsimp only [B]
      ring
    unfold surfaceSlip
    simp only [Pi.zero_apply, noFlux, sub_zero, density]
    let f : Horizontal → ℝ := fun x => A x * A x * B x
    let g : Horizontal → ℝ := fun x => A x * C x * B x
    let h : Horizontal → ℝ := fun x => C x * C x * B x
    rw [dimensionless_mean p (fun y => p.physical.1.density / 2 * (f y + 2 * g y + 5 * h y))]
    have cA := waveCos_continuous aWave
    have cB := waveCos_continuous bWave
    have cC := waveCos_continuous cWave
    have cf : Continuous f := (cA.mul cA).mul cB
    have cg : Continuous g := (cA.mul cC).mul cB
    have ch : Continuous h := (cC.mul cC).mul cB
    change patchMean ((p.physical.1.density / 2) • (f + (2 : ℝ) • g + (5 : ℝ) • h)) = _
    have cg2 : Continuous ((2 : ℝ) • g) := cg.const_smul (2 : ℝ)
    have ch5 : Continuous ((5 : ℝ) • h) := ch.const_smul (5 : ℝ)
    rw [patchMean_smul, patchMean_add (cf.add cg2) ch5, patchMean_add cf cg2, patchMean_smul, patchMean_smul]
    have moments := requested_triad_moments
    change patchMean f = 0 ∧ patchMean g = 1 / 4 ∧ patchMean h = 0 at moments
    rw [moments.1, moments.2.1, moments.2.2]
    ring

/-- The same example changes the actual column energy along an affine motion
of the graph, with the Eulerian velocity held steady. -/
theorem mean_zero_defect_energy_derivative (p : Parameters) :
    HasDerivAt (fun t => kineticEnergy p (slipVelocity p) (fun x => t * heightRate p x))
      (p.physical.1.density / 4) 0 := by
  have vel := transverseVelocity_smooth p ![1, 0, 1]
  have cs : ContDiff ℝ ∞ (heightRate p) := GraphFlux.physicalHeight_smooth p heightRateCoefficients
  have h := kineticEnergy_hasDerivAt p (fun _ => slipVelocity p) (fun t x => t * heightRate p x) 0 0
    (heightRate p) (fun i => (vel i).comp contDiff_snd)
    (contDiff_fst.mul (cs.comp contDiff_snd)) (fun z x i => hasDerivAt_const 0 (slipVelocity p z x i))
    (fun x => by simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (heightRate p x))
  have flat : (fun x => (0 : ℝ) * heightRate p x) = (0 : Horizontal → ℝ) := funext fun _ => zero_mul _
  change HasDerivAt _ (kineticRate p (slipVelocity p) 0
    (fun x => (0 : ℝ) * heightRate p x) (heightRate p)) 0 at h
  rw [flat] at h
  have control := mean_zero_defect_has_kinetic_power p
  have same : kineticRate p (slipVelocity p) 0 0 (heightRate p) = surfaceSlip p (slipVelocity p) 0 (heightRate p) := by
    simp [kineticRate, kineticPowerDensity, columnMean, columnIntegral, movingBoundaryPower,
      surfaceSlip, control.1, normalizedMean, patchMean_const]
  rwa [same, control.2.2] at h

/-- The retained horizontal shear has horizontal mean-square one half. -/
theorem first_cosine_mean_square (p : Parameters) :
    normalizedMean p (fun x => cosine p 0 x ^ 2) = 1 / 2 := by
  change normalizedMean p (fun x => waveCos aWave (p.fundamental • x) ^ 2) = _
  rw [dimensionless_mean p (fun y => waveCos aWave y ^ 2)]
  simp only [pow_two, waveCos_pair_mean, cosineMean, sub_self, if_true]
  have nonzero : aWave + aWave ≠ 0 := by decide
  simp [nonzero]

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls
