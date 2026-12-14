import Navier.Semantics.DriftKernel

/-! The wind-drift layer as a load on the mode equation, in the drift-following (Piola) variable.

Native depth `s ∈ [0, 1]` with `0` the bottom. A kinetic test `x` or state `y` is read phase by
phase through its slopes `φ' = d_H 0` and values `φ = K φ'`; `J` turns the two phases and
`α = k.wavevector 0` is the along-wind wavenumber. On poloidal tests the drift is the load
* advection `α ∫ U (ρ h ⟨J φ_x, φ_y⟩ + ρ / (q ^ 2 h) ⟨J φ'_x, φ'_y⟩)`;
* shear `α (ρ / q ^ 2) ∫ g ⟨J φ'_x, φ_y 1 - φ_y⟩`, with `g = G (h (1 - s))`;
* jet `α ((ρ / q ^ 2) ∫ J_x ⟨J φ'_x, z⟩ + ρ h ∫ U χ ⟨J φ_x, z⟩)`, `z` the normal trace
  of `y`;
* lift `α ((ρ / q ^ 2) ∫ (C_x ⟨J φ'_x, η⟩ + C_x' ⟨φ'_x, η⟩) +
  ρ h ∫ (Ĉ_z ⟨φ_x, η⟩ - Ĉ_z' ⟨J φ_x, η⟩))`, primes the imaginary parts, `η` the physical
  height and `C_z = α Ĉ_z`;
* surface `α μ q U_s ⟨η, V_p,s⟩`, the tangential traction (`c_tr = 2`, so the normal row is the
  rest row).
These are the real parts of `fem.py`'s Hermitian forms under `â = a 0 - i a 1`, with the
advection `-i α U V` on the right; no bound below depends on these signs. The load reads
tests and states only through their poloidal coordinate and the height, so the kinematic row and
the closed poloidal block are unchanged, and `α = 0` gives the zero load. The coefficients are
free elements of their spaces; that they are the profile's (`J_x = (χ - 1) G + U χ_z`, ...) and
that this weak equation is the physical one are premises outside Lean. -/

namespace Navier.Semantics.DriftLoad

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open DriftKernel
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- The along-wind wavenumber `α`, the outer factor of every drift term. -/
def windWave (k : Frequency) : ℝ := k.wavevector 0

/-! ### Readers of a kinetic state -/

section Readers

variable (p : Point) (k : Frequency)

/-- Slopes `φ'` of the two phases: the poloidal mass coordinates. -/
def slopes : H p k →L[ℝ] PhasePair :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ((PiLp.proj 2 (fun _ : Fin 2 => L2) 0).comp
      (massCoordinates p k).symm.toContinuousLinearMap).comp
        (PiLp.proj 2 (fun _ : Fin 2 => ScalarH p k) i))

/-- Values `φ = K φ'`: the vertical velocity of the two phases. -/
def values : H p k →L[ℝ] PhasePair := (pairMap K).comp (slopes p k)

/-- Phase `i` of the slopes is the poloidal mass coordinate. -/
theorem slopes_apply (u : H p k) (i : Fin 2) :
    slopes p k u i = (massCoordinates p k).symm (u i) 0 := rfl

/-- The values are the primitives of the slopes. -/
theorem values_eq (u : H p k) : values p k u = pairMap K (slopes p k u) := rfl

/-- The normal trace is the top value of the slopes. -/
theorem normalTrace_slopes (u : H p k) (i : Fin 2) :
    normalTrace p k u i = trace (slopes p k u i) := rfl

/-- The mass weights of the poloidal readers. -/
theorem readers_norm_sq_le (u : H p k) :
    p.1.density * p.1.depth * ‖values p k u‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖slopes p k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have phase : ∀ i, p.1.density * p.1.depth * ‖K (slopes p k u i)‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖slopes p k u i‖ ^ 2 ≤ ‖u i‖ ^ 2 := by
    intro i
    have weight := mul_nonneg (mul_nonneg p.2.density.le p.2.depth.le)
      (sq_nonneg ‖(massCoordinates p k).symm (u i) 1‖)
    rw [← (massCoordinates p k).apply_symm_apply (u i), massCoordinates_norm, massMap_norm_sq,
      slopes_apply]
    linarith
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, values_eq, pairMap_apply, pairMap_apply]
  linarith [phase 0, phase 1]

/-- The slope weight: `‖slopes u‖ ^ 2 ≤ (q ^ 2 h / ρ) ‖u‖ ^ 2`. -/
theorem slopes_norm_sq_le (u : H p k) :
    ‖slopes p k u‖ ^ 2 ≤ waveNumber k ^ 2 * p.1.depth / p.1.density * ‖u‖ ^ 2 := by
  have bound := readers_norm_sq_le p k u
  have values := mul_nonneg (mul_nonneg p.2.density.le p.2.depth.le) (sq_nonneg ‖values p k u‖)
  have q := waveNumber_pos k
  have h := p.2.depth
  have ρ := p.2.density
  rw [div_mul_eq_mul_div, le_div_iff₀ ρ]
  have scaled := mul_le_mul_of_nonneg_left (show p.1.density / (waveNumber k ^ 2 * p.1.depth) *
    ‖slopes p k u‖ ^ 2 ≤ ‖u‖ ^ 2 by linarith) (by positivity : 0 ≤ waveNumber k ^ 2 * p.1.depth)
  have cancel : waveNumber k ^ 2 * p.1.depth * (p.1.density / (waveNumber k ^ 2 * p.1.depth) *
      ‖slopes p k u‖ ^ 2) = ‖slopes p k u‖ ^ 2 * p.1.density := by
    field_simp
  linarith

/-- The readers see only the poloidal part of a kinetic state. -/
theorem slopes_poloidalH (u : H p k) : slopes p k (poloidalH p k u) = slopes p k u := by
  apply PiLp.ext
  intro i
  rw [slopes_apply, slopes_apply, poloidalH_apply]
  obtain ⟨d, hd⟩ := (massCoordinates p k).surjective (u i)
  rw [← hd, scalarPoloidalH_coordinates, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, poloidalData_zero]

/-- The values see only the poloidal part. -/
theorem values_poloidalH (u : H p k) : values p k (poloidalH p k u) = values p k u := by
  rw [values_eq, values_eq, slopes_poloidalH]

/-- The slopes of an included strain element are `K` of its poloidal strain coordinate. -/
theorem slopes_inclusion (v : V p k) (i : Fin 2) :
    slopes p k (inclusion p k v) i = K ((strainCoordinates p k).symm (v i) 0) := by
  rw [slopes_apply]
  change (massCoordinates p k).symm (scalarInclusion p k (v i)) 0 = _
  rw [← (strainCoordinates p k).apply_symm_apply (v i), scalarInclusion_coordinates,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

end Readers

/-! ### The five terms -/

section Terms

variable (p : Point) (k : Frequency)

/-- The kinetic test functional `x ↦ ⟨P, T x⟩`. -/
def pairLoad (T : H p k →L[ℝ] PhasePair) : PhasePair →L[ℝ] StrongDual ℝ (H p k) :=
  ((ContinuousLinearMap.compL ℝ (H p k) PhasePair ℝ).flip T).comp (innerSL ℝ)

/-- `pairLoad T P` pairs `P` with the reading of the test. -/
theorem pairLoad_apply (T : H p k →L[ℝ] PhasePair) (P : PhasePair) (x : H p k) :
    pairLoad p k T P x = inner ℝ P (T x) := rfl

/-- A volume term `(c, y) ↦ (x ↦ ⟨P c y, T x⟩)` with test reader `T`. -/
def volume {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S]
    [NormedSpace ℝ S] (T : H p k →L[ℝ] PhasePair) (P : E →L[ℝ] S →L[ℝ] PhasePair) :
    E →L[ℝ] S →L[ℝ] StrongDual ℝ (H p k) :=
  (ContinuousLinearMap.compL ℝ S PhasePair (StrongDual ℝ (H p k)) (pairLoad p k T)).comp P

/-- A volume term pairs `P e s` with the reading of the test. -/
theorem volume_apply {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (T : H p k →L[ℝ] PhasePair)
    (P : E →L[ℝ] S →L[ℝ] PhasePair) (e : E) (s : S) (x : H p k) :
    volume p k T P e s x = inner ℝ (P e s) (T x) := rfl

/-- Advection by the speed `U ∈ L∞`, skew on the kinetic space. -/
def advection : Lp ℝ ∞ unitMeasure →L[ℝ] H p k →L[ℝ] StrongDual ℝ (H p k) :=
  windWave k • ((p.1.density * p.1.depth) • volume p k (pairTurn.comp (values p k))
      ((pairwise mulL).bilinearComp (ContinuousLinearMap.id ℝ _) (values p k)) +
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • volume p k (pairTurn.comp (slopes p k))
      ((pairwise mulL).bilinearComp (ContinuousLinearMap.id ℝ _) (slopes p k)))

/-- Advection in the readers. -/
theorem advection_apply (U : Lp ℝ ∞ unitMeasure) (y x : H p k) :
    advection p k U y x = windWave k * (p.1.density * p.1.depth *
        inner ℝ (pairwise mulL U (values p k y)) (pairTurn (values p k x)) +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) *
        inner ℝ (pairwise mulL U (slopes p k y)) (pairTurn (slopes p k x))) := rfl

/-- Shear production of the drift shear `g`, against the tails of the state slopes. -/
def shearVolume : L2 →L[ℝ] H p k →L[ℝ] StrongDual ℝ (H p k) :=
  (windWave k * (p.1.density / waveNumber k ^ 2)) • volume p k (pairTurn.comp (slopes p k))
    ((pairwise shearMul).bilinearComp (ContinuousLinearMap.id ℝ _) (slopes p k))

/-- The shear volume in the readers. -/
theorem shearVolume_apply (g : L2) (y x : H p k) :
    shearVolume p k g y x = windWave k * (p.1.density / waveNumber k ^ 2) *
      inner ℝ (pairwise shearMul g (slopes p k y)) (pairTurn (slopes p k x)) := rfl

/-- The jet `T_J` of the kernels `(J_x, U χ)` against the normal trace `z` of the state. -/
def jVolume : L2 × L2 →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (H p k) :=
  windWave k • ((p.1.density / waveNumber k ^ 2) • volume p k (slopes p k)
      (outer.bilinearComp (ContinuousLinearMap.fst ℝ L2 L2) (-phaseTurn)) +
    (p.1.density * p.1.depth) • volume p k (values p k)
      (outer.bilinearComp (ContinuousLinearMap.snd ℝ L2 L2) (-phaseTurn)))

/-- The jet in the readers. -/
theorem jVolume_apply (j : L2 × L2) (z : PhaseVector) (x : H p k) :
    jVolume p k j z x = windWave k * (p.1.density / waveNumber k ^ 2 *
        inner ℝ (outer j.1 (-phaseTurn z)) (slopes p k x) +
      p.1.density * p.1.depth * inner ℝ (outer j.2 (-phaseTurn z)) (values p k x)) := rfl

/-- The lift `T_C` of the kernels `((C_x, C_x'), (Ĉ_z, Ĉ_z'))` against the height `η`. -/
def cVolume : (L2 × L2) × (L2 × L2) →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (H p k) :=
  windWave k • ((p.1.density / waveNumber k ^ 2) • volume p k (slopes p k)
      (outer.bilinearComp ((ContinuousLinearMap.fst ℝ L2 L2).comp
          (ContinuousLinearMap.fst ℝ (L2 × L2) (L2 × L2))) (-phaseTurn) +
        outer.bilinearComp ((ContinuousLinearMap.snd ℝ L2 L2).comp
          (ContinuousLinearMap.fst ℝ (L2 × L2) (L2 × L2))) (ContinuousLinearMap.id ℝ _)) +
    (p.1.density * p.1.depth) • volume p k (values p k)
      (outer.bilinearComp ((ContinuousLinearMap.fst ℝ L2 L2).comp
          (ContinuousLinearMap.snd ℝ (L2 × L2) (L2 × L2))) (ContinuousLinearMap.id ℝ _) -
        outer.bilinearComp ((ContinuousLinearMap.snd ℝ L2 L2).comp
          (ContinuousLinearMap.snd ℝ (L2 × L2) (L2 × L2))) (-phaseTurn)))

/-- The lift in the readers. -/
theorem cVolume_apply (l : (L2 × L2) × (L2 × L2)) (η : PhaseVector) (x : H p k) :
    cVolume p k l η x = windWave k * (p.1.density / waveNumber k ^ 2 *
        inner ℝ (outer l.1.1 (-phaseTurn η) + outer l.1.2 η) (slopes p k x) +
      p.1.density * p.1.depth *
        inner ℝ (outer l.2.1 η - outer l.2.2 (-phaseTurn η)) (values p k x)) := rfl

/-- The tangential traction `μ α q U_s η` of the drift at the surface. -/
def tangential : ℝ →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  (windWave k * p.1.viscosity * waveNumber k) •
    (ContinuousLinearMap.compL ℝ PhaseVector PhaseVector (StrongDual ℝ (V p k))
      (longitudinalLoad p k)).comp (ContinuousLinearMap.lsmul ℝ ℝ)

/-- The tangential term pairs the height with the longitudinal top velocity. -/
theorem tangential_apply (s : ℝ) (η : PhaseVector) (v : V p k) :
    tangential p k s η v = windWave k * p.1.viscosity * waveNumber k *
      (s * inner ℝ η (longitudinalVelocityTrace p k v)) := by
  change windWave k * p.1.viscosity * waveNumber k * longitudinalLoad p k (s • η) v = _
  rw [longitudinalLoad_apply, real_inner_smul_left]

/-- The tangential term is a longitudinal surface load. -/
theorem tangential_eq (s : ℝ) (η : PhaseVector) :
    tangential p k s η = longitudinalLoad p k ((windWave k * p.1.viscosity * waveNumber k * s) • η) := by
  ext v
  rw [tangential_apply, longitudinalLoad_apply, real_inner_smul_left]
  ring

end Terms

/-! ### Coefficients and the load -/

/-- Coefficients of the drift load at one time: speed `U ∈ L∞`, shear `g`, jet kernels
`(J_x, U χ)`, lift kernels `((Re C_x, Im C_x), (Re Ĉ_z, Im Ĉ_z))` and surface speed `U_s`. -/
abbrev DriftCoefficients :=
  Lp ℝ ∞ unitMeasure × L2 × (L2 × L2) × ((L2 × L2) × (L2 × L2)) × ℝ

/-- The drift speed. -/
def speed : DriftCoefficients →L[ℝ] Lp ℝ ∞ unitMeasure := ContinuousLinearMap.fst ℝ _ _

/-- The drift shear `g`. -/
def shear : DriftCoefficients →L[ℝ] L2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The jet kernels. -/
def jet : DriftCoefficients →L[ℝ] L2 × L2 :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- The lift kernels. -/
def lift : DriftCoefficients →L[ℝ] (L2 × L2) × (L2 × L2) :=
  (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The surface speed `U_s`. -/
def surface : DriftCoefficients →L[ℝ] ℝ :=
  (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

section Load

variable (p : Point) (k : Frequency)

/-- The volume terms read by the kinetic norm: advection, shear and jet. -/
def kineticVolume : DriftCoefficients →L[ℝ] X p k →L[ℝ] StrongDual ℝ (H p k) :=
  (advection p k).bilinearComp speed (velocity p k) +
    (shearVolume p k).bilinearComp shear (velocity p k) +
    (jVolume p k).bilinearComp jet ((normalTrace p k).comp (velocity p k))

/-- The volume term read through the height: lift. -/
def heightVolume : DriftCoefficients →L[ℝ] X p k →L[ℝ] StrongDual ℝ (H p k) :=
  (cVolume p k).bilinearComp lift (physicalHeight p k)

/-- All volume terms, a kinetic functional of the test. -/
def driftVolume : DriftCoefficients →L[ℝ] X p k →L[ℝ] StrongDual ℝ (H p k) :=
  kineticVolume p k + heightVolume p k

/-- The kinetic volume terms. -/
theorem kineticVolume_apply (c : DriftCoefficients) (y : X p k) (x : H p k) :
    kineticVolume p k c y x = advection p k (speed c) (velocity p k y) x +
      shearVolume p k (shear c) (velocity p k y) x +
      jVolume p k (jet c) (normalTrace p k (velocity p k y)) x := rfl

/-- The height volume term. -/
theorem heightVolume_apply (c : DriftCoefficients) (y : X p k) (x : H p k) :
    heightVolume p k c y x = cVolume p k (lift c) (physicalHeight p k y) x := rfl

/-- A volume map tested on included strain elements and fed with included forms. -/
def formVolume (B : DriftCoefficients →L[ℝ] X p k →L[ℝ] StrongDual ℝ (H p k)) :
    DriftCoefficients →L[ℝ] W p k →L[ℝ] StrongDual ℝ (V p k) :=
  (ContinuousLinearMap.compL ℝ (W p k) (StrongDual ℝ (H p k)) (StrongDual ℝ (V p k))
      ((ContinuousLinearMap.compL ℝ (V p k) (H p k) ℝ).flip (inclusion p k))).comp
    (B.bilinearComp (ContinuousLinearMap.id ℝ _) (stateInclusion p k))

/-- A form volume tests the inclusion of `v` against the state of `w`. -/
theorem formVolume_apply (B : DriftCoefficients →L[ℝ] X p k →L[ℝ] StrongDual ℝ (H p k))
    (c : DriftCoefficients) (w : W p k) (v : V p k) :
    formVolume p k B c w v = B c (stateInclusion p k w) (inclusion p k v) := rfl

/-- The load spent against the kinetic norm. -/
def driftKinetic : DriftCoefficients →L[ℝ] W p k →L[ℝ] StrongDual ℝ (V p k) :=
  formVolume p k (kineticVolume p k)

/-- The load reading the height: lift and tangential traction. -/
def driftHeight : DriftCoefficients →L[ℝ] W p k →L[ℝ] StrongDual ℝ (V p k) :=
  formVolume p k (heightVolume p k) +
    (tangential p k).bilinearComp surface (formPhysicalHeight p k)

/-- The drift load on the mode equation. -/
def driftLoad : DriftCoefficients →L[ℝ] W p k →L[ℝ] StrongDual ℝ (V p k) :=
  driftKinetic p k + driftHeight p k

/-- The kinetic part of the load. -/
theorem driftKinetic_apply (c : DriftCoefficients) (w : W p k) (v : V p k) :
    driftKinetic p k c w v = kineticVolume p k c (stateInclusion p k w) (inclusion p k v) := rfl

/-- The height part of the load. -/
theorem driftHeight_apply (c : DriftCoefficients) (w : W p k) (v : V p k) :
    driftHeight p k c w v = heightVolume p k c (stateInclusion p k w) (inclusion p k v) +
      tangential p k (surface c) (formPhysicalHeight p k w) v := rfl

/-- The load is its kinetic part plus its height part. -/
theorem driftLoad_apply (c : DriftCoefficients) (w : W p k) (v : V p k) :
    driftLoad p k c w v = driftKinetic p k c w v + driftHeight p k c w v := rfl

/-- The drift load is the volume terms on the inclusion plus the tangential traction. -/
theorem driftLoad_eq (c : DriftCoefficients) (w : W p k) (v : V p k) :
    driftLoad p k c w v = driftVolume p k c (stateInclusion p k w) (inclusion p k v) +
      tangential p k (surface c) (formPhysicalHeight p k w) v := by
  rw [driftLoad_apply, driftKinetic_apply, driftHeight_apply]
  change _ = kineticVolume p k c _ _ + heightVolume p k c _ _ + _
  ring

end Load

/-! ### Closure of the poloidal block -/

section Closure

variable (p : Point) (k : Frequency)

/-- The volume terms read the test only through its poloidal part. -/
theorem driftVolume_poloidalH (c : DriftCoefficients) (y : X p k) (x : H p k) :
    driftVolume p k c y (poloidalH p k x) = driftVolume p k c y x := by
  change kineticVolume p k c y _ + heightVolume p k c y _ =
    kineticVolume p k c y x + heightVolume p k c y x
  simp only [kineticVolume_apply, heightVolume_apply, advection_apply, shearVolume_apply,
    jVolume_apply, cVolume_apply, slopes_poloidalH, values_poloidalH]

/-- The volume terms read the state only through its poloidal part and the height. -/
theorem driftVolume_poloidalX (c : DriftCoefficients) (y : X p k) (x : H p k) :
    driftVolume p k c (poloidalX p k y) x = driftVolume p k c y x := by
  change kineticVolume p k c _ x + heightVolume p k c _ x =
    kineticVolume p k c y x + heightVolume p k c y x
  simp only [kineticVolume_apply, heightVolume_apply, advection_apply, shearVolume_apply,
    jVolume_apply, cVolume_apply, velocity_poloidalX, slopes_poloidalH, values_poloidalH,
    normalTrace_poloidalH, physicalHeight_poloidalX]

/-- The drift load reads the test only through its poloidal part. -/
theorem driftLoad_poloidalV (c : DriftCoefficients) (w : W p k) :
    (driftLoad p k c w).comp (poloidalV p k) = driftLoad p k c w := by
  ext v
  rw [ContinuousLinearMap.comp_apply, driftLoad_eq, driftLoad_eq, inclusion_poloidalV,
    driftVolume_poloidalH, tangential_apply, tangential_apply, longitudinalVelocityTrace_poloidalV]

/-- The drift load reads the state only through its poloidal part and the height. -/
theorem driftLoad_poloidalW (c : DriftCoefficients) (w : W p k) :
    driftLoad p k c (poloidalW p k w) = driftLoad p k c w := by
  ext v
  have height : formPhysicalHeight p k (poloidalW p k w) = formPhysicalHeight p k w := by
    change (heightScale p k)⁻¹ • formHeightEnergy p k (poloidalW p k w) =
      (heightScale p k)⁻¹ • formHeightEnergy p k w
    rw [formHeightEnergy_poloidalW]
  rw [driftLoad_eq, driftLoad_eq, stateInclusion_poloidalW, driftVolume_poloidalX, height]

/-- On poloidal tests the load sees only the poloidal part of the state. -/
theorem driftLoad_poloidal_closed (c : DriftCoefficients) (w : W p k) :
    (driftLoad p k c w).comp (poloidalV p k) = driftLoad p k c (poloidalW p k w) := by
  rw [driftLoad_poloidalV, driftLoad_poloidalW]

/-- The drift load does not force the transverse sector. -/
theorem driftLoad_transverseV (c : DriftCoefficients) (w : W p k) :
    (driftLoad p k c w).comp (transverseV p k) = 0 := by
  ext v
  rw [ContinuousLinearMap.comp_apply, ← driftLoad_poloidalV, ContinuousLinearMap.comp_apply,
    poloidalV_transverseV, map_zero, zero_apply]

/-- Crosswind: with no along-wind wavenumber the drift load vanishes. -/
theorem driftLoad_crosswind (crosswind : k.wavevector 0 = 0) : driftLoad p k = 0 := by
  have zero : windWave k = 0 := by simp [windWave, crosswind]
  refine ContinuousLinearMap.ext fun c => ContinuousLinearMap.ext fun w =>
    ContinuousLinearMap.ext fun v => ?_
  rw [driftLoad_eq, zero_apply, zero_apply, zero_apply]
  change kineticVolume p k c _ _ + heightVolume p k c _ _ + _ = 0
  simp only [kineticVolume_apply, heightVolume_apply, advection_apply, shearVolume_apply,
    jVolume_apply, cVolume_apply, tangential_apply, zero, zero_mul, add_zero]

end Closure

/-! ### Time regularity and the projected equation -/

/-- Along an `L2` history with measurable bounded coefficients the drift load is `L2` in time. -/
theorem driftLoad_memLp (p : Point) (k : Frequency) {a b C : ℝ} {c : ℝ → DriftCoefficients}
    {u : ℝ → W p k} (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ C) (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (fun t => driftLoad p k (c t) (u t)) 2 (timeMeasure a b) := by
  refine hu.of_le_mul (c := ‖driftLoad p k‖ * C)
    ((driftLoad p k).aestronglyMeasurable_comp₂ measurable hu.1) ?_
  filter_upwards [bounded] with t bound
  calc ‖driftLoad p k (c t) (u t)‖ ≤ ‖driftLoad p k‖ * ‖c t‖ * ‖u t‖ :=
        (driftLoad p k).le_opNorm₂ _ _
    _ ≤ ‖driftLoad p k‖ * C * ‖u t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (driftLoad p k).opNorm_nonneg)
          (norm_nonneg _)
    _ = _ := rfl

/-- The poloidal restriction of the right-hand side, for any load. -/
theorem evolutionRhs_poloidal_load (p : Point) (k : Frequency) (g : ℝ → StrongDual ℝ (V p k))
    (d : ℝ → W p k) (t : ℝ) :
    poloidalRestrict p k (evolutionRhs p k g d t) =
      evolutionRhs p k (fun s => (g s).comp (poloidalV p k)) (fun s => poloidalW p k (d s)) t := by
  ext w
  simp only [poloidalRestrict_apply, ContinuousLinearMap.comp_apply, evolutionRhs,
    sub_apply, momentumInsert_apply, formVelocity_poloidalW,
    coupledForm_poloidalW_right]

/-- The projected weak equation of the drift problem. `u` solves the mode equation with the
background load `f`, the drift load and a remainder `τ` that annihilates poloidal tests; its
poloidal part solves the equation with the poloidal background and the drift load of the
poloidal part. -/
theorem drift_poloidal_weak (p : Point) (k : Frequency) {a b C : ℝ} {c : ℝ → DriftCoefficients}
    {f τ : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ C) (hu : MemLp u 2 (timeMeasure a b))
    (hf : MemLp f 2 (timeMeasure a b)) (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0) :
    HasWeakTimeDerivative p k a b (fun t => poloidalW p k (u t))
      (evolutionRhs p k (fun t => (f t).comp (poloidalV p k) + driftLoad p k (c t) (poloidalW p k (u t)))
        (fun t => poloidalW p k (u t))) := by
  have load : MemLp (fun t => f t + driftLoad p k (c t) (u t) + τ t) 2 (timeMeasure a b) :=
    (hf.add (driftLoad_memLp p k measurable bounded hu)).add hτ
  have projected := weak_derivative_poloidal p k hu
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k load hu) weak
  apply weak_derivative_congr_ae p k projected
  filter_upwards [transverse] with t zero
  rw [evolutionRhs_poloidal_load]
  simp only [evolutionRhs, ContinuousLinearMap.add_comp, zero, add_zero, driftLoad_poloidal_closed]

end

end Navier.Semantics.DriftLoad

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftLoad.windWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.windWave

/-- info: 'Navier.Semantics.DriftLoad.slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.slopes

/-- info: 'Navier.Semantics.DriftLoad.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.values

/-- info: 'Navier.Semantics.DriftLoad.slopes_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.slopes_apply

/-- info: 'Navier.Semantics.DriftLoad.values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.values_eq

/-- info: 'Navier.Semantics.DriftLoad.normalTrace_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.normalTrace_slopes

/-- info: 'Navier.Semantics.DriftLoad.readers_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.readers_norm_sq_le

/-- info: 'Navier.Semantics.DriftLoad.slopes_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.slopes_norm_sq_le

/-- info: 'Navier.Semantics.DriftLoad.slopes_poloidalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.slopes_poloidalH

/-- info: 'Navier.Semantics.DriftLoad.values_poloidalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.values_poloidalH

/-- info: 'Navier.Semantics.DriftLoad.slopes_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.slopes_inclusion

/-- info: 'Navier.Semantics.DriftLoad.pairLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.pairLoad

/-- info: 'Navier.Semantics.DriftLoad.pairLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.pairLoad_apply

/-- info: 'Navier.Semantics.DriftLoad.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.volume

/-- info: 'Navier.Semantics.DriftLoad.volume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.volume_apply

/-- info: 'Navier.Semantics.DriftLoad.advection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.advection

/-- info: 'Navier.Semantics.DriftLoad.advection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.advection_apply

/-- info: 'Navier.Semantics.DriftLoad.shearVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.shearVolume

/-- info: 'Navier.Semantics.DriftLoad.shearVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.shearVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.jVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.jVolume

/-- info: 'Navier.Semantics.DriftLoad.jVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.jVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.cVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.cVolume

/-- info: 'Navier.Semantics.DriftLoad.cVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.cVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.tangential

/-- info: 'Navier.Semantics.DriftLoad.tangential_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.tangential_apply

/-- info: 'Navier.Semantics.DriftLoad.tangential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.tangential_eq

/-- info: 'Navier.Semantics.DriftLoad.DriftCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.DriftCoefficients

/-- info: 'Navier.Semantics.DriftLoad.speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.speed

/-- info: 'Navier.Semantics.DriftLoad.shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.shear

/-- info: 'Navier.Semantics.DriftLoad.jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.jet

/-- info: 'Navier.Semantics.DriftLoad.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.lift

/-- info: 'Navier.Semantics.DriftLoad.surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.surface

/-- info: 'Navier.Semantics.DriftLoad.kineticVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.kineticVolume

/-- info: 'Navier.Semantics.DriftLoad.heightVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.heightVolume

/-- info: 'Navier.Semantics.DriftLoad.driftVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftVolume

/-- info: 'Navier.Semantics.DriftLoad.kineticVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.kineticVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.heightVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.heightVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.formVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.formVolume

/-- info: 'Navier.Semantics.DriftLoad.formVolume_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.formVolume_apply

/-- info: 'Navier.Semantics.DriftLoad.driftKinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftKinetic

/-- info: 'Navier.Semantics.DriftLoad.driftHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftHeight

/-- info: 'Navier.Semantics.DriftLoad.driftLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad

/-- info: 'Navier.Semantics.DriftLoad.driftKinetic_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftKinetic_apply

/-- info: 'Navier.Semantics.DriftLoad.driftHeight_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftHeight_apply

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_apply

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_eq

/-- info: 'Navier.Semantics.DriftLoad.driftVolume_poloidalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftVolume_poloidalH

/-- info: 'Navier.Semantics.DriftLoad.driftVolume_poloidalX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftVolume_poloidalX

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_poloidalV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_poloidalV

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_poloidalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_poloidalW

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_poloidal_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_poloidal_closed

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_transverseV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_transverseV

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_crosswind

/-- info: 'Navier.Semantics.DriftLoad.driftLoad_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.driftLoad_memLp

/-- info: 'Navier.Semantics.DriftLoad.evolutionRhs_poloidal_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.evolutionRhs_poloidal_load

/-- info: 'Navier.Semantics.DriftLoad.drift_poloidal_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftLoad.drift_poloidal_weak
