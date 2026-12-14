import Navier.Semantics.FreeSurfaceModeStateSpace
import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! Physical boundary work at one nonzero horizontal frequency. The two phases
are the normalized cosine and sine coefficients of a real sign pair. -/

namespace Navier.Semantics.FreeSurfaceModeTraction

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical
open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The quarter-turn sending a scalar shear potential to physical longitudinal shear. -/
def phaseTurn : PhaseVector →L[ℝ] PhaseVector :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1,
      -(PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)])

theorem phaseTurn_apply (a : PhaseVector) : phaseTurn a = WithLp.toLp 2 ![a 1, -a 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem phaseTurn_norm (a : PhaseVector) : ‖phaseTurn a‖ = ‖a‖ := by
  have square : ‖phaseTurn a‖ ^ 2 = ‖a‖ ^ 2 := by
    simp [phaseTurn_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, add_comm]
  nlinarith [norm_nonneg (phaseTurn a), norm_nonneg a]

theorem phaseTurn_turn (a : PhaseVector) : phaseTurn (phaseTurn a) = -a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [phaseTurn_apply]

theorem phaseTurn_inner (a b : PhaseVector) :
    inner ℝ (phaseTurn a) (phaseTurn b) = inner ℝ a b := by
  simp [phaseTurn_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem phaseTurn_eq_rotate (a : PhaseVector) :
    phaseTurn a = FreeSurfaceHorizontalRealization.rotate a := phaseTurn_apply a

private def phaseMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin 2 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp (PiLp.proj 2 (fun _ : Fin 2 => E) i))

private def coordinateTrace (p : Point) (k : Frequency) (j : Fin 2) : V p k →L[ℝ] PhaseVector :=
  phaseMap (trace.comp ((PiLp.proj 2 (fun _ : Fin 2 => L2) j).comp
    (strainCoordinates p k).symm.toContinuousLinearMap))

/-- Physical upward velocity at the top, including both normalized phases. -/
def normalVelocityTrace (p : Point) (k : Frequency) : V p k →L[ℝ] PhaseVector :=
  (normalTrace p k).comp (inclusion p k)

/-- Unrotated top derivative divided by the physical factor κh. -/
def longitudinalPotentialTrace (p : Point) (k : Frequency) : V p k →L[ℝ] PhaseVector :=
  (waveNumber k * p.1.depth)⁻¹ • coordinateTrace p k 0

/-- Physical longitudinal velocity has the incompressible quarter-turn. -/
def longitudinalVelocityTrace (p : Point) (k : Frequency) : V p k →L[ℝ] PhaseVector :=
  phaseTurn.comp (longitudinalPotentialTrace p k)

def transverseVelocityTrace (p : Point) (k : Frequency) : V p k →L[ℝ] PhaseVector :=
  coordinateTrace p k 1

theorem normalVelocityTrace_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    normalVelocityTrace p k v i = trace (K ((strainCoordinates p k).symm (v i) 0)) := by
  change scalarTrace p k (scalarInclusion p k (v i)) = _
  rw [← (strainCoordinates p k).apply_symm_apply (v i), scalarInclusion_coordinates,
    scalarTrace_coordinates]
  simp only [ContinuousLinearEquiv.symm_apply_apply, FreeSurfaceHilbert.primitiveData_apply]

theorem normalVelocityTrace_inclusion (p : Point) (k : Frequency) (v : V p k) :
    normalVelocityTrace p k v = normalTrace p k (inclusion p k v) := rfl

theorem longitudinalPotentialTrace_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    longitudinalPotentialTrace p k v i =
      trace ((strainCoordinates p k).symm (v i) 0) / (waveNumber k * p.1.depth) := by
  change (waveNumber k * p.1.depth)⁻¹ * trace ((strainCoordinates p k).symm (v i) 0) = _
  ring

theorem longitudinalVelocityTrace_apply (p : Point) (k : Frequency) (v : V p k) :
    longitudinalVelocityTrace p k v = phaseTurn (longitudinalPotentialTrace p k v) := rfl

theorem transverseVelocityTrace_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    transverseVelocityTrace p k v i = trace ((strainCoordinates p k).symm (v i) 1) := rfl

theorem frequency_directionFactor (k : Frequency) :
    FreeSurfaceHorizontalRealization.directionFactor k.wavevector
      (fun i => (k.wavevector i : ℝ) / waveNumber k) = waveNumber k := by
  have κ := waveNumber_pos k
  unfold FreeSurfaceHorizontalRealization.directionFactor FreeSurfaceHorizontalRealization.angle
  field_simp [κ.ne']
  exact (waveNumber_sq k).symm

/-- The physical longitudinal top velocity has the derivative required by incompressibility. -/
theorem longitudinal_phase_derivative (p : Point) (k : Frequency) (v : V p k)
    (x : FreeSurfaceHorizontalRealization.Horizontal) :
    FreeSurfaceHorizontalRealization.slope k.wavevector (longitudinalVelocityTrace p k v)
        (fun i => (k.wavevector i : ℝ) / waveNumber k) x =
      -waveNumber k * FreeSurfaceHorizontalRealization.height k.wavevector
        (longitudinalPotentialTrace p k v) x := by
  rw [longitudinalVelocityTrace_apply, FreeSurfaceHorizontalRealization.slope_eq_height,
    frequency_directionFactor, ← phaseTurn_eq_rotate, phaseTurn_turn]
  simp [FreeSurfaceHorizontalRealization.height]

theorem longitudinalVelocity_hasDerivAt (p : Point) (k : Frequency) (v : V p k)
    (x : FreeSurfaceHorizontalRealization.Horizontal) :
    HasDerivAt (fun s : ℝ => FreeSurfaceHorizontalRealization.height k.wavevector
      (longitudinalVelocityTrace p k v)
      (x + s • (fun i => (k.wavevector i : ℝ) / waveNumber k)))
      (-waveNumber k * FreeSurfaceHorizontalRealization.height k.wavevector
        (longitudinalPotentialTrace p k v) x) 0 := by
  simpa only [longitudinal_phase_derivative] using
    FreeSurfaceHorizontalRealization.height_hasDerivAt k.wavevector
      (longitudinalVelocityTrace p k v) (fun i => (k.wavevector i : ℝ) / waveNumber k) x

/-- Exact boundary square, with α=κh after normalized-depth pullback. -/
theorem primitive_longitudinal_square (α : ℝ) (f : L2) :
    ‖f + α ^ 2 • K (K f)‖ ^ 2 + 4 * α ^ 2 * ‖K f‖ ^ 2 =
      ‖f + α ^ 2 • K (K f) - (2 * α) • K f‖ ^ 2 +
        2 * α * ((trace f) ^ 2 + α ^ 2 * (trace (K f)) ^ 2) := by
  have first : inner ℝ f (K f) = (trace f) ^ 2 / 2 := by
    nlinarith [primitive_inner_balance f f, real_inner_comm f (K f)]
  have second : inner ℝ (K (K f)) (K f) = (trace (K f)) ^ 2 / 2 := by
    nlinarith [primitive_inner_balance (K f) (K f), real_inner_comm (K f) (K (K f))]
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    inner_add_left, real_inner_smul_left]
  rw [first, second]
  ring

theorem primitive_transverse_square (α : ℝ) (f : L2) :
    ‖f‖ ^ 2 + α ^ 2 * ‖K f‖ ^ 2 =
      ‖f - α • K f‖ ^ 2 + α * (trace f) ^ 2 := by
  have first : inner ℝ f (K f) = (trace f) ^ 2 / 2 := by
    nlinarith [primitive_inner_balance f f, real_inner_comm f (K f)]
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  rw [first]
  ring

def normalLongitudinalDissipation (p : Point) (k : Frequency) (f : L2) : ℝ :=
  (4 * p.1.viscosity / p.1.depth) * ‖K f‖ ^ 2 +
    (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
      ‖f + (waveNumber k * p.1.depth) ^ 2 • K (K f)‖ ^ 2

def transverseDissipation (p : Point) (k : Frequency) (f : L2) : ℝ :=
  (p.1.viscosity / p.1.depth) * ‖f‖ ^ 2 +
    (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * ‖K f‖ ^ 2

theorem normalLongitudinal_trace_bound (p : Point) (k : Frequency) (f : L2) :
    2 * p.1.viscosity * waveNumber k *
      ((trace f / (waveNumber k * p.1.depth)) ^ 2 + (trace (K f)) ^ 2) ≤
        normalLongitudinalDissipation p k f := by
  have h := p.2.depth
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  have base : 2 * (waveNumber k * p.1.depth) *
      ((trace f) ^ 2 + (waveNumber k * p.1.depth) ^ 2 * (trace (K f)) ^ 2) ≤
      ‖f + (waveNumber k * p.1.depth) ^ 2 • K (K f)‖ ^ 2 +
        4 * (waveNumber k * p.1.depth) ^ 2 * ‖K f‖ ^ 2 := by
    rw [primitive_longitudinal_square]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have scaled := mul_le_mul_of_nonneg_left base
    (show 0 ≤ p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3) by positivity)
  unfold normalLongitudinalDissipation
  convert scaled using 1 <;> try rfl
  all_goals field_simp [h.ne', κ.ne']
  ring

theorem transverse_trace_bound (p : Point) (k : Frequency) (f : L2) :
    p.1.viscosity * waveNumber k * (trace f) ^ 2 ≤ transverseDissipation p k f := by
  have h := p.2.depth
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  have base : (waveNumber k * p.1.depth) * (trace f) ^ 2 ≤
      ‖f‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K f‖ ^ 2 := by
    rw [primitive_transverse_square]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have scaled := mul_le_mul_of_nonneg_left base
    (show 0 ≤ p.1.viscosity / p.1.depth by positivity)
  unfold transverseDissipation
  convert scaled using 1 <;> first | rfl | field_simp [h.ne']

theorem form_dissipation (p : Point) (k : Frequency) (v : V p k) :
    ‖v‖ ^ 2 = ∑ i : Fin 2,
      (normalLongitudinalDissipation p k ((strainCoordinates p k).symm (v i) 0) +
        transverseDissipation p k ((strainCoordinates p k).symm (v i) 1)) := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (strainCoordinates p k).apply_symm_apply (v i), strainCoordinates_norm,
    strainMap_norm_sq]
  simp only [normalLongitudinalDissipation, transverseDissipation,
    ContinuousLinearEquiv.symm_apply_apply]
  ring

/-- The physical normal/longitudinal sector and the transverse sector are weighted jointly. -/
theorem velocity_trace_bound (p : Point) (k : Frequency) (v : V p k) :
    2 * p.1.viscosity * waveNumber k *
        (‖normalVelocityTrace p k v‖ ^ 2 + ‖longitudinalVelocityTrace p k v‖ ^ 2) +
      p.1.viscosity * waveNumber k * ‖transverseVelocityTrace p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have first := normalLongitudinal_trace_bound p k ((strainCoordinates p k).symm (v 0) 0)
  have second := normalLongitudinal_trace_bound p k ((strainCoordinates p k).symm (v 1) 0)
  have third := transverse_trace_bound p k ((strainCoordinates p k).symm (v 0) 1)
  have fourth := transverse_trace_bound p k ((strainCoordinates p k).symm (v 1) 1)
  rw [longitudinalVelocityTrace_apply, phaseTurn_norm, form_dissipation]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    normalVelocityTrace_apply, longitudinalPotentialTrace_apply, transverseVelocityTrace_apply]
  linarith

private def traceLoad (p : Point) (k : Frequency) (B : V p k →L[ℝ] PhaseVector) :
    PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  ((ContinuousLinearMap.compL ℝ (V p k) PhaseVector ℝ).flip B).comp (innerSL ℝ)

def normalLoad (p : Point) (k : Frequency) : PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  traceLoad p k (normalVelocityTrace p k)

def longitudinalLoad (p : Point) (k : Frequency) : PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  traceLoad p k (longitudinalVelocityTrace p k)

def transverseLoad (p : Point) (k : Frequency) : PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  traceLoad p k (transverseVelocityTrace p k)

theorem normalLoad_apply (p : Point) (k : Frequency) (n : PhaseVector) (v : V p k) :
    normalLoad p k n v = inner ℝ n (normalVelocityTrace p k v) := rfl

theorem longitudinalLoad_apply (p : Point) (k : Frequency) (l : PhaseVector) (v : V p k) :
    longitudinalLoad p k l v = inner ℝ l (longitudinalVelocityTrace p k v) := rfl

theorem transverseLoad_apply (p : Point) (k : Frequency) (t : PhaseVector) (v : V p k) :
    transverseLoad p k t v = inner ℝ t (transverseVelocityTrace p k v) := rfl

/-- A scalar potential a prescribes physical horizontal shear with phases (a₁,−a₀). -/
def longitudinalPotentialLoad (p : Point) (k : Frequency) : PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  (longitudinalLoad p k).comp phaseTurn

theorem longitudinalPotentialLoad_physical (p : Point) (k : Frequency) (a : PhaseVector) :
    longitudinalPotentialLoad p k a = longitudinalLoad p k (phaseTurn a) := rfl

theorem longitudinalPotentialLoad_apply (p : Point) (k : Frequency) (a : PhaseVector) (v : V p k) :
    longitudinalPotentialLoad p k a v = inner ℝ a (longitudinalPotentialTrace p k v) := by
  rw [longitudinalPotentialLoad_physical, longitudinalLoad_apply,
    longitudinalVelocityTrace_apply, phaseTurn_inner]

def tractionLoad (p : Point) (k : Frequency) (n l t : PhaseVector) : StrongDual ℝ (V p k) :=
  normalLoad p k n + longitudinalLoad p k l + transverseLoad p k t

theorem tractionLoad_apply (p : Point) (k : Frequency) (n l t : PhaseVector) (v : V p k) :
    tractionLoad p k n l t v = inner ℝ n (normalVelocityTrace p k v) +
      inner ℝ l (longitudinalVelocityTrace p k v) + inner ℝ t (transverseVelocityTrace p k v) := rfl

private def weightedVelocity (p : Point) (k : Frequency) (v : V p k) :
    PiLp 2 (fun _ : Fin 3 => PhaseVector) :=
  WithLp.toLp 2 ![Real.sqrt (2 * p.1.viscosity * waveNumber k) • normalVelocityTrace p k v,
    Real.sqrt (2 * p.1.viscosity * waveNumber k) • longitudinalVelocityTrace p k v,
    Real.sqrt (p.1.viscosity * waveNumber k) • transverseVelocityTrace p k v]

private def weightedForce (p : Point) (k : Frequency) (n l t : PhaseVector) :
    PiLp 2 (fun _ : Fin 3 => PhaseVector) :=
  WithLp.toLp 2 ![(Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • n,
    (Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • l,
    (Real.sqrt (p.1.viscosity * waveNumber k))⁻¹ • t]

private theorem weightedVelocity_norm_sq (p : Point) (k : Frequency) (v : V p k) :
    ‖weightedVelocity p k v‖ ^ 2 =
      2 * p.1.viscosity * waveNumber k *
          (‖normalVelocityTrace p k v‖ ^ 2 + ‖longitudinalVelocityTrace p k v‖ ^ 2) +
        p.1.viscosity * waveNumber k * ‖transverseVelocityTrace p k v‖ ^ 2 := by
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  change ‖Real.sqrt (2 * p.1.viscosity * waveNumber k) • normalVelocityTrace p k v‖ ^ 2 +
    ‖Real.sqrt (2 * p.1.viscosity * waveNumber k) • longitudinalVelocityTrace p k v‖ ^ 2 +
    ‖Real.sqrt (p.1.viscosity * waveNumber k) • transverseVelocityTrace p k v‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (show 0 ≤ 2 * p.1.viscosity * waveNumber k by positivity),
    Real.sq_sqrt (show 0 ≤ p.1.viscosity * waveNumber k by positivity)]
  ring

private theorem weightedVelocity_norm_le (p : Point) (k : Frequency) (v : V p k) :
    ‖weightedVelocity p k v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weightedVelocity_norm_sq]
  exact velocity_trace_bound p k v

private theorem weightedForce_norm_sq (p : Point) (k : Frequency) (n l t : PhaseVector) :
    ‖weightedForce p k n l t‖ ^ 2 =
      (‖n‖ ^ 2 + ‖l‖ ^ 2) / (2 * p.1.viscosity * waveNumber k) +
        ‖t‖ ^ 2 / (p.1.viscosity * waveNumber k) := by
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  change ‖(Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • n‖ ^ 2 +
    ‖(Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • l‖ ^ 2 +
    ‖(Real.sqrt (p.1.viscosity * waveNumber k))⁻¹ • t‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (show 0 ≤ 2 * p.1.viscosity * waveNumber k by positivity),
    Real.sq_sqrt (show 0 ≤ p.1.viscosity * waveNumber k by positivity)]
  ring

private theorem weighted_inner (p : Point) (k : Frequency) (n l t : PhaseVector) (v : V p k) :
    inner ℝ (weightedForce p k n l t) (weightedVelocity p k v) = tractionLoad p k n l t v := by
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  have a : Real.sqrt (2 * p.1.viscosity * waveNumber k) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have b : Real.sqrt (p.1.viscosity * waveNumber k) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  rw [PiLp.inner_apply, Fin.sum_univ_three, tractionLoad_apply]
  change inner ℝ ((Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • n)
      (Real.sqrt (2 * p.1.viscosity * waveNumber k) • normalVelocityTrace p k v) +
    inner ℝ ((Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹ • l)
      (Real.sqrt (2 * p.1.viscosity * waveNumber k) • longitudinalVelocityTrace p k v) +
    inner ℝ ((Real.sqrt (p.1.viscosity * waveNumber k))⁻¹ • t)
      (Real.sqrt (p.1.viscosity * waveNumber k) • transverseVelocityTrace p k v) = _
  simp only [real_inner_smul_left, inner_smul_right]
  field_simp [a, b]

private theorem tractionLoad_norm_le (p : Point) (k : Frequency) (n l t : PhaseVector) :
    ‖tractionLoad p k n l t‖ ≤ ‖weightedForce p k n l t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [Real.norm_eq_abs, ← weighted_inner]
  have bound : |inner ℝ (weightedForce p k n l t) (weightedVelocity p k v)| ≤
      ‖weightedForce p k n l t‖ * ‖weightedVelocity p k v‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_inner_le_norm (𝕜 := ℝ) (weightedForce p k n l t) (weightedVelocity p k v)
  exact bound.trans
    (mul_le_mul_of_nonneg_left (weightedVelocity_norm_le p k v) (norm_nonneg _))

/-- Combined physical traction estimate with the genuine orthogonal-sector weights. -/
theorem tractionLoad_norm_sq_le (p : Point) (k : Frequency) (n l t : PhaseVector) :
    ‖tractionLoad p k n l t‖ ^ 2 ≤
      (‖n‖ ^ 2 + ‖l‖ ^ 2) / (2 * p.1.viscosity * waveNumber k) +
        ‖t‖ ^ 2 / (p.1.viscosity * waveNumber k) := by
  have bound := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (tractionLoad_norm_le p k n l t)
  simpa only [weightedForce_norm_sq] using bound

theorem normalLongitudinalLoad_norm_sq_le (p : Point) (k : Frequency) (n l : PhaseVector) :
    ‖normalLoad p k n + longitudinalLoad p k l‖ ^ 2 ≤
      (‖n‖ ^ 2 + ‖l‖ ^ 2) / (2 * p.1.viscosity * waveNumber k) := by
  simpa [tractionLoad] using tractionLoad_norm_sq_le p k n l 0

theorem normalLoad_norm_sq_le (p : Point) (k : Frequency) (n : PhaseVector) :
    ‖normalLoad p k n‖ ^ 2 ≤ ‖n‖ ^ 2 / (2 * p.1.viscosity * waveNumber k) := by
  simpa [tractionLoad] using tractionLoad_norm_sq_le p k n 0 0

theorem longitudinalLoad_norm_sq_le (p : Point) (k : Frequency) (l : PhaseVector) :
    ‖longitudinalLoad p k l‖ ^ 2 ≤ ‖l‖ ^ 2 / (2 * p.1.viscosity * waveNumber k) := by
  simpa [tractionLoad] using tractionLoad_norm_sq_le p k 0 l 0

theorem transverseLoad_norm_sq_le (p : Point) (k : Frequency) (t : PhaseVector) :
    ‖transverseLoad p k t‖ ^ 2 ≤ ‖t‖ ^ 2 / (p.1.viscosity * waveNumber k) := by
  simpa [tractionLoad] using tractionLoad_norm_sq_le p k 0 0 t

theorem longitudinalPotentialLoad_norm_sq_le (p : Point) (k : Frequency) (a : PhaseVector) :
    ‖longitudinalPotentialLoad p k a‖ ^ 2 ≤ ‖a‖ ^ 2 / (2 * p.1.viscosity * waveNumber k) := by
  simpa only [longitudinalPotentialLoad_physical, phaseTurn_norm] using
    longitudinalLoad_norm_sq_le p k (phaseTurn a)

def normalKineticInsert (p : Point) (k : Frequency) : PhaseVector →L[ℝ] H p k :=
  (normalTrace p k).adjoint

theorem normalLoad_kinetic_apply (p : Point) (k : Frequency) (n : PhaseVector) (v : V p k) :
    normalLoad p k n v = inner ℝ (normalKineticInsert p k n) (inclusion p k v) := by
  rw [normalLoad_apply, normalVelocityTrace_inclusion]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

def momentumLoad (p : Point) (k : Frequency) (n l t : PhaseVector) : StrongDual ℝ (W p k) :=
  momentumInsert p k (tractionLoad p k n l t)

theorem momentumLoad_apply (p : Point) (k : Frequency) (n l t : PhaseVector) (w : W p k) :
    momentumLoad p k n l t w =
      inner ℝ n (normalVelocityTrace p k (formVelocity p k w)) +
      inner ℝ l (longitudinalVelocityTrace p k (formVelocity p k w)) +
      inner ℝ t (transverseVelocityTrace p k (formVelocity p k w)) := rfl

theorem momentumLoad_norm_sq_le (p : Point) (k : Frequency) (n l t : PhaseVector) :
    ‖momentumLoad p k n l t‖ ^ 2 ≤
      (‖n‖ ^ 2 + ‖l‖ ^ 2) / (2 * p.1.viscosity * waveNumber k) +
        ‖t‖ ^ 2 / (p.1.viscosity * waveNumber k) := by
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    (momentumInsert_norm_le p k (tractionLoad p k n l t))).trans
      (tractionLoad_norm_sq_le p k n l t)

end
end Navier.Semantics.FreeSurfaceModeTraction
