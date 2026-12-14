import Navier.Semantics.FreeSurfaceResidualCoercivity
import Navier.Semantics.FreeSurfaceRiesz
import Navier.Semantics.FreeSurfaceModeFamily

/-! Checked completion in the full physical Hilbert dual.

The auxiliary is arbitrary. Its quality changes the enclosed defect, never the
validity of the result. A defect-action identity is required on every test in
the complete form space; retained rows alone do not establish that identity.
-/

namespace Navier.Semantics.FreeSurfaceResidualCompletion

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceResidualCoercivity
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def lowerWitness (R : StrongDual ℝ V) (y : V) : ℝ := 2 * R y - ‖y‖ ^ 2

/-- Riesz representation is supplied by completeness, not by a numerical inverse oracle. -/
theorem completion_identity (R : StrongDual ℝ V) (y : V) :
    ‖R‖ ^ 2 = lowerWitness R y + ‖R - innerSL ℝ y‖ ^ 2 := by
  let represented : V := (InnerProductSpace.toDual ℝ V).symm R
  have action : ∀ v, inner ℝ represented v = R v := by
    intro v
    exact InnerProductSpace.toDual_symm_apply
  have representedNorm : ‖represented‖ = ‖R‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map R
  have self : R represented = ‖R‖ ^ 2 := by
    rw [← action represented, real_inner_self_eq_norm_sq, representedNorm]
  have identity := FreeSurfaceRiesz.explicit_representer_residual_sq R represented y action
  rw [self, real_inner_self_eq_norm_sq] at identity
  unfold lowerWitness
  linarith

theorem completion_lower (R : StrongDual ℝ V) (y : V) :
    max 0 (lowerWitness R y) ≤ ‖R‖ ^ 2 := by
  apply max_le (sq_nonneg _)
  have identity := completion_identity R y
  nlinarith [sq_nonneg ‖R - innerSL ℝ y‖]

section CurvatureDefect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [CompleteSpace V] in
/-- Coercivity bounds the entire defect functional, including the unretained complement. -/
theorem curvature_defect_norm_sq (R : StrongDual ℝ V) (y : V)
    (coordinates : V →L[ℝ] E) (delta : E) (scale : ℝ) (positive : 0 < scale)
    (coercive : ∀ v, scale * ‖coordinates v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (defect : ∀ v, (R - innerSL ℝ y) v = inner ℝ delta (coordinates v)) :
    ‖R - innerSL ℝ y‖ ^ 2 ≤ ‖delta‖ ^ 2 / scale := by
  have root : 0 < Real.sqrt scale := Real.sqrt_pos.2 positive
  have normBound : ‖R - innerSL ℝ y‖ ≤ ‖delta‖ / Real.sqrt scale := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have coordinateBound : ‖coordinates v‖ ≤ ‖v‖ / Real.sqrt scale := by
      apply (le_div_iff₀ root).2
      apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) root.le) (norm_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt positive.le, mul_comm] using coercive v
    rw [defect]
    calc
      ‖inner ℝ delta (coordinates v)‖ ≤ ‖delta‖ * ‖coordinates v‖ := norm_inner_le_norm _ _
      _ ≤ ‖delta‖ * (‖v‖ / Real.sqrt scale) :=
        mul_le_mul_of_nonneg_left coordinateBound (norm_nonneg _)
      _ = (‖delta‖ / Real.sqrt scale) * ‖v‖ := by ring
  have square := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖delta‖ / Real.sqrt scale)).mpr normBound
  simpa only [div_pow, Real.sq_sqrt positive.le] using square

theorem completion_upper (R : StrongDual ℝ V) (y : V)
    (coordinates : V →L[ℝ] E) (delta : E) (scale : ℝ) (positive : 0 < scale)
    (coercive : ∀ v, scale * ‖coordinates v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (defect : ∀ v, (R - innerSL ℝ y) v = inner ℝ delta (coordinates v)) :
    ‖R‖ ^ 2 ≤ lowerWitness R y + ‖delta‖ ^ 2 / scale := by
  rw [completion_identity R y]
  exact add_le_add (le_refl _) (curvature_defect_norm_sq R y coordinates delta scale positive coercive defect)

theorem completion_bounds (R : StrongDual ℝ V) (y : V)
    (coordinates : V →L[ℝ] E) (delta : E) (scale : ℝ) (positive : 0 < scale)
    (coercive : ∀ v, scale * ‖coordinates v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (defect : ∀ v, (R - innerSL ℝ y) v = inner ℝ delta (coordinates v)) :
    max 0 (lowerWitness R y) ≤ ‖R‖ ^ 2 ∧
      ‖R‖ ^ 2 ≤ lowerWitness R y + ‖delta‖ ^ 2 / scale :=
  ⟨completion_lower R y, completion_upper R y coordinates delta scale positive coercive defect⟩

end CurvatureDefect
end Hilbert

section PhysicalMode
open FreeSurfaceModeFamily

def physicalScale (p : Point) (k : Frequency) : ℝ :=
  p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)

def modeDepth (p : Point) (k : Frequency) : ℝ := waveNumber k * p.1.depth

def scalarCurvature (p : Point) (k : Frequency) : ScalarV p k →L[ℝ] L2 :=
  (PiLp.proj 2 (fun _ : Fin 2 => L2) 0).comp
    (strainCoordinates p k).symm.toContinuousLinearMap

def scalarAuxiliary (p : Point) (k : Frequency) (y : L2) : ScalarV p k :=
  strainCoordinates p k (WithLp.toLp 2 ![y, 0])

def scalarResidual (p : Point) (k : Frequency) (g : L2) : StrongDual ℝ (ScalarV p k) :=
  (innerSL ℝ g).comp (scalarCurvature p k)

theorem physicalScale_positive (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity) : 0 < physicalScale p k := by
  have frequency := waveNumber_pos k
  unfold physicalScale
  positivity

theorem scalarCurvature_coordinates (p : Point) (k : Frequency) (d : Data) :
    scalarCurvature p k (strainCoordinates p k d) = d 0 := by
  change ((strainCoordinates p k).symm (strainCoordinates p k d)) 0 = d 0
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem scalarCurvature_auxiliary (p : Point) (k : Frequency) (y : L2) :
    scalarCurvature p k (scalarAuxiliary p k y) = y := by
  rw [scalarAuxiliary, scalarCurvature_coordinates]
  rfl

theorem scalarAuxiliary_pairing (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (y : L2) (v : ScalarV p k) :
    inner ℝ (scalarAuxiliary p k y) v =
      physicalScale p k * curvatureForm (modeDepth p k) y (scalarCurvature p k v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarCurvature_coordinates]
  change inner ℝ (strainMap p k (WithLp.toLp 2 ![y, 0])) (strainMap p k d) = _
  rw [strainMap_inner]
  change (4 * p.1.viscosity / p.1.depth) * inner ℝ (K y) (K (d 0)) +
    (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
      inner ℝ (y + (waveNumber k * p.1.depth) ^ 2 • K (K y))
        (d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))) +
    (p.1.viscosity / p.1.depth) * inner ℝ (0 : L2) (d 1) +
    (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * inner ℝ (K 0) (K (d 1)) = _
  simp only [map_zero, inner_zero_left, mul_zero, add_zero,
    physicalScale, modeDepth, curvatureForm, curvatureMap_apply]
  field_simp [depth.ne', waveNumber_ne_zero k]
  ring

theorem scalarAuxiliary_norm_sq (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (y : L2) :
    ‖scalarAuxiliary p k y‖ ^ 2 = physicalScale p k * curvatureEnergy (modeDepth p k) y := by
  rw [← real_inner_self_eq_norm_sq, scalarAuxiliary_pairing p k depth,
    scalarCurvature_auxiliary, curvatureForm_self]

theorem scalarCurvature_coercive (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity) (v : ScalarV p k) :
    (physicalScale p k * lower) * ‖scalarCurvature p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarCurvature_coordinates, strainCoordinates_norm, strainMap_norm_sq]
  have hQ : 0 ≤ modeDepth p k := (mul_pos (waveNumber_pos k) depth).le
  have bound := mul_le_mul_of_nonneg_left (curvature_coercive hQ (d 0))
    (physicalScale_positive p k depth viscosity).le
  have scaled : physicalScale p k * curvatureEnergy (modeDepth p k) (d 0) =
      (4 * p.1.viscosity / p.1.depth) * ‖K (d 0)‖ ^ 2 +
        (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
          ‖d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))‖ ^ 2 := by
    unfold physicalScale curvatureEnergy modeDepth
    field_simp [depth.ne', waveNumber_ne_zero k]
    ring
  rw [scaled] at bound
  have frequency := waveNumber_pos k
  have transverse : 0 ≤ (p.1.viscosity / p.1.depth) * ‖d 1‖ ^ 2 +
      (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * ‖K (d 1)‖ ^ 2 := by positivity
  nlinarith

theorem scalar_defect_action (p : Point) (k : Frequency) (depth : 0 < p.1.depth)
    (g y : L2) (v : ScalarV p k) :
    (scalarResidual p k g - innerSL ℝ (scalarAuxiliary p k y)) v =
      inner ℝ (g - physicalScale p k • curvatureOperator (modeDepth p k) y)
        (scalarCurvature p k v) := by
  change inner ℝ g (scalarCurvature p k v) - inner ℝ (scalarAuxiliary p k y) v = _
  rw [scalarAuxiliary_pairing p k depth, inner_sub_left, real_inner_smul_left,
    curvatureOperator_pairing]

theorem scalar_completion_bounds (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity) (g y : L2) :
    max 0 (2 * inner ℝ g y - physicalScale p k * curvatureEnergy (modeDepth p k) y) ≤
      ‖scalarResidual p k g‖ ^ 2 ∧
    ‖scalarResidual p k g‖ ^ 2 ≤
      2 * inner ℝ g y - physicalScale p k * curvatureEnergy (modeDepth p k) y +
        ‖g - physicalScale p k • curvatureOperator (modeDepth p k) y‖ ^ 2 /
          (physicalScale p k * lower) := by
  have bound := completion_bounds (scalarResidual p k g) (scalarAuxiliary p k y)
    (scalarCurvature p k) (g - physicalScale p k • curvatureOperator (modeDepth p k) y)
    (physicalScale p k * lower)
    (mul_pos (physicalScale_positive p k depth viscosity) lower_positive)
    (scalarCurvature_coercive p k depth viscosity) (scalar_defect_action p k depth g y)
  have evaluated : scalarResidual p k g (scalarAuxiliary p k y) = inner ℝ g y := by
    change inner ℝ g (scalarCurvature p k (scalarAuxiliary p k y)) = _
    rw [scalarCurvature_auxiliary]
  simpa only [lowerWitness, evaluated, scalarAuxiliary_norm_sq p k depth] using bound

abbrev PhaseCurvature := PiLp 2 (fun _ : Fin 2 => L2)

def phaseCurvature (p : Point) (k : Frequency) : V p k →L[ℝ] PhaseCurvature :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (scalarCurvature p k).comp
      (PiLp.proj 2 (fun _ : Fin 2 => ScalarV p k) i)))

def phaseAuxiliary (p : Point) (k : Frequency) (y : PhaseCurvature) : V p k :=
  WithLp.toLp 2 (fun i => scalarAuxiliary p k (y i))

def phaseOperator (Q : ℝ) (y : PhaseCurvature) : PhaseCurvature :=
  WithLp.toLp 2 (fun i => curvatureOperator Q (y i))

def phaseEnergy (Q : ℝ) (y : PhaseCurvature) : ℝ := ∑ i, curvatureEnergy Q (y i)

def phaseResidual (p : Point) (k : Frequency) (g : PhaseCurvature) : StrongDual ℝ (V p k) :=
  (innerSL ℝ g).comp (phaseCurvature p k)

theorem phaseCurvature_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    phaseCurvature p k v i = scalarCurvature p k (v i) := rfl

theorem phaseCurvature_auxiliary (p : Point) (k : Frequency) (y : PhaseCurvature) :
    phaseCurvature p k (phaseAuxiliary p k y) = y := by
  apply PiLp.ext
  intro i
  exact scalarCurvature_auxiliary p k (y i)

theorem phaseAuxiliary_pairing (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (y : PhaseCurvature) (v : V p k) :
    inner ℝ (phaseAuxiliary p k y) v =
      physicalScale p k * inner ℝ (phaseOperator (modeDepth p k) y) (phaseCurvature p k v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (scalarAuxiliary_pairing p k depth (y i) (v i)).trans
    (congrArg (fun z => physicalScale p k * z) (curvatureOperator_pairing _ _ _).symm)

theorem phaseAuxiliary_norm_sq (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (y : PhaseCurvature) :
    ‖phaseAuxiliary p k y‖ ^ 2 = physicalScale p k * phaseEnergy (modeDepth p k) y := by
  rw [PiLp.norm_sq_eq_of_L2, phaseEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact scalarAuxiliary_norm_sq p k depth (y i)

theorem phaseCurvature_coercive (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity) (v : V p k) :
    (physicalScale p k * lower) * ‖phaseCurvature p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact scalarCurvature_coercive p k depth viscosity (v i)

theorem phase_defect_action (p : Point) (k : Frequency) (depth : 0 < p.1.depth)
    (g y : PhaseCurvature) (v : V p k) :
    (phaseResidual p k g - innerSL ℝ (phaseAuxiliary p k y)) v =
      inner ℝ (g - physicalScale p k • phaseOperator (modeDepth p k) y)
        (phaseCurvature p k v) := by
  change inner ℝ g (phaseCurvature p k v) - inner ℝ (phaseAuxiliary p k y) v = _
  rw [phaseAuxiliary_pairing p k depth, inner_sub_left, real_inner_smul_left]

/-- Both physical phases, the transverse test sector, and all vertical tests are present. -/
theorem phase_completion_bounds (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity) (g y : PhaseCurvature) :
    max 0 (2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y) ≤
      ‖phaseResidual p k g‖ ^ 2 ∧
    ‖phaseResidual p k g‖ ^ 2 ≤
      2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y +
        ‖g - physicalScale p k • phaseOperator (modeDepth p k) y‖ ^ 2 /
          (physicalScale p k * lower) := by
  have bound := completion_bounds (phaseResidual p k g) (phaseAuxiliary p k y)
    (phaseCurvature p k) (g - physicalScale p k • phaseOperator (modeDepth p k) y)
    (physicalScale p k * lower)
    (mul_pos (physicalScale_positive p k depth viscosity) lower_positive)
    (phaseCurvature_coercive p k depth viscosity) (phase_defect_action p k depth g y)
  have evaluated : phaseResidual p k g (phaseAuxiliary p k y) = inner ℝ g y := by
    change inner ℝ g (phaseCurvature p k (phaseAuxiliary p k y)) = _
    rw [phaseCurvature_auxiliary]
  simpa only [lowerWitness, evaluated, phaseAuxiliary_norm_sq p k depth] using bound

/-- This is the all-test obligation for a concrete source's combined density.
Polynomial coefficient agreement on retained tests does not supply it. -/
def RepresentsPhaseResidual (p : Point) (k : Frequency)
    (R : StrongDual ℝ (V p k)) (g : PhaseCurvature) : Prop :=
  ∀ v, R v = inner ℝ g (phaseCurvature p k v)

theorem phase_completion_of_action (p : Point) (k : Frequency)
    (depth : 0 < p.1.depth) (viscosity : 0 < p.1.viscosity)
    (R : StrongDual ℝ (V p k)) (g y : PhaseCurvature)
    (represented : RepresentsPhaseResidual p k R g) :
    max 0 (2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y) ≤ ‖R‖ ^ 2 ∧
    ‖R‖ ^ 2 ≤ 2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y +
        ‖g - physicalScale p k • phaseOperator (modeDepth p k) y‖ ^ 2 /
          (physicalScale p k * lower) := by
  have same : R = phaseResidual p k g := by
    ext v
    exact represented v
  rw [same]
  exact phase_completion_bounds p k depth viscosity g y

end PhysicalMode

end
end Navier.Semantics.FreeSurfaceResidualCompletion
