import Navier.Semantics.FreeSurfaceStateSpace

/-! Concrete nonzero modal carriers. The two phases are joint real coordinates;
this module does not assert a spatial Fourier realization. -/

namespace Navier.Semantics.FreeSurfaceModeFamily

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical
open FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev Point := FreeSurfacePhysical.PositivePoint
abbrev Data := FreeSurfaceHilbert.Data

/-- Zero frequency has a separate mean-shear model and cannot enter these maps. -/
structure Frequency where
  wavevector : Fin 2 → ℤ
  nonzero : wavevector ≠ 0

def waveSquare (k : Frequency) : ℝ :=
  (k.wavevector 0 : ℝ) ^ 2 + (k.wavevector 1 : ℝ) ^ 2

theorem waveSquare_pos (k : Frequency) : 0 < waveSquare k := by
  have coordinate : k.wavevector 0 ≠ 0 ∨ k.wavevector 1 ≠ 0 := by
    by_contra both
    push Not at both
    apply k.nonzero
    funext i
    fin_cases i <;> simp [both.1, both.2]
  rcases coordinate with first | second
  · have nonzero : (k.wavevector 0 : ℝ) ≠ 0 := by exact_mod_cast first
    have positive := sq_pos_of_ne_zero nonzero
    dsimp [waveSquare]
    nlinarith [sq_nonneg (k.wavevector 1 : ℝ)]
  · have nonzero : (k.wavevector 1 : ℝ) ≠ 0 := by exact_mod_cast second
    have positive := sq_pos_of_ne_zero nonzero
    dsimp [waveSquare]
    nlinarith [sq_nonneg (k.wavevector 0 : ℝ)]

def waveNumber (k : Frequency) : ℝ := Real.sqrt (waveSquare k)

theorem waveNumber_pos (k : Frequency) : 0 < waveNumber k :=
  Real.sqrt_pos.2 (waveSquare_pos k)

theorem waveNumber_sq (k : Frequency) : waveNumber k ^ 2 = waveSquare k :=
  Real.sq_sqrt (waveSquare_pos k).le

theorem waveNumber_ne_zero (k : Frequency) : waveNumber k ≠ 0 := (waveNumber_pos k).ne'

/-- This is the restoring weight, not the wave magnitude or a changed source parameter. -/
def restoringWeight (p : Point) (k : Frequency) : ℝ :=
  p.1.density * p.1.gravity + p.1.surfaceTension * waveNumber k ^ 2

theorem restoringWeight_pos (p : Point) (k : Frequency) : 0 < restoringWeight p k := by
  have density := p.2.density
  have gravity := p.2.gravity
  have tension := p.2.surfaceTension
  dsimp [restoringWeight]
  positivity

theorem restoringWeight_unit (p : Point) (k : Frequency) (unit : waveNumber k = 1) :
    restoringWeight p k = FreeSurfacePhysical.kappa p.1 := by
  simp only [restoringWeight, unit, one_pow, mul_one, FreeSurfacePhysical.kappa]

private def bundle {n : ℕ} (f : Fin n → Data →L[ℝ] L2) :
    Data →L[ℝ] PiLp 2 (fun _ : Fin n => L2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

private def coord (i : Fin 2) : Data →L[ℝ] L2 := PiLp.proj 2 (fun _ : Fin 2 => L2) i

def massMap (p : Point) (k : Frequency) : Data →L[ℝ] PiLp 2 (fun _ : Fin 3 => L2) :=
  bundle ![Real.sqrt (p.1.density * p.1.depth) • K.comp (coord 0),
    Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • coord 0,
    Real.sqrt (p.1.density * p.1.depth) • coord 1]

def strainMap (p : Point) (k : Frequency) : Data →L[ℝ] PiLp 2 (fun _ : Fin 4 => L2) :=
  bundle ![Real.sqrt (4 * p.1.viscosity / p.1.depth) • K.comp (coord 0),
    Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) •
      (coord 0 + (waveNumber k * p.1.depth) ^ 2 • K.comp (K.comp (coord 0))),
    Real.sqrt (p.1.viscosity / p.1.depth) • coord 1,
    Real.sqrt (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) • K.comp (coord 1)]

private theorem inner_weight (w : ℝ) (positive : 0 ≤ w) (a b : L2) :
    inner ℝ (Real.sqrt w • a) (Real.sqrt w • b) = w * inner ℝ a b := by
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = Real.sqrt w ^ 2 * inner ℝ a b := by ring
    _ = _ := by rw [Real.sq_sqrt positive]

theorem massMap_inner (p : Point) (k : Frequency) (a b : Data) :
    inner ℝ (massMap p k a) (massMap p k b) =
      (p.1.density * p.1.depth) * inner ℝ (K (a 0)) (K (b 0)) +
        (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * inner ℝ (a 0) (b 0) +
        (p.1.density * p.1.depth) * inner ℝ (a 1) (b 1) := by
  have h := p.2.depth
  have r := p.2.density
  have q := waveNumber_pos k
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change inner ℝ (Real.sqrt (p.1.density * p.1.depth) • K (a 0))
      (Real.sqrt (p.1.density * p.1.depth) • K (b 0)) +
    inner ℝ (Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • a 0)
      (Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • b 0) +
    inner ℝ (Real.sqrt (p.1.density * p.1.depth) • a 1)
      (Real.sqrt (p.1.density * p.1.depth) • b 1) = _
  rw [inner_weight _ (by positivity), inner_weight _ (by positivity),
    inner_weight _ (by positivity)]

theorem strainMap_inner (p : Point) (k : Frequency) (a b : Data) :
    inner ℝ (strainMap p k a) (strainMap p k b) =
      (4 * p.1.viscosity / p.1.depth) * inner ℝ (K (a 0)) (K (b 0)) +
        (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
          inner ℝ (a 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (a 0)))
            (b 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (b 0))) +
        (p.1.viscosity / p.1.depth) * inner ℝ (a 1) (b 1) +
        (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * inner ℝ (K (a 1)) (K (b 1)) := by
  have h := p.2.depth
  have m := p.2.viscosity
  have q := waveNumber_pos k
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  change inner ℝ (Real.sqrt (4 * p.1.viscosity / p.1.depth) • K (a 0))
      (Real.sqrt (4 * p.1.viscosity / p.1.depth) • K (b 0)) +
    inner ℝ (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) •
      (a 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (a 0))))
      (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) •
      (b 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (b 0)))) +
    inner ℝ (Real.sqrt (p.1.viscosity / p.1.depth) • a 1)
      (Real.sqrt (p.1.viscosity / p.1.depth) • b 1) +
    inner ℝ (Real.sqrt (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) • K (a 1))
      (Real.sqrt (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) • K (b 1)) = _
  rw [inner_weight _ (by positivity), inner_weight _ (by positivity),
    inner_weight _ (by positivity), inner_weight _ (by positivity)]

theorem massMap_norm_sq (p : Point) (k : Frequency) (d : Data) :
    ‖massMap p k d‖ ^ 2 = (p.1.density * p.1.depth) * ‖K (d 0)‖ ^ 2 +
      (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖d 0‖ ^ 2 +
      (p.1.density * p.1.depth) * ‖d 1‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using massMap_inner p k d d

theorem strainMap_norm_sq (p : Point) (k : Frequency) (d : Data) :
    ‖strainMap p k d‖ ^ 2 = (4 * p.1.viscosity / p.1.depth) * ‖K (d 0)‖ ^ 2 +
      (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
        ‖d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))‖ ^ 2 +
      (p.1.viscosity / p.1.depth) * ‖d 1‖ ^ 2 +
      (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * ‖K (d 1)‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using strainMap_inner p k d d

private theorem data_norm_le (d : Data) : ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := by
  have square : ‖d‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg d, norm_nonneg (d 0), norm_nonneg (d 1),
    mul_nonneg (norm_nonneg (d 0)) (norm_nonneg (d 1))]

private theorem scaled_coordinate_bound {n : ℕ} (v : PiLp 2 (fun _ : Fin n => L2))
    (i : Fin n) (c : ℝ) (positive : 0 < c) (x : L2) (coordinate : v i = c • x) :
    ‖x‖ ≤ c⁻¹ * ‖v‖ := by
  have bound := PiLp.norm_apply_le v i
  rw [coordinate, norm_smul, Real.norm_eq_abs, abs_of_pos positive] at bound
  have division : ‖x‖ ≤ ‖v‖ / c := (le_div_iff₀ positive).2 (by simpa [mul_comm] using bound)
  simpa only [div_eq_mul_inv, mul_comm] using division

/-- A deliberately frequency-dependent inverse bound, used only for closed ranges. -/
def massLower (p : Point) (k : Frequency) : ℝ :=
  (Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)))⁻¹ +
    (Real.sqrt (p.1.density * p.1.depth))⁻¹

theorem massLower_pos (p : Point) (k : Frequency) : 0 < massLower p k := by
  have := p.2.depth
  have := p.2.density
  have := waveNumber_pos k
  dsimp [massLower]
  positivity

theorem massMap_lower (p : Point) (k : Frequency) (d : Data) :
    ‖d‖ ≤ massLower p k * ‖massMap p k d‖ := by
  have h := p.2.depth
  have r := p.2.density
  have q := waveNumber_pos k
  have first := scaled_coordinate_bound (massMap p k d) 1
    (Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)))
    (by positivity) (d 0) rfl
  have second := scaled_coordinate_bound (massMap p k d) 2
    (Real.sqrt (p.1.density * p.1.depth)) (by positivity) (d 1) rfl
  calc
    ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := data_norm_le d
    _ ≤ _ + _ := add_le_add first second
    _ = _ := by dsimp [massLower]; ring

def strainLower (p : Point) (k : Frequency) : ℝ :=
  (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)))⁻¹ +
    (waveNumber k * p.1.depth) ^ 2 * (Real.sqrt (4 * p.1.viscosity / p.1.depth))⁻¹ +
    (Real.sqrt (p.1.viscosity / p.1.depth))⁻¹

theorem strainLower_pos (p : Point) (k : Frequency) : 0 < strainLower p k := by
  have := p.2.depth
  have := p.2.viscosity
  have := waveNumber_pos k
  dsimp [strainLower]
  positivity

theorem strainMap_lower (p : Point) (k : Frequency) (d : Data) :
    ‖d‖ ≤ strainLower p k * ‖strainMap p k d‖ := by
  have h := p.2.depth
  have m := p.2.viscosity
  have q := waveNumber_pos k
  have slope := scaled_coordinate_bound (strainMap p k d) 0
    (Real.sqrt (4 * p.1.viscosity / p.1.depth)) (by positivity) (K (d 0)) rfl
  have second := scaled_coordinate_bound (strainMap p k d) 1
    (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)))
    (by positivity) (d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))) rfl
  have transverse := scaled_coordinate_bound (strainMap p k d) 2
    (Real.sqrt (p.1.viscosity / p.1.depth)) (by positivity) (d 1) rfl
  have primitive : ‖K (K (d 0))‖ ≤ ‖K (d 0)‖ := by
    have square := K_norm_sq (K (d 0))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖K (d 0)‖])
  have triangle : ‖d 0‖ ≤ ‖d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))‖ +
      (waveNumber k * p.1.depth) ^ 2 * ‖K (K (d 0))‖ := by
    have bound := norm_sub_le (d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0)))
      ((waveNumber k * p.1.depth) ^ 2 • K (K (d 0)))
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (waveNumber k * p.1.depth))] using bound
  have longitudinal : ‖d 0‖ ≤
      (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)))⁻¹ * ‖strainMap p k d‖ +
      (waveNumber k * p.1.depth) ^ 2 *
        ((Real.sqrt (4 * p.1.viscosity / p.1.depth))⁻¹ * ‖strainMap p k d‖) := by
    exact triangle.trans (add_le_add second
      (mul_le_mul_of_nonneg_left (primitive.trans slope) (sq_nonneg _)))
  calc
    ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := data_norm_le d
    _ ≤ _ + _ := add_le_add longitudinal transverse
    _ = _ := by dsimp [strainLower]; ring

theorem massMap_antilipschitz (p : Point) (k : Frequency) :
    AntilipschitzWith ⟨massLower p k, (massLower_pos p k).le⟩ (massMap p k) :=
  (massMap p k).antilipschitz_of_bound (massMap_lower p k)

theorem strainMap_antilipschitz (p : Point) (k : Frequency) :
    AntilipschitzWith ⟨strainLower p k, (strainLower_pos p k).le⟩ (strainMap p k) :=
  (strainMap p k).antilipschitz_of_bound (strainMap_lower p k)

def ScalarH (p : Point) (k : Frequency) := (massMap p k).range
def ScalarV (p : Point) (k : Frequency) := (strainMap p k).range

instance (p : Point) (k : Frequency) : NormedAddCommGroup (ScalarH p k) :=
  inferInstanceAs (NormedAddCommGroup (massMap p k).range)
instance (p : Point) (k : Frequency) : InnerProductSpace ℝ (ScalarH p k) :=
  inferInstanceAs (InnerProductSpace ℝ (massMap p k).range)
instance (p : Point) (k : Frequency) : CompleteSpace (ScalarH p k) :=
  (massMap_antilipschitz p k).completeSpace_range_clm
instance (p : Point) (k : Frequency) : NormedAddCommGroup (ScalarV p k) :=
  inferInstanceAs (NormedAddCommGroup (strainMap p k).range)
instance (p : Point) (k : Frequency) : InnerProductSpace ℝ (ScalarV p k) :=
  inferInstanceAs (InnerProductSpace ℝ (strainMap p k).range)
instance (p : Point) (k : Frequency) : CompleteSpace (ScalarV p k) :=
  (strainMap_antilipschitz p k).completeSpace_range_clm

def massCoordinates (p : Point) (k : Frequency) : Data ≃L[ℝ] ScalarH p k :=
  (massMap p k).equivRange (massMap_antilipschitz p k).injective
    ((massMap_antilipschitz p k).isClosed_range (massMap p k).uniformContinuous)

def strainCoordinates (p : Point) (k : Frequency) : Data ≃L[ℝ] ScalarV p k :=
  (strainMap p k).equivRange (strainMap_antilipschitz p k).injective
    ((strainMap_antilipschitz p k).isClosed_range (strainMap p k).uniformContinuous)

theorem massCoordinates_norm (p : Point) (k : Frequency) (d : Data) :
    ‖massCoordinates p k d‖ = ‖massMap p k d‖ := rfl
theorem strainCoordinates_norm (p : Point) (k : Frequency) (d : Data) :
    ‖strainCoordinates p k d‖ = ‖strainMap p k d‖ := rfl

abbrev H (p : Point) (k : Frequency) := PiLp 2 (fun _ : Fin 2 => ScalarH p k)
abbrev V (p : Point) (k : Frequency) := PiLp 2 (fun _ : Fin 2 => ScalarV p k)

theorem H_complete (p : Point) (k : Frequency) : CompleteSpace (H p k) := inferInstance
theorem V_complete (p : Point) (k : Frequency) : CompleteSpace (V p k) := inferInstance

private def mapPhases {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin 2 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp (PiLp.proj 2 (fun _ : Fin 2 => E) i))

private theorem mapPhases_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (dense : DenseRange f) :
    DenseRange (mapPhases f) := by
  let domain := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)
  let codomain := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)
  have pointwise : DenseRange (Pi.map (fun _ : Fin 2 => f)) := DenseRange.piMap (fun _ => dense)
  have before := pointwise.comp domain.surjective.denseRange (Continuous.piMap fun _ => f.continuous)
  exact codomain.symm.surjective.denseRange.comp before codomain.symm.continuous

def scalarInclusion (p : Point) (k : Frequency) : ScalarV p k →L[ℝ] ScalarH p k :=
  (massCoordinates p k).toContinuousLinearMap.comp
    (FreeSurfaceHilbert.primitiveData.comp (strainCoordinates p k).symm.toContinuousLinearMap)

theorem scalarInclusion_coordinates (p : Point) (k : Frequency) (d : Data) :
    scalarInclusion p k (strainCoordinates p k d) =
      massCoordinates p k (FreeSurfaceHilbert.primitiveData d) := by
  simp only [scalarInclusion, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarInclusion_injective (p : Point) (k : Frequency) :
    Function.Injective (scalarInclusion p k) :=
  (massCoordinates p k).injective.comp
    (FreeSurfaceHilbert.primitiveData_injective.comp (strainCoordinates p k).symm.injective)

theorem scalarInclusion_dense (p : Point) (k : Frequency) : DenseRange (scalarInclusion p k) :=
  (massCoordinates p k).surjective.denseRange.comp
    (FreeSurfaceHilbert.primitiveData_dense.comp (strainCoordinates p k).symm.surjective.denseRange
      FreeSurfaceHilbert.primitiveData.continuous) (massCoordinates p k).continuous

def inclusion (p : Point) (k : Frequency) : V p k →L[ℝ] H p k := mapPhases (scalarInclusion p k)

theorem inclusion_injective (p : Point) (k : Frequency) : Function.Injective (inclusion p k) := by
  intro a b same
  apply PiLp.ext
  intro i
  exact scalarInclusion_injective p k (congrArg (fun v : H p k => v i) same)

theorem inclusion_dense (p : Point) (k : Frequency) : DenseRange (inclusion p k) :=
  mapPhases_dense (scalarInclusion p k) (scalarInclusion_dense p k)

def scalarTrace (p : Point) (k : Frequency) : ScalarH p k →L[ℝ] ℝ :=
  trace.comp ((coord 0).comp (massCoordinates p k).symm.toContinuousLinearMap)

theorem scalarTrace_coordinates (p : Point) (k : Frequency) (d : Data) :
    scalarTrace p k (massCoordinates p k d) = trace (d 0) := by
  simp only [scalarTrace, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

def normalTrace (p : Point) (k : Frequency) : H p k →L[ℝ] PhaseVector := mapPhases (scalarTrace p k)

def energyData (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) : H p k :=
  WithLp.toLp 2 (fun i => massCoordinates p k (WithLp.toLp 2 ![d i, transverse i]))

theorem energyData_coordinates (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) (i : Fin 2) :
    (massCoordinates p k).symm (energyData p k d transverse i) = WithLp.toLp 2 ![d i, transverse i] :=
  (massCoordinates p k).symm_apply_apply _

theorem normalTrace_energyData (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) (i : Fin 2) :
    normalTrace p k (energyData p k d transverse) i = trace (d i) := by
  change scalarTrace p k (massCoordinates p k (WithLp.toLp 2 ![d i, transverse i])) = _
  rw [scalarTrace_coordinates]
  rfl

def verticalValue (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) (y : ℝ) : ℝ :=
  primitive ((massCoordinates p k).symm (u i) 0) y

def transverseValue (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) : L2 :=
  (massCoordinates p k).symm (u i) 1

theorem verticalValue_bottom (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    verticalValue p k u i 0 = 0 := primitive_zero _

theorem normalTrace_verticalValue (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    normalTrace p k u i = verticalValue p k u i 1 := trace_primitive _

theorem inclusion_not_surjective (p : Point) (k : Frequency) : ¬Function.Surjective (inclusion p k) := by
  intro onto
  obtain ⟨v, same⟩ := onto (energyData p k (fun _ => 0) (fun _ => one))
  let d := (strainCoordinates p k).symm (v 0)
  have decoded : FreeSurfaceHilbert.primitiveData d = WithLp.toLp 2 ![(0 : L2), one] := by
    apply (massCoordinates p k).injective
    exact congrArg (fun u : H p k => u 0) same
  have constant : K (d 1) = one := congrArg (fun x : Data => x 1) decoded
  exact one_not_range_K ⟨d 1, constant⟩

theorem massMap_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    massMap (FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceHilbert.massMap p := by
  apply ContinuousLinearMap.ext
  intro d
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • d 0 =
      Real.sqrt (p.1.density / p.1.depth) • d 0
    simp only [unit, one_pow, one_mul]
  · rfl

theorem strainMap_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    strainMap (FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceHilbert.strainMap p := by
  apply ContinuousLinearMap.ext
  intro d
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) •
      (d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))) =
      Real.sqrt (p.1.viscosity / p.1.depth ^ 3) • (d 0 + p.1.depth ^ 2 • K (K (d 0)))
    simp only [unit, one_pow, one_mul]
  · rfl
  · change Real.sqrt (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) • K (d 1) =
      Real.sqrt (p.1.viscosity * p.1.depth) • K (d 1)
    simp only [unit, one_pow, mul_one]

def scalarEnergyUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    ScalarH (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceHilbert.ScalarH p where
  toLinearEquiv := (massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm.toLinearEquiv.trans (FreeSurfaceHilbert.massCoordinates p).toLinearEquiv
  norm_map' := by
    intro u
    obtain ⟨d, rfl⟩ := (massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).surjective u
    change ‖FreeSurfaceHilbert.massCoordinates p ((massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm (massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d))‖ =
      ‖massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d‖
    rw [ContinuousLinearEquiv.symm_apply_apply, massCoordinates_norm,
      FreeSurfaceHilbert.massCoordinates_norm, massMap_unit p k unit]

def scalarFormUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    ScalarV (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceHilbert.ScalarV p where
  toLinearEquiv := (strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm.toLinearEquiv.trans (FreeSurfaceHilbert.strainCoordinates p).toLinearEquiv
  norm_map' := by
    intro v
    obtain ⟨d, rfl⟩ := (strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).surjective v
    change ‖FreeSurfaceHilbert.strainCoordinates p ((strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm (strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d))‖ =
      ‖strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d‖
    rw [ContinuousLinearEquiv.symm_apply_apply, strainCoordinates_norm,
      FreeSurfaceHilbert.strainCoordinates_norm, strainMap_unit p k unit]

theorem scalarEnergyUnit_coordinates (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (d : Data) :
    scalarEnergyUnit p k unit (massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d) = FreeSurfaceHilbert.massCoordinates p d :=
  congrArg (FreeSurfaceHilbert.massCoordinates p) ((massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm_apply_apply d)

theorem scalarFormUnit_coordinates (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (d : Data) :
    scalarFormUnit p k unit (strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k d) = FreeSurfaceHilbert.strainCoordinates p d :=
  congrArg (FreeSurfaceHilbert.strainCoordinates p) ((strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).symm_apply_apply d)

theorem scalarInclusion_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : ScalarV (FreeSurfaceHilbert.toPositivePoint p) k) :
    scalarEnergyUnit p k unit (scalarInclusion (FreeSurfaceHilbert.toPositivePoint p) k v) =
      FreeSurfaceHilbert.scalarInclusion p (scalarFormUnit p k unit v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).surjective v
  rw [scalarInclusion_coordinates, scalarEnergyUnit_coordinates, scalarFormUnit_coordinates,
    FreeSurfaceHilbert.scalarInclusion_coordinates]

theorem scalarTrace_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : ScalarH (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceHilbert.scalarTrace p (scalarEnergyUnit p k unit u) = scalarTrace (FreeSurfaceHilbert.toPositivePoint p) k u := by
  obtain ⟨d, rfl⟩ := (massCoordinates (FreeSurfaceHilbert.toPositivePoint p) k).surjective u
  rw [scalarEnergyUnit_coordinates, FreeSurfaceHilbert.scalarTrace_coordinates, scalarTrace_coordinates]

def energyUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    H (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceHilbert.H p :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => scalarEnergyUnit p k unit)

def formUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    V (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceHilbert.V p :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => scalarFormUnit p k unit)

theorem inclusion_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : V (FreeSurfaceHilbert.toPositivePoint p) k) :
    energyUnit p k unit (inclusion (FreeSurfaceHilbert.toPositivePoint p) k v) = FreeSurfaceHilbert.inclusion p (formUnit p k unit v) := by
  apply PiLp.ext
  intro i
  exact scalarInclusion_unit p k unit (v i)

theorem normalTrace_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : H (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceHilbert.normalTrace p (energyUnit p k unit u) = normalTrace (FreeSurfaceHilbert.toPositivePoint p) k u := by
  apply PiLp.ext
  intro i
  exact scalarTrace_unit p k unit (u i)

/-- The physical sum of kinetic and surface energy, before any global assembly. -/
def stateNormSq (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) : ℝ :=
  ‖u‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2

theorem stateNormSq_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector) :
    stateNormSq (FreeSurfaceHilbert.toPositivePoint p) k u eta =
      ‖FreeSurfaceStateSpace.encodeState p (energyUnit p k unit u) eta‖ ^ 2 := by
  rw [FreeSurfaceStateSpace.encodeState_norm_sq, LinearIsometryEquiv.norm_map,
    stateNormSq, restoringWeight_unit (FreeSurfaceHilbert.toPositivePoint p) k unit]
  rfl

end
end Navier.Semantics.FreeSurfaceModeFamily
