import Navier.Semantics.FreeSurfacePhysicalFourierMeasure

/-! Canonical real phase pairs and their physical Euclidean gradients in L2. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourier

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def gradient (k : Wavevector) (a : PhaseVector) (x : Horizontal) : SlopeVector :=
  WithLp.toLp 2 ![slope k a ![1, 0] x, slope k a ![0, 1] x]

theorem gradient_apply (k : Wavevector) (a : PhaseVector) (x : Horizontal) (j : Fin 2) :
    gradient k a x j = slope k a (Pi.single j 1) x := by
  fin_cases j <;> simp [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle]

@[fun_prop] theorem gradient_continuous (k : Wavevector) (a : PhaseVector) :
    Continuous (gradient k a) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  exact continuous_pi (fun j => by fin_cases j <;> exact slope_continuous _ _ _)

theorem height_add (k : Wavevector) (a b : PhaseVector) :
    height k (a + b) = height k a + height k b := by
  funext x
  exact inner_add_right _ _ _

theorem height_smul (k : Wavevector) (c : ℝ) (a : PhaseVector) :
    height k (c • a) = c • height k a := by
  funext x
  exact inner_smul_right _ _ _

theorem gradient_add (k : Wavevector) (a b : PhaseVector) :
    gradient k (a + b) = gradient k a + gradient k b := by
  funext x
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [gradient, FreeSurfaceHorizontalRealization.slope] <;> ring

theorem gradient_smul (k : Wavevector) (c : ℝ) (a : PhaseVector) :
    gradient k (c • a) = c • gradient k a := by
  funext x
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [gradient, FreeSurfaceHorizontalRealization.slope] <;> ring

theorem rotate_inner (a b : PhaseVector) : inner ℝ (rotate a) (rotate b) = inner ℝ a b := by
  simp [rotate, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem gradient_inner (k l : Wavevector) (a b : PhaseVector) (x : Horizontal) :
    inner ℝ (gradient k a x) (gradient l b x) =
      ((k 0 : ℝ) * (l 0 : ℝ) + (k 1 : ℝ) * (l 1 : ℝ)) *
        (height k (rotate a) x * height l (rotate b) x) := by
  simp [gradient, PiLp.inner_apply, Fin.sum_univ_two, slope_eq_height,
    directionFactor, angle]
  ring

def heightMode (i : Index) : PhaseVector →ₗᵢ[ℝ] HeightL2 where
  toFun a := toL2 (height i.1 a) (height_continuous _ _)
  map_add' a b := by
    simp only [height_add]
    exact toL2_add _ _ _ _
  map_smul' c a := by
    simp only [height_smul]
    exact toL2_smul _ _ _
  norm_map' a := by
    change ‖toL2 (height i.1 a) (height_continuous _ _)‖ = ‖a‖
    have square : ‖toL2 (height i.1 a) (height_continuous _ _)‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [toL2_norm_sq]
      simp only [Real.norm_eq_abs]
      simp only [sq_abs]
      simp only [pow_two]
      rw [patchMean_height_product, if_pos rfl,
        if_neg (positive_neg_exclusive i.2 i.2), add_zero, real_inner_self_eq_norm_mul_norm]
    nlinarith [norm_nonneg (toL2 (height i.1 a) (height_continuous _ _)), norm_nonneg a]

theorem heightMode_inner (i j : Index) (a b : PhaseVector) :
    inner ℝ (heightMode i a) (heightMode j b) = if i = j then inner ℝ a b else 0 := by
  change inner ℝ (toL2 (height i.1 a) (height_continuous _ _))
    (toL2 (height j.1 b) (height_continuous _ _)) = _
  rw [toL2_inner]
  simp only [RCLike.inner_apply', conj_trivial, patchMean_height_product,
    if_neg (positive_neg_exclusive i.2 j.2), add_zero, Subtype.val_inj]

theorem heightMode_orthogonal :
    OrthogonalFamily ℝ (fun _ : Index => PhaseVector) heightMode := by
  intro i j different a b
  rw [heightMode_inner, if_neg different]

def gradientL2 (i : Index) (a : PhaseVector) : SlopeL2 :=
  toL2 (gradient i.1 a) (gradient_continuous _ _)

theorem gradientL2_inner (i j : Index) (a b : PhaseVector) :
    inner ℝ (gradientL2 i a) (gradientL2 j b) =
      if i = j then waveNumber (frequency i) ^ 2 * inner ℝ a b else 0 := by
  rw [gradientL2, gradientL2, toL2_inner]
  simp_rw [gradient_inner]
  change patchMean (((i.1 0 : ℝ) * (j.1 0 : ℝ) + (i.1 1 : ℝ) * (j.1 1 : ℝ)) •
    (fun x => height i.1 (rotate a) x * height j.1 (rotate b) x)) = _
  rw [patchMean_smul, patchMean_height_product,
    if_neg (positive_neg_exclusive i.2 j.2), add_zero]
  by_cases equal : i = j
  · subst j
    simp only [ite_true, rotate_inner, waveNumber_sq, waveSquare, frequency_wavevector]
    ring
  · simp only [if_neg equal, if_neg (fun h => equal (Subtype.ext h)), mul_zero]

theorem gradientL2_add (i : Index) (a b : PhaseVector) :
    gradientL2 i (a + b) = gradientL2 i a + gradientL2 i b := by
  unfold gradientL2
  simp only [gradient_add]
  exact toL2_add _ _ _ _

theorem gradientL2_smul (i : Index) (c : ℝ) (a : PhaseVector) :
    gradientL2 i (c • a) = c • gradientL2 i a := by
  unfold gradientL2
  simp only [gradient_smul]
  exact toL2_smul _ _ _

/-- The 1/|k| factor normalizes the actual physical gradient, not either component separately. -/
def slopeMode (i : Index) : PhaseVector →ₗᵢ[ℝ] SlopeL2 where
  toFun a := gradientL2 i ((waveNumber (frequency i))⁻¹ • a)
  map_add' a b := by rw [smul_add, gradientL2_add]
  map_smul' c a := by rw [smul_comm, gradientL2_smul]; rfl
  norm_map' a := by
    change ‖gradientL2 i ((waveNumber (frequency i))⁻¹ • a)‖ = ‖a‖
    have square : ‖gradientL2 i ((waveNumber (frequency i))⁻¹ • a)‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, gradientL2_inner, if_pos rfl,
        real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp [(waveNumber_pos (frequency i)).ne']
    nlinarith [norm_nonneg (gradientL2 i ((waveNumber (frequency i))⁻¹ • a)), norm_nonneg a]

theorem slopeMode_orthogonal :
    OrthogonalFamily ℝ (fun _ : Index => PhaseVector) slopeMode := by
  intro i j different a b
  change inner ℝ (gradientL2 i _) (gradientL2 j _) = 0
  rw [gradientL2_inner, if_neg different]

def heightSynthesis : lp (fun _ : Index => PhaseVector) 2 →ₗᵢ[ℝ] HeightL2 :=
  heightMode_orthogonal.linearIsometry

def slopeSynthesis : lp (fun _ : Index => PhaseVector) 2 →ₗᵢ[ℝ] SlopeL2 :=
  slopeMode_orthogonal.linearIsometry

theorem heightSynthesis_single (i : Index) (a : PhaseVector) :
    heightSynthesis (lp.single 2 i a) = heightMode i a :=
  heightMode_orthogonal.linearIsometry_apply_single a

theorem slopeSynthesis_single (i : Index) (a : PhaseVector) :
    slopeSynthesis (lp.single 2 i a) = slopeMode i a :=
  slopeMode_orthogonal.linearIsometry_apply_single a

end
end Navier.Semantics.FreeSurfacePhysicalFourier
