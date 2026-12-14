import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Tensor

/-! The weak gradient tests and the cell Green identity in physical coordinates. -/

open MeasureTheory InnerProductSpace Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak

open FrozenTrace (Square gradient dot)
open Reflection (V square)
open OldOptimum (Faces)
open RT0Representation (faceField faceField_ae)

noncomputable section

private theorem gradient_memLp (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Cell) :
    MemLp (gradient φ) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (PhysicalRT0.gradient_cont hφ).aestronglyMeasurable).2
    ((square i).integrable_cell ((PhysicalRT0.gradient_cont hφ).norm.pow 2).continuousOn)

/-- A common globally C¹ scalar test gives one measured gradient on the five cells. -/
def gradientField (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) : Broken V :=
  WithLp.toLp 2 (fun i => (gradient_memLp φ hφ i).toLp (gradient φ))

theorem gradientField_ae (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Cell) :
    (gradientField φ hφ i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] gradient φ :=
  (gradient_memLp φ hφ i).coeFn_toLp

/-- Each element is the gradient of a single globally C¹ scalar potential. -/
def gradients : Submodule ℝ (Broken V) where
  carrier := {g | ∃ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ), g = gradientField φ hφ}
  zero_mem' := by
    refine ⟨0, contDiff_const, PiLp.ext fun i => ?_⟩
    apply Lp.ext
    filter_upwards [gradientField_ae 0 contDiff_const i,
      Lp.coeFn_zero ℂ 2 (volume.restrict (square i).cell)] with z hg hz
    simpa [hg, hz, gradient]
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    refine ⟨φ + ψ, hφ.add hψ, PiLp.ext fun i => ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (gradientField φ hφ i) (gradientField ψ hψ i),
      gradientField_ae φ hφ i, gradientField_ae ψ hψ i,
      gradientField_ae (φ + ψ) (hφ.add hψ) i] with z h hu hv hsum
    change ((gradientField φ hφ i + gradientField ψ hψ i : V i) z) = _
    rw [h, Pi.add_apply, hu, hv, hsum]
    apply Complex.ext <;> simp [gradient, fderiv_add (hφ.differentiable one_ne_zero z)
      (hψ.differentiable one_ne_zero z), add_apply]
  smul_mem' := by
    rintro k _ ⟨φ, hφ, rfl⟩
    have hk : ContDiff ℝ 1 (k • φ) := hφ.const_smul k
    refine ⟨k • φ, hk, PiLp.ext fun i => ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul k (gradientField φ hφ i),
      gradientField_ae φ hφ i, gradientField_ae (k • φ) hk i] with z h hφz hs
    change ((k • gradientField φ hφ i : V i) z) = _
    rw [h, Pi.smul_apply, hφz, hs]
    apply Complex.ext <;> simp [gradient, fderiv_const_smul_field, smul_apply]

theorem gradient_mem (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    gradientField φ hφ ∈ gradients := ⟨φ, hφ, rfl⟩

/-- Weak homogeneous fluxes have zero pairing against every global scalar test. -/
def weakKernel : Submodule ℝ (Broken V) := gradientsᗮ

instance : weakKernel.HasOrthogonalProjection := by
  letI : CompleteSpace weakKernel := gradients.isClosed_orthogonal.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem weakKernel_iff (v : Broken V) :
    v ∈ weakKernel ↔ ∀ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ),
      inner ℝ (gradientField φ hφ) v = 0 := by
  rw [weakKernel, Submodule.mem_orthogonal]
  constructor
  · intro h φ hφ
    exact h _ (gradient_mem φ hφ)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

theorem gradient_face_pairing (i : Cell) (p : Faces) (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (gradientField φ hφ i) (faceField i p) =
      ∫ z in (square i).cell, dot (gradient φ z) (p.onSquare (square i) z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientField_ae φ hφ i, faceField_ae i p] with z hg hp
  rw [hg, hp]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

private theorem face_smooth (K : Square) (p : Faces) : ContDiff ℝ 1 (p.onSquare K) := by
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  simp only [Faces.parent]
  fun_prop

/-- Physical boundary work minus the constant cell divergence pairing. -/
theorem cell_green (i : Cell) (p : Faces) (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    let K := square i
    inner ℝ (gradientField φ hφ i) (faceField i p) =
      (p.east * (∫ y in K.bottom..K.top, φ ⟨K.right, y⟩) -
        p.west * (∫ y in K.bottom..K.top, φ ⟨K.left, y⟩)) +
      (p.north * (∫ x in K.left..K.right, φ ⟨x, K.top⟩) -
        p.south * (∫ x in K.left..K.right, φ ⟨x, K.bottom⟩)) -
      (p.net / K.side) * ∫ z in K.cell, φ z := by
  let K := square i
  let F := fun z => φ z • p.onSquare K z
  have hp := face_smooth K p
  have hF : ContDiff ℝ 1 F := hφ.smul hp
  have hx : K.left ≤ K.right := by
    unfold Square.right
    linarith [K.side_pos]
  have hy : K.bottom ≤ K.top := by
    unfold Square.top
    linarith [K.side_pos]
  have hproduct (z : ℂ) :
      dot (gradient φ z) (p.onSquare K z) + (p.net / K.side) * φ z = planarDivergence F z := by
    rw [← Faces.onSquare_divergence p K z]
    simp only [F, planarDivergence, dot, gradient, fderiv_fun_smul (hφ.differentiable one_ne_zero z)
      (hp.differentiable one_ne_zero z), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he (r : ℝ) : (F ⟨K.right, r⟩).re = p.east * φ ⟨K.right, r⟩ := by
    simp only [F, Complex.smul_re, smul_eq_mul, (p.onSquare_faces K r).2.1, mul_comm]
  have hw (r : ℝ) : (F ⟨K.left, r⟩).re = p.west * φ ⟨K.left, r⟩ := by
    simp only [F, Complex.smul_re, smul_eq_mul, (p.onSquare_faces K r).1, mul_comm]
  have hn (r : ℝ) : (F ⟨r, K.top⟩).im = p.north * φ ⟨r, K.top⟩ := by
    simp only [F, Complex.smul_im, smul_eq_mul, (p.onSquare_faces K r).2.2.2, mul_comm]
  have hs (r : ℝ) : (F ⟨r, K.bottom⟩).im = p.south * φ ⟨r, K.bottom⟩ := by
    simp only [F, Complex.smul_im, smul_eq_mul, (p.onSquare_faces K r).2.2.1, mul_comm]
  have hboundary := integral_planarDivergence_box (F := F) hx hy isOpen_univ
    (subset_univ _) hF.contDiffOn
  simp only [he, hw, hn, hs, intervalIntegral.integral_const_mul] at hboundary
  have hg := PhysicalRT0.gradient_cont hφ
  have hdot : Continuous (fun z => dot (gradient φ z) (p.onSquare K z)) :=
    ((Complex.continuous_re.comp hg).mul (Complex.continuous_re.comp hp.continuous)).add
      ((Complex.continuous_im.comp hg).mul (Complex.continuous_im.comp hp.continuous))
  dsimp only
  rw [gradient_face_pairing]
  apply eq_sub_of_add_eq
  rw [← integral_const_mul]
  rw [← integral_add (f := fun z : ℂ => dot (gradient φ z) (p.onSquare K z))
    (g := fun z : ℂ => (p.net / K.side) * φ z)
    (K.integrable_cell hdot.continuousOn)
    (K.integrable_cell (continuous_const.mul hφ.continuous).continuousOn)]
  simp_rw [hproduct]
  rw [setIntegral_congr_set K.cell_ae_closed]
  exact hboundary

/-- Separable scalar tests factor every physical face and load pairing into interval integrals. -/
theorem tensor_pairing (i : Cell) (p : Faces) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    let K := square i
    inner ℝ (gradientField (PhysicalRT0.tensor f g) (PhysicalRT0.tensor_smooth hf hg) i)
        (faceField i p) =
      (f K.right * p.east - f K.left * p.west) * (∫ y in K.bottom..K.top, g y) +
      (g K.top * p.north - g K.bottom * p.south) * (∫ x in K.left..K.right, f x) -
      (p.net / K.side) * (∫ x in K.left..K.right, f x) * (∫ y in K.bottom..K.top, g y) := by
  dsimp only
  rw [cell_green]
  simp only [PhysicalRT0.tensor, Square.integral_separated,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

private theorem sum_five (f : Cell → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The nine signed exterior trace pairings minus the five cell source pairings.
All traces use the positive coordinate normals of the patch data. -/
def weakWork (d : RT0Schedule.PatchData) (φ : ℂ → ℝ) : ℝ :=
  let vert (x l h : ℝ) := ∫ y in l..h, φ ⟨x, y⟩
  let hor (y l h : ℝ) := ∫ x in l..h, φ ⟨x, y⟩
  let load (i : Cell) := ∫ z in (square i).cell, φ z
  d.coarseNorth * hor 1 0 1 - d.coarseWest * vert 0 0 1 - d.coarseSouth * hor 0 0 1 +
    d.fineEast 0 * vert 2 0 (1 / 2) + d.fineEast 1 * vert 2 (1 / 2) 1 -
    d.fineSouth 0 * hor 0 1 (3 / 2) - d.fineSouth 1 * hor 0 (3 / 2) 2 +
    d.fineNorth 0 * hor 1 1 (3 / 2) + d.fineNorth 1 * hor 1 (3 / 2) 2 -
    (d.coarseSource * load 0 + d.fineSource (0, 0) * load 1 +
      d.fineSource (1, 0) * load 2 + d.fineSource (1, 1) * load 3 +
      d.fineSource (0, 1) * load 4)

/-- The admitted RT₀ field has exactly the specified weak source and exterior work. -/
theorem admitted_work {d : RT0Schedule.PatchData} {a : PhysicalRT0.Coeff}
    (ha : PhysicalRT0.Admits d.childData a) (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (gradientField φ hφ) (RT0Representation.anchorField d a) = weakWork d φ := by
  have hcoarse : d.coarse.net = d.coarseSource := by
    dsimp [Faces.net, RT0Schedule.PatchData.coarse]
    ring
  have hchild (i j : Fin 2) :
      (RT0Schedule.facesOf a i j).net = d.fineSource (i, j) / 2 := by
    have he := ha.source i j
    dsimp [RT0Schedule.PatchData.childData] at he
    simp only [RT0Schedule.facesOf, Faces.net, FiniteComparison.SplitRT0.horizontalComponent,
      FiniteComparison.SplitRT0.verticalComponent, one_mul, neg_one_mul,
      FiniteComparison.SplitRT0.cellDivergence] at he ⊢
    linarith only [he]
  have hline : Continuous (fun y : ℝ => φ ⟨1, y⟩) :=
    hφ.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hline.intervalIntegrable (μ := volume) 0 (1 / 2)) (hline.intervalIntegrable (1 / 2) 1)
  rw [PiLp.inner_apply, sum_five]
  simp only [RT0Representation.anchorField, RT0Representation.targetField, PiLp.toLp_apply,
    cell_green, weakWork]
  rw [show (2 : Cell) = ⟨2, by decide⟩ from rfl,
    show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl]
  norm_num [RT0Representation.targetFaces, square, Square.right, Square.top]
  rw [← hsplit, hcoarse, hchild 0 0, hchild 1 0, hchild 1 1, hchild 0 1]
  simp only [RT0Schedule.facesOf, ha.internalX, ha.internalY, ha.west, ha.east,
    ha.south, ha.north, RT0Schedule.PatchData.childData, RT0Schedule.PatchData.coarse]
  ring

/-- All scalar tests evaluate to the prescribed affine work. -/
def WeakFeasible (d : RT0Schedule.PatchData) (v : Broken V) : Prop :=
  ∀ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ), inner ℝ (gradientField φ hφ) v = weakWork d φ

theorem weakFeasible_iff {d : RT0Schedule.PatchData} {a : PhysicalRT0.Coeff}
    (ha : PhysicalRT0.Admits d.childData a) (v : Broken V) :
    WeakFeasible d v ↔ v - RT0Representation.anchorField d a ∈ weakKernel := by
  rw [weakKernel_iff]
  constructor
  · intro hv φ hφ
    rw [inner_sub_right, hv φ hφ, admitted_work ha, sub_self]
  · intro hv φ hφ
    have h := hv φ hφ
    rwa [inner_sub_right, admitted_work ha, sub_eq_zero] at h

private def tentFaces : Cell → Faces :=
  ![⟨0, 0, 0, 0⟩, ⟨0, 2, 0, -2⟩, ⟨2, 0, 0, 2⟩,
    ⟨-2, 0, 2, 0⟩, ⟨0, -2, -2, 0⟩]

private theorem tent_cell (i : Cell) :
    Reflection.field RT0Representation.tent i = faceField i (tentFaces i) := by
  rw [RT0Representation.field_tent]
  change faceField i _ = _
  congr 1
  fin_cases i <;> norm_num [tentFaces, RT0Representation.targetFaces, RT0Schedule.facesOf,
    FiniteComparison.SplitRT0.horizontalComponent, FiniteComparison.SplitRT0.verticalComponent,
    FiniteComparison.SplitRT0.coefficientIndex, FiniteComparison.SplitRT0.zReal,
    FiniteComparison.SplitRT0.z]
  rfl

/-- The native homogeneous line has zero weak divergence and exterior normal trace.
The coarse cell is zero and every child-interface term cancels with the opposite sign. -/
theorem native_le_weakKernel : PhysicalComparison.native RT0Representation.localStreams ≤ weakKernel := by
  rw [RT0Representation.native_eq_line]
  refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change Reflection.field RT0Representation.tent ∈ weakKernel
  rw [weakKernel_iff]
  intro φ hφ
  rw [PiLp.inner_apply, sum_five]
  simp only [tent_cell, cell_green]
  rw [show (2 : Cell) = ⟨2, by decide⟩ from rfl,
    show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl]
  norm_num [tentFaces, square, Square.right, Square.top, Faces.net]
  ring

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak
