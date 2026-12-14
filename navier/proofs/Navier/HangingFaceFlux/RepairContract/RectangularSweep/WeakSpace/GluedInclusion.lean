import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.GluedInclusion.TestApprox
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The physical curl of a glued stream annihilates the weak scalar tests. -/

open MeasureTheory InnerProductSpace Set Filter ContinuousLinearMap
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace

open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)
open Reflection (State Stream Glued field fieldCell square rot stream_smooth)
open RT0Weak (gradientField gradientField_ae weakKernel weakKernel_iff)
open GluedInclusion (exists_test_approximation tendsto_integral_fderiv_apply)

noncomputable section

private def rotateDerivative : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).prod (-(ContinuousLinearMap.apply ℝ ℝ (1 : ℂ))))

private def rotatedGradient (φ : ℂ → ℝ) : ℂ → ℂ := rotateDerivative ∘ fderiv ℝ φ

private theorem rotatedGradient_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (rotatedGradient φ) :=
  rotateDerivative.contDiff.comp (hφ.fderiv_right (by norm_num))

private theorem rotatedGradient_div {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    planarDivergence (rotatedGradient φ) z = 0 := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h := rotateDerivative.hasFDerivAt.comp z hd.hasFDerivAt
  change HasFDerivAt (rotatedGradient φ) _ z at h
  have hs := ((hφ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq 1 Complex.I
  simp [planarDivergence, h.fderiv, rotateDerivative, hs]

private theorem rotatedGradient_admitted {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (K : Square) :
    FrozenTrace.Admitted (fun _ : Unit => K) (fun _ => rotatedGradient φ) where
  smooth _ := ⟨univ, isOpen_univ, subset_univ _, (rotatedGradient_smooth hφ).contDiffOn⟩
  div_zero _ z _ := rotatedGradient_div hφ z
  vertical _ _ h := by
    have he := h.1
    unfold Square.right at he
    linarith [K.side_pos]
  horizontal _ _ h := by
    have he := h.1
    unfold Square.top at he
    linarith [K.side_pos]

private def boundaryWork (K : Square) (u : Stream) (F : ℂ → ℂ) : ℝ :=
  (verticalIntegral u.val F K.right K.bottom K.top -
    verticalIntegral u.val F K.left K.bottom K.top) +
  (horizontalIntegral u.val F K.top K.left K.right -
    horizontalIntegral u.val F K.bottom K.left K.right)

private theorem fieldCell_ae (i : Cell) (u : Stream) :
    (fieldCell i u : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] rot u := by
  apply MemLp.coeFn_toLp
  exact (memLp_two_iff_integrable_sq_norm (Reflection.rot_continuous u).aestronglyMeasurable).2
    ((square i).integrable_cell ((Reflection.rot_continuous u).norm.pow 2).continuousOn)

private theorem cell_pairing (i : Cell) (u : Stream) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (gradientField φ hφ i) (fieldCell i u) =
      ∫ z in (square i).cell, dot (gradient φ z) (rot u z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientField_ae φ hφ i, fieldCell_ae i u] with z hg hp
  rw [hg, hp]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

private theorem cell_green_two (i : Cell) (u : Stream) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    inner ℝ (gradientField φ (hφ.of_le (by norm_num)) i) (fieldCell i u) =
      -boundaryWork (square i) u (rotatedGradient φ) := by
  have hgreen := (rotatedGradient_admitted hφ (square i)).test_cell () (stream_smooth u)
  have hsign (z : ℂ) : dot (gradient φ z) (rot u z) =
      -dot (gradient u.val z) (rotatedGradient φ z) := by
    simp [dot, gradient, rot, rotatedGradient, rotateDerivative]
    ring
  rw [cell_pairing]
  simp_rw [hsign, integral_neg]
  exact congrArg Neg.neg hgreen

private theorem dot_gradient_eq_fderiv (φ : ℂ → ℝ) (z w : ℂ) :
    dot (gradient φ z) w = fderiv ℝ φ z w := by
  have hd : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    apply Complex.ext <;> simp
  calc
    _ = fderiv ℝ φ z (w.re • (1 : ℂ) + w.im • Complex.I) := by
      rw [map_add, map_smul, map_smul]
      simp [dot, gradient, mul_comm]
    _ = _ := by rw [hd]

private theorem tendsto_cell_pairing (i : Cell) (u : Stream) {φ : ℂ → ℝ} {g : ℕ → ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (hconv : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ φ) atTop (square i).closed) :
    Tendsto (fun n => inner ℝ (gradientField (g n) (hg n) i) (fieldCell i u)) atTop
      (𝓝 (inner ℝ (gradientField φ hφ i) (fieldCell i u))) := by
  let K := square i
  have hm : MeasurableSet K.cell := (measurableSet_Ioc.prod measurableSet_Ioc).preimage
    Complex.measurableEquivRealProd.measurable
  have hrot := Reflection.rot_continuous u
  have hlim := tendsto_integral_fderiv_apply (μ := volume.restrict (square i).cell) hg hconv
    (p := fun z : ℂ => z) (v := rot u) continuous_id hrot
    ((ae_restrict_mem hm).mono fun _ hz => K.cell_subset_closed hz)
    (K.integrable_cell (((hφ.continuous_fderiv one_ne_zero).norm.add continuous_const).mul
      hrot.norm).continuousOn)
  simpa only [cell_pairing, dot_gradient_eq_fderiv] using hlim

private theorem tendsto_trace_pairing {φ : ℂ → ℝ} {g : ℕ → ℂ → ℝ} {K : Set ℂ} (u : Stream)
    (hφ : ContDiff ℝ 1 φ) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (hconv : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ φ) atTop K)
    {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℂ} (hp : Continuous p) (hpK : MapsTo p (Icc a b) K)
    (d : ℂ) :
    Tendsto (fun n => ∫ t in a..b, u.val (p t) * fderiv ℝ (g n) (p t) d) atTop
      (𝓝 (∫ t in a..b, u.val (p t) * fderiv ℝ φ (p t) d)) := by
  have hv : Continuous (fun t => u.val (p t) • d) :=
    ((stream_smooth u).continuous.comp hp).smul continuous_const
  have hb : Continuous (fun t => (‖fderiv ℝ φ (p t)‖ + 1) * ‖u.val (p t) • d‖) :=
    ((((hφ.continuous_fderiv one_ne_zero).comp hp).norm.add continuous_const).mul hv.norm)
  have he := tendsto_integral_fderiv_apply hg hconv hp hv
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => hpK (Ioc_subset_Icc_self ht))
    (hb.intervalIntegrable (μ := volume) a b).1
  simpa only [intervalIntegral.integral_of_le hab, map_smul, smul_eq_mul] using he

private theorem tendsto_boundary_work (K : Square) (u : Stream) {φ : ℂ → ℝ} {g : ℕ → ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (hconv : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ φ) atTop K.closed) :
    Tendsto (fun n => boundaryWork K u (rotatedGradient (g n))) atTop
      (𝓝 (boundaryWork K u (rotatedGradient φ))) := by
  have hx : K.left ≤ K.right := by unfold Square.right; linarith [K.side_pos]
  have hy : K.bottom ≤ K.top := by unfold Square.top; linarith [K.side_pos]
  have hv (x : ℝ) (h : x ∈ Icc K.left K.right) :
      Tendsto (fun n => verticalIntegral u.val (rotatedGradient (g n)) x K.bottom K.top) atTop
        (𝓝 (verticalIntegral u.val (rotatedGradient φ) x K.bottom K.top)) := by
    have hp : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    simpa [verticalIntegral, rotatedGradient, rotateDerivative] using
      tendsto_trace_pairing u hφ hg hconv hy hp (fun _ ht => ⟨h, ht⟩) Complex.I
  have hh (y : ℝ) (h : y ∈ Icc K.bottom K.top) :
      Tendsto (fun n => horizontalIntegral u.val (rotatedGradient (g n)) y K.left K.right) atTop
        (𝓝 (horizontalIntegral u.val (rotatedGradient φ) y K.left K.right)) := by
    have hp : Continuous (fun t : ℝ => (⟨t, y⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    simpa [horizontalIntegral, rotatedGradient, rotateDerivative] using
      tendsto_trace_pairing u hφ hg hconv hx hp (fun _ ht => ⟨ht, h⟩) (-1)
  exact ((hv _ (right_mem_Icc.mpr hx)).sub (hv _ (left_mem_Icc.mpr hx))).add
    ((hh _ (right_mem_Icc.mpr hy)).sub (hh _ (left_mem_Icc.mpr hy)))

/-- For C¹ tests, the cell pairing is still the oriented boundary work against the scalar trace. -/
private theorem cell_green (i : Cell) (u : Stream) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (gradientField φ hφ i) (fieldCell i u) =
      -boundaryWork (square i) u (rotatedGradient φ) := by
  obtain ⟨g, hg, hconv⟩ := exists_test_approximation hφ (square i).compact_closed
  have hg₁ (n : ℕ) : ContDiff ℝ 1 (g n) := (hg n).of_le (by norm_num)
  have hleft := tendsto_cell_pairing i u hφ hg₁ hconv
  have hright := (tendsto_boundary_work (square i) u hφ hg₁ hconv).neg
  have he : (fun n => inner ℝ (gradientField (g n) (hg₁ n) i) (fieldCell i u)) =
      fun n => -boundaryWork (square i) u (rotatedGradient (g n)) :=
    funext fun n => cell_green_two i u (hg n)
  rw [he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Integrating after the same affine parametrization only uses the two scalar traces. -/
private theorem interval_congr_of_unit {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f (a + (b - a) * t) = g (a + (b - a) * t)) :
    (∫ s in a..b, f s) = ∫ s in a..b, g s := by
  have hf := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f (b - a) a
  have hg := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) g (b - a) a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hf hg
  rw [← hf, ← hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simpa only [add_comm a] using h t (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)

private theorem vertical_congr {f g : ℂ → ℝ} (F : ℂ → ℂ) (x a b : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f ⟨x, a + (b - a) * t⟩ = g ⟨x, a + (b - a) * t⟩) :
    verticalIntegral f F x a b = verticalIntegral g F x a b :=
  interval_congr_of_unit fun t ht => by rw [h t ht]

private theorem horizontal_congr {f g : ℂ → ℝ} (F : ℂ → ℂ) (y a b : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f ⟨a + (b - a) * t, y⟩ = g ⟨a + (b - a) * t, y⟩) :
    horizontalIntegral f F y a b = horizontalIntegral g F y a b :=
  interval_congr_of_unit fun t ht => by rw [h t ht]

private theorem vertical_zero {f : ℂ → ℝ} (F : ℂ → ℂ) (x a b : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f ⟨x, a + (b - a) * t⟩ = 0) :
    verticalIntegral f F x a b = 0 := by
  rw [vertical_congr (g := 0) F x a b h]
  simp [verticalIntegral]

private theorem horizontal_zero {f : ℂ → ℝ} (F : ℂ → ℂ) (y a b : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f ⟨a + (b - a) * t, y⟩ = 0) :
    horizontalIntegral f F y a b = 0 := by
  rw [horizontal_congr (g := 0) F y a b h]
  simp [horizontalIntegral]

private theorem affine_half (a b : ℝ) (hb : b - a = 1 / 2) (t : ℝ) :
    a + (b - a) * t = a + t / 2 := by
  rw [hb]
  ring

private theorem sum_five (f : Cell → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The fifteen atomic traces give no boundary work against a common continuous field.
The coarse east integral is split at `1 / 2` before using the two west traces. -/
private theorem glued_boundary_work {u : State} (hu : u ∈ Glued) {F : ℂ → ℂ}
    (hF : Continuous F) : ∑ i, boundaryWork (square i) (u i) F = 0 := by
  let vert (i : Cell) := verticalIntegral (u i).val F
  let horiz (i : Cell) := horizontalIntegral (u i).val F
  have west : vert 0 0 0 1 = 0 := vertical_zero _ _ _ _ fun t ht => by
    simpa using (show (u 0).val ⟨0, t⟩ = 0 from hu t ht 0)
  have south₀ : horiz 0 0 0 1 = 0 := horizontal_zero _ _ _ _ fun t ht => by
    simpa using (show (u 0).val ⟨t, 0⟩ = 0 from hu t ht 1)
  have north₀ : horiz 0 1 0 1 = 0 := horizontal_zero _ _ _ _ fun t ht => by
    simpa using (show (u 0).val ⟨t, 1⟩ = 0 from hu t ht 2)
  have south₁ : horiz 1 0 1 (3 / 2) = 0 := horizontal_zero _ _ _ _ fun t ht => by
    rw [affine_half _ _ (by norm_num)]
    exact hu t ht 3
  have south₂ : horiz 2 0 (3 / 2) 2 = 0 := horizontal_zero _ _ _ _ fun t ht => by
    rw [affine_half _ _ (by norm_num)]
    exact hu t ht 4
  have east₂ : vert 2 2 0 (1 / 2) = 0 := vertical_zero _ _ _ _ fun t ht => by
    simpa [div_eq_mul_inv, mul_comm] using
      (show (u 2).val ⟨2, t / 2⟩ = 0 from hu t ht 5)
  have east₃ : vert 3 2 (1 / 2) 1 = 0 := vertical_zero _ _ _ _ fun t ht => by
    rw [affine_half _ _ (by norm_num)]
    exact hu t ht 6
  have north₃ : horiz 3 1 (3 / 2) 2 = 0 := horizontal_zero _ _ _ _ fun t ht => by
    rw [affine_half _ _ (by norm_num)]
    exact hu t ht 7
  have north₄ : horiz 4 1 1 (3 / 2) = 0 := horizontal_zero _ _ _ _ fun t ht => by
    rw [affine_half _ _ (by norm_num)]
    exact hu t ht 8
  have lowerHanging : vert 0 1 0 (1 / 2) = vert 1 1 0 (1 / 2) :=
    vertical_congr _ _ _ _ fun t ht => by
      have e : (u 0).val ⟨1, t / 2⟩ - (u 1).val ⟨1, t / 2⟩ = 0 := hu t ht 9
      simpa [div_eq_mul_inv, mul_comm] using sub_eq_zero.mp e
  have upperHanging : vert 0 1 (1 / 2) 1 = vert 4 1 (1 / 2) 1 :=
    vertical_congr _ _ _ _ fun t ht => by
      have e : (u 0).val ⟨1, 1 / 2 + t / 2⟩ - (u 4).val ⟨1, 1 / 2 + t / 2⟩ = 0 := hu t ht 10
      rw [affine_half _ _ (by norm_num)]
      exact sub_eq_zero.mp e
  have lowerVertical : vert 1 (3 / 2) 0 (1 / 2) = vert 2 (3 / 2) 0 (1 / 2) :=
    vertical_congr _ _ _ _ fun t ht => by
      have e : (u 1).val ⟨3 / 2, t / 2⟩ - (u 2).val ⟨3 / 2, t / 2⟩ = 0 := hu t ht 11
      simpa [div_eq_mul_inv, mul_comm] using sub_eq_zero.mp e
  have rightHorizontal : horiz 2 (1 / 2) (3 / 2) 2 = horiz 3 (1 / 2) (3 / 2) 2 :=
    horizontal_congr _ _ _ _ fun t ht => by
      have e : (u 2).val ⟨3 / 2 + t / 2, 1 / 2⟩ - (u 3).val ⟨3 / 2 + t / 2, 1 / 2⟩ = 0 :=
        hu t ht 12
      rw [affine_half _ _ (by norm_num)]
      exact sub_eq_zero.mp e
  have upperVertical : vert 3 (3 / 2) (1 / 2) 1 = vert 4 (3 / 2) (1 / 2) 1 :=
    vertical_congr _ _ _ _ fun t ht => by
      have e : (u 3).val ⟨3 / 2, 1 / 2 + t / 2⟩ - (u 4).val ⟨3 / 2, 1 / 2 + t / 2⟩ = 0 :=
        hu t ht 13
      rw [affine_half _ _ (by norm_num)]
      exact sub_eq_zero.mp e
  have leftHorizontal : horiz 1 (1 / 2) 1 (3 / 2) = horiz 4 (1 / 2) 1 (3 / 2) :=
    horizontal_congr _ _ _ _ fun t ht => by
      have e : (u 1).val ⟨1 + t / 2, 1 / 2⟩ - (u 4).val ⟨1 + t / 2, 1 / 2⟩ = 0 := hu t ht 14
      rw [affine_half _ _ (by norm_num)]
      exact sub_eq_zero.mp e
  have hline : Continuous (fun t : ℝ => (u 0).val ⟨1, t⟩ * (F ⟨1, t⟩).re) := by
    have he : Continuous (fun t : ℝ => (⟨1, t⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((stream_smooth (u 0)).continuous.comp he).mul
      (Complex.continuous_re.comp (hF.comp he))
  have split : vert 0 1 0 1 = vert 0 1 0 (1 / 2) + vert 0 1 (1 / 2) 1 :=
    (intervalIntegral.integral_add_adjacent_intervals (hline.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hline.intervalIntegrable (1 / 2) 1)).symm
  rw [sum_five]
  simp only [boundaryWork]
  simp only [show (2 : Cell) = ⟨2, by decide⟩ from rfl,
    show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl] at *
  dsimp only [vert, horiz] at *
  norm_num [square, Square.right, Square.top]
  rw [split, west, south₀, north₀, south₁, south₂, east₂, east₃, north₃, north₄,
    lowerHanging, upperHanging, lowerVertical, rightHorizontal, upperVertical, leftHorizontal]
  ring

/-- Every physical comparison curl annihilates each globally C¹ scalar test. -/
theorem gluedCurl_pairing {u : State} (hu : u ∈ Glued) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) : inner ℝ (gradientField φ hφ) (field u) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Reflection.field_apply, cell_green _ _ hφ]
  have hc : Continuous (rotatedGradient φ) :=
    rotateDerivative.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  rw [Finset.sum_neg_distrib, glued_boundary_work hu hc, neg_zero]

/-- The physical L² closure of the actual glued stream curls lies in the weak kernel. -/
theorem gluedCurlClosure_le_weakKernel : PhysicalComparison.gluedCurlClosure ≤ weakKernel := by
  refine (Glued.map field).topologicalClosure_minimal ?_ RT0Weak.gradients.isClosed_orthogonal
  rintro _ ⟨u, hu, rfl⟩
  exact (weakKernel_iff _).2 fun _ hφ => gluedCurl_pairing hu hφ

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace
