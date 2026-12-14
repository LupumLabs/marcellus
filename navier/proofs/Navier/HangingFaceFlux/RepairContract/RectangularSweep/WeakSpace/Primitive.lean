import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.PhysicalComparison

/-! The normalized coordinate primitive for a classically divergence-free field on the
physical rectangle. The rotation convention is `(∂y, −∂x)`. -/

open Set MeasureTheory Function
open scoped ContDiff

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace

noncomputable section

/-- The one-form `-w₂ dx + w₁ dy` depends linearly on the vector value. -/
def streamForm : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℝ Complex.imCLM).comp Complex.reCLM) -
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℝ Complex.reCLM).comp Complex.imCLM)

theorem streamForm_apply (v h : ℂ) :
    streamForm v h = h.im * v.re - h.re * v.im := rfl

private theorem expand_direction (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = v.re • L 1 + v.im • L Complex.I := by
  calc
    L v = L (v.re • (1 : ℂ) + v.im • Complex.I) := by
      congr 1
      apply Complex.ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem streamForm_symmetric {w : ℂ → ℂ} {z : ℂ}
    (hd : planarDivergence w z = 0) (u v : ℂ) :
    streamForm (fderiv ℝ w z u) v = streamForm (fderiv ℝ w z v) u := by
  let L := fderiv ℝ w z
  change (L 1).re + (L Complex.I).im = 0 at hd
  change streamForm (L u) v = streamForm (L v) u
  rw [streamForm_apply, streamForm_apply, expand_direction L u, expand_direction L v]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination (v.im * u.re - u.im * v.re) * hd

private theorem exists_potential {w : ℂ → ℂ} (hw : Differentiable ℝ w)
    (hd : ∀ z, planarDivergence w z = 0) :
    ∃ p : ℂ → ℝ, ∀ z, HasFDerivAt p (streamForm (w z)) z := by
  let form :=  streamForm ∘ w
  have hω (z : ℂ) : HasFDerivAt form (streamForm.comp (fderiv ℝ w z)) z :=
    streamForm.hasFDerivAt.comp z (hw z).hasFDerivAt
  obtain ⟨p, hp⟩ := (convex_univ : Convex ℝ (univ : Set ℂ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    («ω» := form) isOpen_univ (fun z _ => (hω z).differentiableAt.differentiableWithinAt)
    (fun z _ u v => by rw [(hω z).fderiv]; exact streamForm_symmetric (hd z) u v)
  exact ⟨p, fun z => hp z (mem_univ _)⟩

private theorem line_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨t,y⟩ : ℂ)) 1 x := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem line_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨x,t⟩ : ℂ)) Complex.I y := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem integrate_x {p : ℂ → ℝ} {w : ℂ → ℂ} (hw : Continuous w)
    (hp : ∀ z, HasFDerivAt p (streamForm (w z)) z) (x y : ℝ) :
    (∫ t in 0..x, -(w ⟨t,y⟩).im) = p ⟨x,y⟩ - p ⟨0,y⟩ := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => p ⟨t,y⟩)
  · intro t _
    simpa [Function.comp_def, streamForm_apply] using (hp ⟨t,y⟩).comp_hasDerivAt t (line_x t y)
  · apply Continuous.intervalIntegrable
    exact ((Complex.continuous_im.comp hw).comp (continuous_iff_continuousAt.mpr fun t => (line_x t y).continuousAt)).neg

private theorem integrate_y {p : ℂ → ℝ} {w : ℂ → ℂ} (hw : Continuous w)
    (hp : ∀ z, HasFDerivAt p (streamForm (w z)) z) (x y : ℝ) :
    (∫ t in 0..y, (w ⟨x,t⟩).re) = p ⟨x,y⟩ - p ⟨x,0⟩ := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => p ⟨x,t⟩)
  · intro t _
    simpa [Function.comp_def, streamForm_apply] using (hp ⟨x,t⟩).comp_hasDerivAt t (line_y x t)
  · apply Continuous.intervalIntegrable
    exact (Complex.continuous_re.comp hw).comp (continuous_iff_continuousAt.mpr fun t => (line_y x t).continuousAt)

/-- Vertical Fubini primitive of the horizontal component, anchored at the bottom edge. -/
def verticalPrimitive (w : ℂ → ℂ) (z : ℂ) : ℝ := ∫ t in 0..z.im, (w ⟨z.re,t⟩).re

/-- Vanishing bottom normal component makes the normalized primitive differentiate
to the full rotated one-form at every point of the plane. -/
theorem verticalPrimitive_hasFDerivAt {w : ℂ → ℂ} (hw : Differentiable ℝ w)
    (hd : ∀ z, planarDivergence w z = 0) (hb : ∀ x : ℝ, (w ⟨x,0⟩).im = 0) (z : ℂ) :
    HasFDerivAt (verticalPrimitive w) (streamForm (w z)) z := by
  obtain ⟨p, hp⟩ := exists_potential hw hd
  have hbottom (x : ℝ) := integrate_x hw.continuous hp x 0
  simp only [hb, neg_zero, intervalIntegral.integral_zero] at hbottom
  have heq : verticalPrimitive w = fun q => p q - p 0 := by
    funext q
    obtain ⟨x,y⟩ := q
    exact (integrate_y hw.continuous hp x y).trans (by rw [sub_eq_zero.mp (hbottom x).symm]; rfl)
  rw [heq]
  exact (hp z).sub_const _

/-- The open physical patch, whose complete boundary belongs to its exterior. -/
def patchInterior : Set ℂ := Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1

private theorem vanishes_outside {w : ℂ → ℂ} (hs : tsupport w ⊆ patchInterior)
    {z : ℂ} (hz : z ∉ patchInterior) : w z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))

private theorem bottom_zero {w : ℂ → ℂ} (hs : tsupport w ⊆ patchInterior) (x : ℝ) :
    (w ⟨x,0⟩).im = 0 := by
  rw [vanishes_outside hs (z := ⟨x,0⟩) (fun h => (lt_irrefl 0) h.2.1)]
  rfl

private theorem primitive_zero_column {w : ℂ → ℂ} {x : ℝ}
    (h : ∀ t : ℝ, w ⟨x,t⟩ = 0) (y : ℝ) : verticalPrimitive w ⟨x,y⟩ = 0 := by
  simp [verticalPrimitive, h]

private theorem primitive_zero_row {w : ℂ → ℂ} (hw : Differentiable ℝ w)
    (hd : ∀ z, planarDivergence w z = 0) (hs : tsupport w ⊆ patchInterior)
    {y : ℝ} (h : ∀ t : ℝ, w ⟨t,y⟩ = 0) (x : ℝ) : verticalPrimitive w ⟨x,y⟩ = 0 := by
  have left (t : ℝ) : w ⟨0,t⟩ = 0 :=
    vanishes_outside hs (fun hz => (lt_irrefl 0) hz.1.1)
  have hline := integrate_x hw.continuous
    (verticalPrimitive_hasFDerivAt hw hd (bottom_zero hs)) x y
  simpa [h, primitive_zero_column left] using hline.symm

/-- The primitive has no horizontal or vertical tail. Its topological support is contained
in the product of the two projections of the original compact support. -/
theorem verticalPrimitive_tsupport {w : ℂ → ℂ} (hw : Differentiable ℝ w)
    (hd : ∀ z, planarDivergence w z = 0) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ patchInterior) :
    tsupport (verticalPrimitive w) ⊆
      (Complex.re '' tsupport w) ×ℂ (Complex.im '' tsupport w) := by
  apply closure_minimal _ (((hc.image Complex.continuous_re).isClosed).reProdIm
    (hc.image Complex.continuous_im).isClosed)
  intro z hz
  constructor
  · by_contra hn
    have h (t : ℝ) : w ⟨z.re,t⟩ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn ⟨_, h, rfl⟩)
    exact hz (primitive_zero_column h z.im)
  · by_contra hn
    have h (t : ℝ) : w ⟨t,z.im⟩ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn ⟨_, h, rfl⟩)
    exact hz (primitive_zero_row hw hd hs h z.re)

/-- The physical stream stays compactly supported strictly inside the open rectangle,
including when the input meets more than one of the five cells. -/
theorem verticalPrimitive_compact_interior {w : ℂ → ℂ} (hw : Differentiable ℝ w)
    (hd : ∀ z, planarDivergence w z = 0) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ patchInterior) :
    HasCompactSupport (verticalPrimitive w) ∧ tsupport (verticalPrimitive w) ⊆ patchInterior := by
  have hb := verticalPrimitive_tsupport hw hd hc hs
  refine ⟨((hc.image Complex.continuous_re).reProdIm (hc.image Complex.continuous_im)).of_isClosed_subset
    (isClosed_tsupport _) hb, hb.trans ?_⟩
  intro z hz
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ := hz
  change z.re ∈ Ioo (0 : ℝ) 2 ∧ z.im ∈ Ioo (0 : ℝ) 1
  rw [← hax, ← hby]
  exact ⟨(hs ha).1, (hs hb).2⟩

/-- Smooth inputs give a smooth normalized stream on the entire plane. -/
theorem verticalPrimitive_contDiff {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hd : ∀ z, planarDivergence w z = 0) (hb : ∀ x : ℝ, (w ⟨x,0⟩).im = 0) :
    ContDiff ℝ ∞ (verticalPrimitive w) := by
  have h := verticalPrimitive_hasFDerivAt (hw.differentiable (by simp)) hd hb
  refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (h z).differentiableAt, ?_⟩
  simp_rw [funext (fun z => (h z).fderiv)]
  exact streamForm.contDiff.comp hw

open Reflection

/-- A single global stream vanishing off the open rectangle has all fifteen physical
trace equalities, including both atomic restrictions of the coarse–fine interface. -/
theorem constantState_mem_glued (u : Stream) (hu : ∀ z ∉ patchInterior, u.val z = 0) :
    (fun _ : Cell => u) ∈ Glued := by
  have left (t : ℝ) : u.val ⟨0,t⟩ = 0 := hu _ (fun h => (lt_irrefl 0) h.1.1)
  have right (t : ℝ) : u.val ⟨2,t⟩ = 0 := hu _ (fun h => (lt_irrefl 2) h.1.2)
  have bottom (t : ℝ) : u.val ⟨t,0⟩ = 0 := hu _ (fun h => (lt_irrefl 0) h.2.1)
  have top (t : ℝ) : u.val ⟨t,1⟩ = 0 := hu _ (fun h => (lt_irrefl 1) h.2.2)
  intro t _ j
  fin_cases j <;> first
    | exact left _
    | exact right _
    | exact bottom _
    | exact top _
    | exact sub_self (u.val _)

/-- Compactly supported smooth solenoidal fields have exactly the given vector as the
pointwise rotation of a glued state, with the prescribed explicit global stream. -/
theorem verticalPrimitive_glued {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hd : ∀ z, planarDivergence w z = 0) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ patchInterior) :
    ∃ u : Stream, u.val = verticalPrimitive w ∧ HasCompactSupport u.val ∧
      tsupport u.val ⊆ patchInterior ∧ (fun _ : Cell => u) ∈ Glued ∧ rot u = w := by
  have hb := bottom_zero hs
  have hw' := hw.differentiable (by simp)
  have hu := verticalPrimitive_contDiff hw hd hb
  let u : Stream := ⟨verticalPrimitive w, show ContDiff ℝ 1 _ from hu.of_le (by simp)⟩
  obtain ⟨huc, hus⟩ := verticalPrimitive_compact_interior hw' hd hc hs
  refine ⟨u, rfl, huc, hus, constantState_mem_glued _ (fun _ hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hus h))), ?_⟩
  funext z
  change (⟨_,_⟩ : ℂ) = _
  apply Complex.ext <;> simp [u, (verticalPrimitive_hasFDerivAt hw' hd hb z).fderiv,
    streamForm_apply]

/-- The broken L² class represented by a single such vector belongs already to the
unclosed image of the glued comparison map. -/
theorem mem_glued_image_of_solenoidal {v : Broken V} {w : ℂ → ℂ}
    (hv : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ z, planarDivergence w z = 0)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ patchInterior) : v ∈ Glued.map field := by
  obtain ⟨u, _, _, _, hg, hr⟩ := verticalPrimitive_glued hw hd hc hs
  refine Submodule.mem_map.mpr ⟨fun _ => u, hg, PiLp.ext fun i => ?_⟩
  apply Lp.ext
  have hm : MemLp (rot u) 2 (volume.restrict (square i).cell) :=
    (memLp_two_iff_integrable_sq_norm (rot_continuous u).aestronglyMeasurable).2
      ((square i).integrable_cell ((rot_continuous u).norm.pow 2).continuousOn)
  exact hm.coeFn_toLp.trans (hr ▸ (hv i).symm)

/-- Strong physical convergence of compact smooth solenoidal representatives suffices
for membership in the actual glued-curl closure. -/
theorem mem_gluedCurlClosure_of_solenoidal_approximation {v : Broken V}
    {vseq : ℕ → Broken V} {w : ℕ → ℂ → ℂ}
    (hlim : Filter.Tendsto vseq Filter.atTop (nhds v))
    (hrep : ∀ n i, (vseq n i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w n)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hd : ∀ n z, planarDivergence (w n) z = 0)
    (hc : ∀ n, HasCompactSupport (w n)) (hs : ∀ n, tsupport (w n) ⊆ patchInterior) :
    v ∈ PhysicalComparison.gluedCurlClosure := by
  exact (Glued.map field).isClosed_topologicalClosure.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => (Glued.map field).le_topologicalClosure
      (mem_glued_image_of_solenoidal (hrep n) (hw n) (hd n) (hc n) (hs n)))

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace
