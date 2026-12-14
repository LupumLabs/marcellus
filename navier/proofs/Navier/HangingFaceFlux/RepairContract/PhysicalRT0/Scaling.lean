import Navier.HangingFaceFlux.RepairContract.PhysicalRT0
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transport of the normalized split by an arbitrary translation and positive uniform scale.
Physical flux values are composed with the inverse chart. Area scales by `s²`,
normal values are preserved, and the physical source scales by `1/s`. -/

open MeasureTheory Set InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field box lo hi)
open FrozenTrace (Square gradient dot)

noncomputable section

structure Frame where
  origin : ℂ
  scale : ℝ
  positive : 0 < scale

namespace Frame

variable (r : Frame)

/-- Dyadic copies use `level = 0` for a translated unit parent. -/
def dyadic (origin : ℂ) (level : ℕ) : Frame := ⟨origin, (1/2 : ℝ)^level, by positivity⟩

def chart : ℂ ≃ₜ ℂ where
  toFun x := r.origin + r.scale • x
  invFun y := r.scale⁻¹ • (-r.origin+y)
  left_inv x := by simp [r.positive.ne']
  right_inv y := by simp [r.positive.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def x (a : ℝ) : ℝ := r.origin.re + r.scale * a
def y (a : ℝ) : ℝ := r.origin.im + r.scale * a

def worldBox (c : Child) : Square :=
  ⟨r.x (lo c.1), r.y (lo c.2), r.scale/2, half_pos r.positive⟩

private theorem chart_coords (z : ℂ) : r.chart z = ⟨r.x z.re, r.y z.im⟩ := by
  apply Complex.ext <;> simp [chart, x, y]

private theorem world_right (c : Child) : (r.worldBox c).right = r.x (hi c.1) := by
  unfold Square.right worldBox x hi; ring
private theorem world_top (c : Child) : (r.worldBox c).top = r.y (hi c.2) := by
  unfold Square.top worldBox y hi; ring

theorem chart_mem (c : Child) (z : ℂ) : r.chart z ∈ (r.worldBox c).cell ↔ z ∈ (box c).cell := by
  rw [r.chart_coords]
  change ((r.x (lo c.1) < r.x z.re ∧ r.x z.re ≤ (r.worldBox c).right) ∧
      r.y (lo c.2) < r.y z.im ∧ r.y z.im ≤ (r.worldBox c).top) ↔ _
  rw [world_right, world_top]
  simp only [x, y, add_lt_add_iff_left, add_le_add_iff_left, mul_lt_mul_iff_right₀ r.positive,
    mul_le_mul_iff_right₀ r.positive]
  rfl

private theorem map_chart : Measure.map r.chart (volume : Measure ℂ) =
    ENNReal.ofReal (r.scale^2)⁻¹ • volume := by
  change Measure.map ((r.origin + ·) ∘ (r.scale • ·)) (volume : Measure ℂ) = _
  rw [← Measure.map_map (by fun_prop : Measurable (r.origin + ·)) (by fun_prop : Measurable (r.scale • · : ℂ → ℂ)),
    Measure.map_addHaar_smul volume r.positive.ne', Measure.map_smul, (measurePreserving_add_left volume r.origin).map_eq]
  rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.2 (sq_pos_of_pos r.positive))]

private theorem map_inverse : Measure.map r.chart.symm (volume : Measure ℂ) =
    ENNReal.ofReal (r.scale^2) • volume := by
  change Measure.map ((r.scale⁻¹ • ·) ∘ (-r.origin + ·)) (volume : Measure ℂ) = _
  rw [← Measure.map_map (by fun_prop : Measurable (r.scale⁻¹ • · : ℂ → ℂ)) (by fun_prop : Measurable (-r.origin + ·)),
    (measurePreserving_add_left volume (-r.origin)).map_eq, Measure.map_addHaar_smul volume (inv_ne_zero r.positive.ne'),
    Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _)]

private theorem preimage_cell (c : Child) : r.chart ⁻¹' (r.worldBox c).cell = (box c).cell := by
  ext z; exact r.chart_mem c z
private theorem inverse_preimage_cell (c : Child) : r.chart.symm ⁻¹' (box c).cell = (r.worldBox c).cell := by
  ext w; simpa using (r.chart_mem c (r.chart.symm w)).symm

private theorem map_chart_cell (c : Child) : Measure.map r.chart (volume.restrict (box c).cell) =
    ENNReal.ofReal (r.scale^2)⁻¹ • volume.restrict (r.worldBox c).cell := by
  have h := r.chart.toMeasurableEquiv.restrict_map volume (r.worldBox c).cell
  change (Measure.map r.chart volume).restrict _ = Measure.map r.chart (volume.restrict (r.chart ⁻¹' _)) at h
  rw [r.preimage_cell, r.map_chart, Measure.restrict_smul] at h
  exact h.symm

private theorem map_inverse_cell (c : Child) : Measure.map r.chart.symm (volume.restrict (r.worldBox c).cell) =
    ENNReal.ofReal (r.scale^2) • volume.restrict (box c).cell := by
  have h := r.chart.symm.toMeasurableEquiv.restrict_map volume (box c).cell
  change (Measure.map r.chart.symm volume).restrict _ = Measure.map r.chart.symm (volume.restrict (r.chart.symm ⁻¹' _)) at h
  rw [r.inverse_preimage_cell, r.map_inverse, Measure.restrict_smul] at h
  exact h.symm

/-- Change of variables for the actual Lebesgue integral on each translated square. -/
theorem integral_world (c : Child) (f : ℂ → ℝ) : (∫ z in (r.worldBox c).cell, f z) =
    r.scale^2 * ∫ z in (box c).cell, f (r.chart z) := by
  have h := r.chart.symm.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume.restrict (r.worldBox c).cell) (fun z => f (r.chart z))
  change (∫ z, f (r.chart z) ∂Measure.map r.chart.symm (volume.restrict (r.worldBox c).cell)) =
    ∫ z in (r.worldBox c).cell, f (r.chart (r.chart.symm z)) at h
  simpa only [r.map_inverse_cell, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
    Homeomorph.apply_symm_apply] using h.symm

abbrev WorldField := PiLp 2 (fun c : Child => Lp ℂ 2 (volume.restrict (r.worldBox c).cell))

private theorem pushMem (v : Field) (c : Child) :
    MemLp ((v c : ℂ → ℂ) ∘ r.chart.symm) 2 (volume.restrict (r.worldBox c).cell) :=
  r.chart.symm.toMeasurableEquiv.memLp_map_measure_iff.1 (by
    change MemLp _ _ (Measure.map r.chart.symm _)
    rw [r.map_inverse_cell]
    exact (Lp.memLp _).smul_measure ENNReal.ofReal_ne_top)

private theorem pullMem (w : r.WorldField) (c : Child) :
    MemLp ((w c : ℂ → ℂ) ∘ r.chart) 2 (volume.restrict (box c).cell) :=
  r.chart.toMeasurableEquiv.memLp_map_measure_iff.1 (by
    change MemLp _ _ (Measure.map r.chart _)
    rw [r.map_chart_cell]
    exact (Lp.memLp _).smul_measure ENNReal.ofReal_ne_top)

/-- Flux evaluation on the physical boxes, with its true physical L² equivalence relation. -/
def push (v : Field) : r.WorldField := WithLp.toLp 2 fun c => (r.pushMem v c).toLp _

def pull (w : r.WorldField) : Field := WithLp.toLp 2 fun c => (r.pullMem w c).toLp _

theorem push_ae (v : Field) (c : Child) : (r.push v c : ℂ → ℂ) =ᵐ[volume.restrict (r.worldBox c).cell]
    (v c : ℂ → ℂ) ∘ r.chart.symm := (r.pushMem v c).coeFn_toLp

theorem pull_ae (w : r.WorldField) (c : Child) : (r.pull w c : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell]
    (w c : ℂ → ℂ) ∘ r.chart := (r.pullMem w c).coeFn_toLp

private theorem ae_comp_chart (c : Child) {P : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict (r.worldBox c).cell, P z) :
    ∀ᵐ z ∂volume.restrict (box c).cell, P (r.chart z) := by
  apply r.chart.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ z ∂Measure.map r.chart _, P z
  rw [r.map_chart_cell]
  exact Measure.ae_smul_measure h _

private theorem ae_comp_inverse (c : Child) {P : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict (box c).cell, P z) :
    ∀ᵐ z ∂volume.restrict (r.worldBox c).cell, P (r.chart.symm z) := by
  apply r.chart.symm.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ z ∂Measure.map r.chart.symm _, P z
  rw [r.map_inverse_cell]
  exact Measure.ae_smul_measure h _

theorem pull_push (v : Field) : r.pull (r.push v) = v := by
  apply PiLp.ext; intro c; apply Lp.ext
  filter_upwards [r.pull_ae (r.push v) c, r.ae_comp_chart c (r.push_ae v c)] with z h h'
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using h.trans h'

theorem push_pull (w : r.WorldField) : r.push (r.pull w) = w := by
  apply PiLp.ext; intro c; apply Lp.ext
  filter_upwards [r.push_ae (r.pull w) c, r.ae_comp_inverse c (r.pull_ae w c)] with z h h'
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using h.trans h'

private theorem world_norm_sq (v w : r.WorldField) : ‖v-w‖^2 =
    ∑ c, ∫ z in (r.worldBox c).cell, ‖v c z-w c z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro c _; rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (v c) (w c)] with z h
  change inner ℝ ((v c-w c : Lp ℂ 2 _) z) ((v c-w c : Lp ℂ 2 _) z) = _
  rw [h, Pi.sub_apply, real_inner_self_eq_norm_sq]

/-- Ordinary composition multiplies every physical L² discrepancy by the positive side scale. -/
theorem push_distance (u v : Field) : ‖r.push u-r.push v‖ = r.scale*‖u-v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg r.positive.le (norm_nonneg _))).1
  rw [r.world_norm_sq, mul_pow, physical_mismatch_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [r.integral_world]
  congr 1
  apply integral_congr_ae
  filter_upwards [r.ae_comp_chart c (r.push_ae u c), r.ae_comp_chart c (r.push_ae v c)] with z hu hv
  simp only [hu, hv, Function.comp_apply, Homeomorph.symm_apply_apply]

/-- Original data recovered from physical sources and coordinate-normal values. -/
def referenceData (d : Data) : Data := {d with source c := r.scale * d.source c}

/-- Physical RT₀ polynomial on a translated/rescaled child. -/
def worldPiece (u : Coeff) (c : Child) (w : ℂ) : ℂ := fluxPiece u c (r.chart.symm w)

theorem push_flux_ae (u : Coeff) (c : Child) : (r.push (fluxField u) c : ℂ → ℂ)
    =ᵐ[volume.restrict (r.worldBox c).cell] r.worldPiece u c := by
  have h : (fluxField u c : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell] fluxPiece u c :=
    TargetGap.field_ae (fluxPiece u) (fun d => (fluxPiece_smooth u d).continuous) c
  filter_upwards [r.push_ae (fluxField u) c, r.ae_comp_inverse c h] with z hz hf
  exact hz.trans hf

theorem worldPiece_chart (u : Coeff) (c : Child) (z : ℂ) :
    r.worldPiece u c (r.chart z) = fluxPiece u c z := by simp [worldPiece]

theorem world_divergence (u : Coeff) (c : Child) (z : ℂ) :
    planarDivergence (r.worldPiece u c) z = FiniteComparison.SplitRT0.cellDivergence u c.1 c.2 / r.scale := by
  have dinv := ((hasFDerivAt_id (𝕜 := ℝ) z).const_add (-r.origin)).const_smul r.scale⁻¹
  change HasFDerivAt r.chart.symm _ z at dinv
  have h := ((fluxPiece_smooth u c).differentiable one_ne_zero (r.chart.symm z)).hasFDerivAt.comp z dinv
  change HasFDerivAt (r.worldPiece u c) _ z at h
  rw [← physical_divergence u c (r.chart.symm z)]
  simp [planarDivergence, h.fderiv, smul_apply, div_eq_inv_mul]
  field_simp [r.positive.ne']

/-- Transported face polynomials are exact at every tangential coordinate. -/
theorem world_faces (u : Coeff) (c : Child) (a : ℝ) :
    (r.worldPiece u c ⟨r.x (lo c.1),r.y a⟩).re = FiniteComparison.SplitRT0.horizontalComponent u c.1 c.2 (-1) ∧
    (r.worldPiece u c ⟨r.x (hi c.1),r.y a⟩).re = FiniteComparison.SplitRT0.horizontalComponent u c.1 c.2 1 ∧
    (r.worldPiece u c ⟨r.x a,r.y (lo c.2)⟩).im = FiniteComparison.SplitRT0.verticalComponent u c.1 c.2 (-1) ∧
    (r.worldPiece u c ⟨r.x a,r.y (hi c.2)⟩).im = FiniteComparison.SplitRT0.verticalComponent u c.1 c.2 1 := by
  have eqw (x y : ℝ) : (⟨r.x x, r.y y⟩ : ℂ) = r.chart ⟨x,y⟩ := (r.chart_coords ⟨x,y⟩).symm
  simp only [eqw, worldPiece_chart]
  exact ⟨(x_faces u c a).1, (x_faces u c a).2, y_faces u c a⟩

/-- Actual RT₀ strong admissibility in the translated boxes. Multiplying a physical
source by `scale` gives precisely the normalized source; trace values are unchanged. -/
def WorldDiscrete (d : Data) (w : r.WorldField) : Prop :=
  ∃ u, Admits (r.referenceData d) u ∧ w = r.push (fluxField u)

private theorem discrete_push (d : Data) (v : Field) :
    r.WorldDiscrete d (r.push v) ↔ DiscreteFeasible (r.referenceData d) v := by
  constructor
  · rintro ⟨u,h,he⟩
    exact ⟨u,h, by simpa only [pull_push] using congrArg r.pull he⟩
  · rintro ⟨u,h,rfl⟩; exact ⟨u,h,rfl⟩

/-- Signed exterior work minus source work, integrated on the true physical segments and cells. -/
def worldWork (d : Data) (φ : ℂ → ℝ) : ℝ :=
  (∑ j, ((∫ y in r.y (lo j)..r.y (hi j), φ ⟨r.x 1,y⟩) * d.east j -
         (∫ y in r.y (lo j)..r.y (hi j), φ ⟨r.x 0,y⟩) * d.west j)) +
  (∑ i, ((∫ x in r.x (lo i)..r.x (hi i), φ ⟨x,r.y 1⟩) * d.north i -
         (∫ x in r.x (lo i)..r.x (hi i), φ ⟨x,r.y 0⟩) * d.south i)) -
  ∑ c, ∫ z in (r.worldBox c).cell, φ z * d.source c

private theorem integral_axis (b l h : ℝ) (f : ℝ → ℝ) :
    (∫ t in b+r.scale*l..b+r.scale*h, f t) = r.scale*∫ t in l..h, f (b+r.scale*t) := by
  simpa only [smul_eq_mul, add_comm b] using
    (intervalIntegral.smul_integral_comp_mul_add (a := l) (b := h) f r.scale b).symm

theorem worldWork_eq (d : Data) (φ : ℂ → ℝ) :
    r.worldWork d φ = r.scale*weakWork (r.referenceData d) (φ ∘ r.chart) := by
  have vx (a : ℝ) (j : Fin 2) : (∫ y in r.y (lo j)..r.y (hi j), φ ⟨r.x a,y⟩) =
      r.scale * verticalTest (φ ∘ r.chart) a j := by
    rw [verticalTest]; simp only [Function.comp_apply, r.chart_coords]
    exact r.integral_axis r.origin.im _ _ (fun y => φ ⟨r.x a,y⟩)
  have vy (a : ℝ) (i : Fin 2) : (∫ x in r.x (lo i)..r.x (hi i), φ ⟨x,r.y a⟩) =
      r.scale * horizontalTest (φ ∘ r.chart) a i := by
    rw [horizontalTest]; simp only [Function.comp_apply, r.chart_coords]
    exact r.integral_axis r.origin.re _ _ (fun x => φ ⟨x,r.y a⟩)
  have vol (c : Child) : (∫ z in (r.worldBox c).cell, φ z*d.source c) =
      r.scale * ∫ z in (box c).cell, (φ ∘ r.chart) z * (r.referenceData d).source c := by
    rw [r.integral_world, integral_mul_const, integral_mul_const]
    dsimp [referenceData]
    ring
  simp only [worldWork, weakWork, vx, vy, vol, referenceData, Finset.mul_sum, mul_add, mul_sub, mul_assoc]

/-- The physical weak equations independently test all C¹ scalars on the world patch. -/
def WorldContinuous (d : Data) (v : r.WorldField) : Prop :=
  ∀ (φ : ℂ → ℝ), ContDiff ℝ 1 φ →
    (∑ c, ∫ z in (r.worldBox c).cell, dot (gradient φ z) (v c z)) = r.worldWork d φ

private theorem chart_smooth : ContDiff ℝ 1 r.chart := by
  change ContDiff ℝ 1 (fun z : ℂ => r.origin + r.scale • z); fun_prop
private theorem inverse_smooth : ContDiff ℝ 1 r.chart.symm := by
  change ContDiff ℝ 1 (fun z : ℂ => r.scale⁻¹ • (-r.origin+z)); fun_prop

theorem gradient_chart (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : ℂ) :
    gradient (φ ∘ r.chart) z = r.scale • gradient φ (r.chart z) := by
  have da := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r.scale).const_add r.origin
  change HasFDerivAt r.chart _ z at da
  have h := (hφ.differentiable one_ne_zero _).hasFDerivAt.comp z da
  apply Complex.ext <;> simp [gradient, h.fderiv, smul_apply]

private theorem normalized_pairing (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (v : Field) :
    inner ℝ (TargetGap.gradientField φ hφ) v = ∑ c, ∫ z in (box c).cell, dot (gradient φ z) (v c z) := by
  rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro c _; rw [L2.inner_def]
  apply integral_congr_ae
  have he : (TargetGap.gradientField φ hφ c : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell] gradient φ := TargetGap.field_ae _ _ _
  filter_upwards [he] with z hz
  rw [hz]; simp [dot, Complex.inner, Complex.mul_re, mul_comm]

private theorem work_pairing (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (v : Field) :
    (∑ c, ∫ z in (r.worldBox c).cell, dot (gradient φ z) (r.push v c z)) =
    r.scale * inner ℝ (TargetGap.gradientField (φ ∘ r.chart) (hφ.comp r.chart_smooth)) v := by
  rw [normalized_pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [r.integral_world, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [r.ae_comp_chart c (r.push_ae v c)] with z hv
  rw [hv, Function.comp_apply, Homeomorph.symm_apply_apply, r.gradient_chart φ hφ]
  simp [dot]; ring

theorem continuous_push (d : Data) (v : Field) :
    r.WorldContinuous d (r.push v) ↔ ContinuousFeasible (r.referenceData d) v := by
  constructor
  · intro h φ hφ
    let ψ := φ ∘ r.chart.symm
    have hs : ContDiff ℝ 1 ψ := hφ.comp r.inverse_smooth
    have eqp : ψ ∘ r.chart = φ := by funext z; simp [ψ]
    have hh := h ψ hs
    rw [r.work_pairing ψ hs v, r.worldWork_eq] at hh
    exact mul_left_cancel₀ r.positive.ne' (by simpa only [eqp] using hh)
  · intro h φ hφ
    rw [r.work_pairing φ hφ v, r.worldWork_eq, h]

/-- The scale factor cancels in the comparison for actual measured world fields. -/
theorem world_comparison {d : Data} {a : Coeff} (ha : Admits (r.referenceData d) a) (q : r.WorldField)
    (hq : r.pull q-fluxField a ∈ brokenSpace) :
    ∃ td tc : r.WorldField, r.WorldDiscrete d td ∧ r.WorldContinuous d tc ∧
      (∀ w, r.WorldDiscrete d w → ‖q-td‖ ≤ ‖q-w‖) ∧
      (∀ w, r.WorldContinuous d w → ‖q-tc‖ ≤ ‖q-w‖) ∧
      ‖q-td‖ ≤ Real.sqrt 2 * ‖q-tc‖ ∧ (‖q-td‖ = 0 ↔ ‖q-tc‖ = 0) := by
  let v := r.pull q
  have hq' : r.push v = q := r.push_pull q
  obtain ⟨hd,hc,hcomp,hzero⟩ := physical_comparison ha hq
  refine ⟨r.push (discreteMin a v), r.push (continuousMin a v), (r.discrete_push _ _).2 hd.1,
    (r.continuous_push _ _).2 hc.1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hn := (r.discrete_push d (r.pull w)).1 (by simpa only [push_pull] using hw)
    rw [← hq', ← r.push_pull w, r.push_distance, r.push_distance]
    exact mul_le_mul_of_nonneg_left (hd.2 _ hn) r.positive.le
  · intro w hw
    have hn := (r.continuous_push d (r.pull w)).1 (by simpa only [push_pull] using hw)
    rw [← hq', ← r.push_pull w, r.push_distance, r.push_distance]
    exact mul_le_mul_of_nonneg_left (hc.2 _ hn) r.positive.le
  · rw [← hq', r.push_distance, r.push_distance, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcomp r.positive.le
  · rw [← hq', r.push_distance, r.push_distance]
    simpa only [mul_eq_zero, r.positive.ne', false_or] using hzero

end Frame
end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
