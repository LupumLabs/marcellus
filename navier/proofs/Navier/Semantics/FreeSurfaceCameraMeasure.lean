import Navier.Semantics.FreeSurfacePhysicalFourierFinite
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Original camera mass, actual time marginal and spatial density admission. -/

namespace Navier.Semantics.FreeSurfaceCamera

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier
open scoped Topology NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure Camera (Ω : Type*) [MeasurableSpace Ω] (a b : ℝ) where
  original : Measure Ω
  finite : IsFiniteMeasure original
  positive : 0 < original.real univ
  time : Ω → ℝ
  hit : Ω → Horizontal
  time_measurable : Measurable time
  hit_measurable : Measurable hit
  time_inside : ∀ᵐ z ∂original, time z ∈ Icc a b
  beta : ℝ → ℝ≥0
  beta_measurable : Measurable beta
  beta_integrable : Integrable (fun t => (beta t : ℝ)) (Measure.map time original)
  density : Measure.map (fun z => (time z, hit z)) original ≤
    ((Measure.map time original).withDensity (fun t => (beta t : ℝ≥0∞))).prod area

namespace Camera
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b)

instance original_finite : IsFiniteMeasure c.original := c.finite

def mass : ℝ := c.original.real univ
def timeMarginal : Measure ℝ := Measure.map c.time c.original
def joint : Measure (ℝ × Horizontal) := Measure.map (fun z => (c.time z, c.hit z)) c.original
def weightedTime : Measure ℝ := c.timeMarginal.withDensity (fun t => (c.beta t : ℝ≥0∞))
def product : Measure (ℝ × Horizontal) := c.weightedTime.prod area

theorem mass_pos : 0 < c.mass := c.positive

instance time_finite : IsFiniteMeasure c.timeMarginal := by unfold timeMarginal; infer_instance

instance weightedTime_finite : IsFiniteMeasure c.weightedTime := by
  apply isFiniteMeasure_withDensity
  have finite := c.beta_integrable.hasFiniteIntegral
  simpa only [timeMarginal, hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal] using finite.ne

instance product_finite : IsFiniteMeasure c.product := by unfold product; infer_instance
instance joint_finite : IsFiniteMeasure c.joint := by unfold joint; infer_instance

theorem time_inside_ae : ∀ᵐ t ∂c.timeMarginal, t ∈ Icc a b := by
  exact (ae_map_iff c.time_measurable.aemeasurable measurableSet_Icc).mpr c.time_inside

theorem weightedTime_inside : ∀ᵐ t ∂c.weightedTime, t ∈ Icc a b :=
  withDensity_absolutelyContinuous _ _ c.time_inside_ae

theorem product_inside : ∀ᵐ z ∂c.product, z.1 ∈ Icc a b ∧ z.2 ∈ patch := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  exact c.weightedTime_inside.mono (fun _ h =>
    area_ae_patch.mono (fun _ hx => And.intro h hx))

theorem density_le : c.joint ≤ c.product := c.density

theorem weightedTime_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂c.weightedTime) = ∫ t, (c.beta t : ℝ) * f t ∂c.timeMarginal :=
  integral_withDensity_eq_integral_smul c.beta_measurable f

theorem joint_preserving : MeasurePreserving (fun z => (c.time z, c.hit z)) c.original c.joint :=
  ⟨c.time_measurable.prodMk c.hit_measurable, rfl⟩

end Camera

/-- Coverage keeps the original camera and its original denominator. -/
structure Coverage {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b) where
  retained : Measure Ω
  le_original : retained ≤ c.original

namespace Coverage
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {c : Camera Ω a b} (v : Coverage c)

instance retained_finite : IsFiniteMeasure v.retained :=
  ⟨lt_of_le_of_lt (v.le_original univ) (measure_lt_top c.original univ)⟩

def fraction : ℝ := v.retained.real univ / c.mass

theorem fraction_nonnegative : 0 ≤ v.fraction := div_nonneg ENNReal.toReal_nonneg c.mass_pos.le

def full (c : Camera Ω a b) : Coverage c := ⟨c.original, le_rfl⟩
def empty (c : Camera Ω a b) : Coverage c := ⟨0, bot_le⟩

end Coverage

section Restriction
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ ν : Measure A}

def restrictL2 (h : ν ≤ μ) : Lp E 2 μ →L[ℝ] Lp E 2 ν :=
  ({ toFun := fun f => ((Lp.memLp f).mono_measure h).toLp f
     map_add' := fun f g => by
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_measure h),
         MemLp.coeFn_toLp ((Lp.memLp f).mono_measure h),
         MemLp.coeFn_toLp ((Lp.memLp g).mono_measure h),
         Lp.coeFn_add (((Lp.memLp f).mono_measure h).toLp f)
           (((Lp.memLp g).mono_measure h).toLp g), (ae_mono h) (Lp.coeFn_add f g)]
         with z hsum hf hg hright hleft
       rw [hsum, hright, hleft]
       simp only [Pi.add_apply, hf, hg]
     map_smul' := fun r f => by
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (r • f)).mono_measure h),
         MemLp.coeFn_toLp ((Lp.memLp f).mono_measure h),
         Lp.coeFn_smul r (((Lp.memLp f).mono_measure h).toLp f),
         (ae_mono h) (Lp.coeFn_smul r f)] with z hnew hf hright hleft
       simp only [RingHom.id_apply]
       rw [hnew, hright, hleft]
       simp only [Pi.smul_apply, hf]
       }  : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν).mkContinuous 1 (fun f => by
    change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ 1 * ‖f‖
    simp only [one_mul]
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f h))

theorem restrictL2_ae (h : ν ≤ μ) (f : Lp E 2 μ) : restrictL2 h f =ᵐ[ν] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure h)

theorem restrictL2_norm (h : ν ≤ μ) (f : Lp E 2 μ) : ‖restrictL2 h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f h)

theorem restrictL2_toLp (h : ν ≤ μ) {f : A → E} (hf : MemLp f 2 μ) :
    restrictL2 h (hf.toLp f) = (hf.mono_measure h).toLp f := by
  apply Lp.ext
  filter_upwards [restrictL2_ae h (hf.toLp f),
    (ae_mono h) hf.coeFn_toLp, (hf.mono_measure h).coeFn_toLp] with z hx hy hz
  exact hx.trans (hy.trans hz.symm)

theorem restrictL2_self (f : Lp E 2 μ) : restrictL2 (le_refl μ) f = f := by
  apply Lp.ext
  exact restrictL2_ae _ f

theorem restrictL2_norm_of_eq (h : ν ≤ μ) (equal : ν = μ) (f : Lp E 2 μ) :
    ‖restrictL2 h f‖ = ‖f‖ := by
  subst ν
  rw [restrictL2_self]

end Restriction

def sample {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b) (v : Coverage c) :
    Lp SlopeVector 2 c.product →L[ℝ] Lp SlopeVector 2 v.retained :=
  (restrictL2 v.le_original).comp
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun z => (c.time z, c.hit z)) c.joint_preserving).toContinuousLinearMap.comp (restrictL2 c.density_le))

theorem sample_norm {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (v : Coverage c) (f : Lp SlopeVector 2 c.product) :
    ‖sample c v f‖ ≤ ‖f‖ := by
  exact (restrictL2_norm v.le_original _).trans
    ((Lp.norm_compMeasurePreserving _ c.joint_preserving).le.trans (restrictL2_norm c.density_le f))

theorem sample_full_norm {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (exactDensity : c.joint = c.product) (f : Lp SlopeVector 2 c.product) :
    ‖sample c (Coverage.full c) f‖ = ‖f‖ := by
  change ‖restrictL2 (le_refl c.original)
    (Lp.compMeasurePreserving (fun z => (c.time z, c.hit z)) c.joint_preserving
      (restrictL2 c.density_le f))‖ = _
  rw [restrictL2_self, Lp.norm_compMeasurePreserving]
  exact restrictL2_norm_of_eq c.density_le exactDensity f

theorem sample_ae {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (v : Coverage c) (f : Lp SlopeVector 2 c.product) :
    sample c v f =ᵐ[v.retained] fun z => f (c.time z, c.hit z) := by
  have pull := Lp.coeFn_compMeasurePreserving (restrictL2 c.density_le f) c.joint_preserving
  have same := c.joint_preserving.quasiMeasurePreserving.tendsto_ae.eventually (restrictL2_ae c.density_le f)
  filter_upwards [restrictL2_ae v.le_original
    (Lp.compMeasurePreserving (fun z => (c.time z, c.hit z)) c.joint_preserving
      (restrictL2 c.density_le f)), (ae_mono v.le_original) pull,
    (ae_mono v.le_original) same] with z hx hy hz
  exact hx.trans (hy.trans hz)

theorem sample_toLp {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (v : Coverage c) {F : ℝ × Horizontal → SlopeVector}
    (hF : MemLp F 2 c.product) :
    sample c v (hF.toLp F) =
      (((hF.mono_measure c.density_le).comp_measurePreserving c.joint_preserving).mono_measure v.le_original).toLp (fun z => F (c.time z, c.hit z)) := by
  change restrictL2 v.le_original
    (Lp.compMeasurePreserving (fun z => (c.time z, c.hit z)) c.joint_preserving
      (restrictL2 c.density_le (hF.toLp F))) = _
  rw [restrictL2_toLp, Lp.toLp_compMeasurePreserving, restrictL2_toLp]
  apply MemLp.toLp_congr
  exact EventuallyEq.rfl

theorem sample_restrict {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (v : Coverage c) (F : Lp SlopeVector 2 c.product) :
    sample c v F = restrictL2 v.le_original (sample c (Coverage.full c) F) := by
  apply Lp.ext
  filter_upwards [sample_ae c v F, restrictL2_ae v.le_original (sample c (Coverage.full c) F),
    (ae_mono v.le_original) (sample_ae c (Coverage.full c) F)] with z hz hr hf
  exact hz.trans (hr.trans hf).symm

instance physical_area_noAtoms : NoAtoms area := by
  have axis : NoAtoms axisMeasure := ⟨fun x => by
    simp only [axisMeasure, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x)]
    rw [measure_mono_null inter_subset_left (measure_singleton x), smul_zero]⟩
  letI := axis
  unfold area
  infer_instance

theorem spatial_atom_zero {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (x : Horizontal) : c.original {z | c.hit z = x} = 0 := by
  have zeroProduct : c.product (univ ×ˢ {x}) = 0 := by
    simp only [Camera.product, Measure.prod_prod, measure_singleton, mul_zero]
  have zeroJoint : c.joint (univ ×ˢ {x}) = 0 :=
    le_antisymm ((c.density_le (univ ×ˢ {x})).trans zeroProduct.le) bot_le
  have preimage : (fun z => (c.time z, c.hit z)) ⁻¹' (univ ×ˢ {x}) = {z | c.hit z = x} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and, mem_setOf_eq]
  rw [Camera.joint, Measure.map_apply (c.time_measurable.prodMk c.hit_measurable)
    (MeasurableSet.univ.prod (measurableSet_singleton x)), preimage] at zeroJoint
  exact zeroJoint

theorem pullback_ae {Ω E : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (v : Coverage c) {F G : ℝ × Horizontal → E}
    (equal : F =ᵐ[c.product] G) :
    (fun z => F (c.time z, c.hit z)) =ᵐ[v.retained] fun z => G (c.time z, c.hit z) :=
  (ae_mono v.le_original) (c.joint_preserving.quasiMeasurePreserving.tendsto_ae.eventually
    ((ae_mono c.density_le) equal))

end
end Navier.Semantics.FreeSurfaceCamera
