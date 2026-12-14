import Max.Whitney.WhitneyPatchWeakCurl
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Almost-everywhere assembly on a finite union of physical cells. -/

namespace Max.WhitneyPatchMeshAssembly

open MeasureTheory Set TetrahedronMoments
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {C : Type*}

def domain (cell : C → Set Point) : Set Point := ⋃ c, cell c

/-- Cell overlaps of measure zero can use either member's value. -/
def assemble {V : Type*} [Zero V] (cell : C → Set Point) (pieces : C → Point → V) (p : Point) : V :=
  if hp : p ∈ domain cell then pieces (Classical.choose (mem_iUnion.mp hp)) p else 0

variable [Fintype C]

theorem partition (cell : C → Set Point) (measurable : ∀ c, MeasurableSet (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b)) :
    volume.restrict (domain cell) = ∑ c, volume.restrict (cell c) := by
  unfold domain
  rw [Measure.restrict_iUnion_ae disjoint (fun c => (measurable c).nullMeasurableSet),
    Measure.sum_fintype]

theorem assemble_agrees {V : Type*} [Zero V] (cell : C → Set Point)
    (measurable : ∀ c, MeasurableSet (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (pieces : C → Point → V) (i : C) :
    assemble cell pieces =ᵐ[volume.restrict (cell i)] pieces i := by
  have unique : ∀ᵐ p ∂volume.restrict (cell i), ∀ j : C, p ∈ cell j → j = i := by
    apply ae_all_iff.mpr
    intro j
    by_cases eq : j = i
    · exact ae_of_all _ fun _ _ => eq
    have null : volume.restrict (cell i) (cell j) = 0 := by
      rw [Measure.restrict_apply (measurable j)]
      exact (disjoint eq).eq
    exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun _ hn hj => (hn hj).elim
  filter_upwards [ae_restrict_mem (measurable i), unique] with p hi only
  have hp : p ∈ domain cell := mem_iUnion.mpr ⟨i, hi⟩
  rw [assemble, dif_pos hp, only _ (Classical.choose_spec (mem_iUnion.mp hp))]

/-- One scalar integral over the union, evaluated using its cell restrictions. -/
theorem integral_cells (cell : C → Set Point) (measurable : ∀ c, MeasurableSet (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (f : Point → ℝ) (pieces : C → Point → ℝ) (int : ∀ c, IntegrableOn (pieces c) (cell c))
    (agrees : ∀ c, f =ᵐ[volume.restrict (cell c)] pieces c) :
    IntegrableOn f (domain cell) ∧
      (∫ p in domain cell, f p) = ∑ c, ∫ p in cell c, pieces c p := by
  have each : ∀ c ∈ (Finset.univ : Finset C), IntegrableOn f (cell c) :=
    fun c _ => (int c).congr (agrees c).symm
  change Integrable f (volume.restrict (domain cell)) ∧ _
  rw [partition cell measurable disjoint]
  refine ⟨integrable_finsetSum_measure.mpr each, ?_⟩
  rw [integral_finsetSum_measure each]
  exact Finset.sum_congr rfl fun c _ => integral_congr_ae (agrees c)

/-- Every component of the assembled field and its cellwise curl is square
integrable when its local representative is continuous on each compact cell. -/
theorem assembled_component_square (cell : C → Set Point) (compact : ∀ c, IsCompact (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (pieces : C → Point → (Fin 3 → ℝ)) (cont : ∀ c, Continuous (pieces c)) (i : Fin 3) :
    IntegrableOn (fun p => (assemble cell pieces p i) ^ 2) (domain cell) := by
  have measurable := fun c => (compact c).measurableSet
  apply (integral_cells cell measurable disjoint _ (fun c p => (pieces c p i) ^ 2) ?_ ?_).1
  · intro c
    exact (((continuous_apply i).comp (cont c)).pow 2).continuousOn.integrableOn_compact (compact c)
  · intro c
    exact (assemble_agrees cell measurable disjoint pieces c).mono fun p hp =>
      congrArg (fun v => (v i) ^ 2) hp

private theorem assembled_memLp (cell : C → Set Point) (compact : ∀ c, IsCompact (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (pieces : C → Point → (Fin 3 → ℝ)) (cont : ∀ c, Continuous (pieces c)) :
    MemLp (assemble cell pieces) 2 (volume.restrict (domain cell)) := by
  apply MemLp.of_eval
  intro i
  have measurable c := (compact c).measurableSet
  have component : AEStronglyMeasurable (fun p => assemble cell pieces p i)
      (volume.restrict (domain cell)) := by
    rw [partition cell measurable disjoint, ← Measure.sum_fintype]
    exact aestronglyMeasurable_sum_measure_iff.mpr fun c =>
      ((continuous_apply i).comp (cont c)).aestronglyMeasurable.congr
        ((assemble_agrees cell measurable disjoint pieces c).symm.mono fun _ eq => congrFun eq i)
  exact (memLp_two_iff_integrable_sq component).2
    (assembled_component_square cell compact disjoint pieces cont i)

open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalCurl WhitneyPatchWeakCurl

/-- The cell restrictions of one assembled dot product, with the boundary values immaterial. -/
theorem assembled_pairing (cell : C → Set Point) (compact : ∀ c, IsCompact (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (left right : C → Point → Vec) (lc : ∀ c, Continuous (left c)) (rc : ∀ c, Continuous (right c)) :
    (∫ p in domain cell, assemble cell left p ⬝ᵥ assemble cell right p) =
      ∑ c, ∫ p in cell c, left c p ⬝ᵥ right c p := by
  have meas := fun c => (compact c).measurableSet
  apply (integral_cells cell meas disjoint _ (fun c p => left c p ⬝ᵥ right c p) ?_ ?_).2
  · intro c
    exact (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp (lc c)).mul
      ((continuous_apply k).comp (rc c))).continuousOn.integrableOn_compact (compact c)
  · intro c
    filter_upwards [assemble_agrees cell meas disjoint left c, assemble_agrees cell meas disjoint right c]
      with p hl hr
    exact congrArg₂ dotProduct hl hr

variable {E : Type*} {cells : C → Tet} (frame : Frame cells E) (h : ℝ)

/-- The same geometric partition supplies both volume integrals and weak interface cancellation. -/
structure CertifiedMesh where
  facets : FacetCertificate frame h
  disjoint : Pairwise fun a b => AEDisjoint volume (cellDomain (cells a) h) (cellDomain (cells b) h)

omit [Fintype C] in
theorem cellDomain_disjoint {a b : Tet} (hh : 0 < h) (disjoint : AEDisjoint volume (carrier a) (carrier b)) :
    AEDisjoint volume (cellDomain a h) (cellDomain b h) := by
  have injective : Function.Injective (fun p : Point => h • p) :=
    (LinearEquiv.smulOfNeZero ℝ Point h hh.ne').injective
  simp only [AEDisjoint, cellDomain, ← Set.image_inter injective]
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  open scoped Pointwise in
    change volume (h • (carrier a ∩ carrier b)) = 0
  rw [Measure.addHaar_smul_of_nonneg volume hh.le, disjoint.eq, mul_zero]

variable [Fintype E]

/-- Cell formula in physical metres, with coefficients in the shared directed edge frame. -/
def cellField (x : E → ℝ) (c : C) : Point → Vec := scaledForm h (frame.field c x)

/-- One physical field on the finite cell union. -/
def field (x : E → ℝ) : Point → Vec :=
  assemble (fun c => cellDomain (cells c) h) (cellField frame h x)

/-- Piecewise classical curl assembled on the same domain as the field. -/
def fieldCurl (x : E → ℝ) : Point → Vec :=
  assemble (fun c => cellDomain (cells c) h) (fun c => curl (cellField frame h x c))

omit [Fintype C] in
theorem continuous_cellField (x : E → ℝ) (c : C) : Continuous (cellField frame h x c) :=
  continuous_pi fun k => (smooth_field frame h x c k).continuous

omit [Fintype C] in
theorem continuous_cellCurl (x : E → ℝ) (c : C) : Continuous (curl (cellField frame h x c)) :=
  continuous_pi fun k => by
    simp only [cellField, field_curl]
    exact continuous_const

/-- Square-integrable weak curl against scalar tests supported in the mesh interior.
The test and its derivatives vanish away from the support. -/
def HasWeakCurl (region : Set Point) (F G : Point → Vec) : Prop :=
  (MemLp F 2 (volume.restrict region) ∧ MemLp G 2 (volume.restrict region)) ∧
  ∀ (a b : Fin 3) (ψ : Point → ℝ), ContDiff ℝ 1 ψ → tsupport ψ ⊆ interior region →
    (∫ p in region, F p a * scalarPartial ψ b p - F p b * scalarPartial ψ a p) =
      ∫ p in region, curlPair a b (G p) * ψ p

/-- The single assembled field has the assembled cell curls as its weak curl. -/
theorem CertifiedMesh.hasWeakCurl (mesh : CertifiedMesh frame h) (x : E → ℝ) :
    HasWeakCurl (meshDomain cells h) (field frame h x) (fieldCurl frame h x) := by
  let cell (c : C) := cellDomain (cells c) h
  have compact (c : C) : IsCompact (cell c) := cell_compact (cells c) h
  have meas (c : C) : MeasurableSet (cell c) := (compact c).measurableSet
  refine ⟨⟨assembled_memLp cell compact mesh.disjoint _ (continuous_cellField frame h x),
    assembled_memLp cell compact mesh.disjoint _ (continuous_cellCurl frame h x)⟩, ?_⟩
  intro a b ψ hψ support
  let form (F : Vec) (p : Point) := F a * scalarPartial ψ b p - F b * scalarPartial ψ a p
  let paired (G : Vec) (p : Point) := curlPair a b G * ψ p
  have contPartial (j : Fin 3) : Continuous (scalarPartial ψ j) :=
    (hψ.continuous_fderiv (by decide)).clm_apply continuous_const
  have formInt (c : C) : IntegrableOn (fun p => form (cellField frame h x c p) p) (cell c) :=
    (Continuous.sub (((continuous_apply a).comp (continuous_cellField frame h x c)).mul (contPartial b))
      (((continuous_apply b).comp (continuous_cellField frame h x c)).mul (contPartial a))).continuousOn
        |>.integrableOn_compact (compact c)
  have pairInt (c : C) : IntegrableOn (fun p => paired (curl (cellField frame h x c) p) p) (cell c) := by
    have eq : curl (cellField frame h x c) = fun (_ : Point) k =>
        h⁻¹ ^ 2 * curlRow cells frame.incident c k x := by
      funext p k
      exact field_curl frame c x h p k
    rw [eq]
    exact (continuous_const.mul hψ.continuous).continuousOn.integrableOn_compact (compact c)
  have lhs := (integral_cells cell meas mesh.disjoint (fun p => form (field frame h x p) p)
    (fun c p => form (cellField frame h x c p) p) formInt fun c =>
      (assemble_agrees cell meas mesh.disjoint (cellField frame h x) c).mono fun p hp =>
        congrArg (fun F => form F p) hp).2
  have rhs := (integral_cells cell meas mesh.disjoint (fun p => paired (fieldCurl frame h x p) p)
    (fun c p => paired (curl (cellField frame h x c) p) p) pairInt fun c =>
      (assemble_agrees cell meas mesh.disjoint (fun c => curl (cellField frame h x c)) c).mono fun p hp =>
        congrArg (fun G => paired G p) hp).2
  exact lhs.trans ((mesh.facets.weakCurl x a b ψ hψ support).trans rhs.symm)

end

end Max.WhitneyPatchMeshAssembly

/-- info: 'Max.WhitneyPatchMeshAssembly.CertifiedMesh.hasWeakCurl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchMeshAssembly.CertifiedMesh.hasWeakCurl
