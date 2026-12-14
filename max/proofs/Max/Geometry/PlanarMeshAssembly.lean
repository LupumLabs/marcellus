import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Almost-everywhere assembly on a finite union of planar cells

`assemble cell pieces` takes, on `domain cell = ⋃ c, cell c`, the piece of some cell that contains
the point, and zero off the domain. When distinct cells meet in null sets, `assemble_agrees` says
that it agrees almost everywhere on each cell with that cell's piece, `integral_cells` splits an
integral over the domain into cell integrals, and `assembled_pairing` does so for the dot product
of two assembled planar fields. `memLp_assemble` gives square integrability of a continuous scalar
image of an assembled field with continuous pieces on compact cells.
-/

namespace Max.PlanarMeshAssembly

open MeasureTheory Set
open RemeshingWhitneyNoDwellGeometry (Point dot)
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {C : Type*}

/-- The union of the cells. -/
def domain (cell : C → Set Point) : Set Point := ⋃ c, cell c

/-- On the domain, the piece of a chosen cell that contains the point; zero elsewhere. Overlaps
of measure zero may use either piece. -/
def assemble {V : Type*} [Zero V] (cell : C → Set Point) (pieces : C → Point → V)
    (p : Point) : V :=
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

/-- One scalar integral over the domain, evaluated by its cell restrictions. -/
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

theorem continuous_dot {f g : Point → Point} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => dot (f p) (g p) := by
  unfold dot
  fun_prop

/-- The dot product of two assembled fields, integrated cell by cell. -/
theorem assembled_pairing (cell : C → Set Point) (compact : ∀ c, IsCompact (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (left right : C → Point → Point) (lc : ∀ c, Continuous (left c))
    (rc : ∀ c, Continuous (right c)) :
    (∫ p in domain cell, dot (assemble cell left p) (assemble cell right p)) =
      ∑ c, ∫ p in cell c, dot (left c p) (right c p) := by
  have meas := fun c => (compact c).measurableSet
  apply (integral_cells cell meas disjoint _ (fun c p => dot (left c p) (right c p)) ?_ ?_).2
  · intro c
    exact (continuous_dot (lc c) (rc c)).continuousOn.integrableOn_compact (compact c)
  · intro c
    filter_upwards [assemble_agrees cell meas disjoint left c,
      assemble_agrees cell meas disjoint right c] with p hl hr
    rw [hl, hr]

/-- A continuous scalar image `π` of an assembled field with continuous pieces on compact cells is
square integrable on the domain. -/
theorem memLp_assemble (cell : C → Set Point) (compact : ∀ c, IsCompact (cell c))
    (disjoint : Pairwise fun a b => AEDisjoint volume (cell a) (cell b))
    (pieces : C → Point → Point) (cont : ∀ c, Continuous (pieces c)) (π : Point → ℝ)
    (hπ : Continuous π) :
    MemLp (fun p => π (assemble cell pieces p)) 2 (volume.restrict (domain cell)) := by
  have measurable c := (compact c).measurableSet
  have component : AEStronglyMeasurable (fun p => π (assemble cell pieces p))
      (volume.restrict (domain cell)) := by
    rw [partition cell measurable disjoint, ← Measure.sum_fintype]
    exact aestronglyMeasurable_sum_measure_iff.mpr fun c =>
      (hπ.comp (cont c)).aestronglyMeasurable.congr
        ((assemble_agrees cell measurable disjoint pieces c).symm.mono fun _ eq =>
          congrArg π eq)
  refine (memLp_two_iff_integrable_sq component).2
    (integral_cells cell measurable disjoint _ (fun c p => (π (pieces c p)) ^ 2) ?_ ?_).1
  · intro c
    exact ((hπ.comp (cont c)).pow 2).continuousOn.integrableOn_compact (compact c)
  · intro c
    exact (assemble_agrees cell measurable disjoint pieces c).mono fun p hp =>
      congrArg (fun v => (π v) ^ 2) hp

end

end Max.PlanarMeshAssembly

/-- info: 'Max.PlanarMeshAssembly.assembled_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarMeshAssembly.assembled_pairing

/-- info: 'Max.PlanarMeshAssembly.memLp_assemble' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarMeshAssembly.memLp_assemble
