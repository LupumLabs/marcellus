import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySurface

/-! # An atlas counted once in physical space

Restrict to critical points with positive first field coordinate.
Use a countable basis and the regular levels of radial derivatives,
then disjoint the patches in space before mapping to directions.
No point with zero field, including a degenerate equilibrium, is included.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtlas

open Electrostatics RaySurface RayStrata Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}

def Domain (p : Fin n → Space) (q : Fin n → ℝ) :=
  {x | Discriminant.critical p q x ∧ 0 < field p q x 0}

theorem domain_measurable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    MeasurableSet (Domain p q) := by
  have closed := Discriminant.critical_closed hp hq
  have ct : ContinuousOn (fun x => field p q x 0) {x | Discriminant.critical p q x} :=
    fun _ h => ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
      (analyticAt_field h.1 q).continuousAt).continuousWithinAt
  convert closed.measurableSet.diff
    (ct.preimage_isClosed_of_isClosed closed (isClosed_Iic (a := (0:ℝ)))).measurableSet using 1
  ext x
  by_cases h : Discriminant.critical p q x <;> simp [Domain,h]

structure Atlas (S : Set Space) where
  piece : ℕ → Set Space
  proj : ℕ → Space →L[ℝ] Plane
  param : ℕ → Plane → Space
  cover : ⋃ j, piece j = S
  disjoint : Pairwise fun i j => Disjoint (piece i) (piece j)
  measurable : ∀ j, MeasurableSet (piece j)
  charts : ∀ j, Patch (piece j) (proj j) (param j)

theorem Atlas.sub (A : Atlas S) (j : ℕ) : A.piece j ⊆ S :=
  (subset_iUnion A.piece j).trans_eq A.cover

theorem Atlas.image (A : Atlas S) (j : ℕ) :
    MeasurableSet (A.proj j '' A.piece j) :=
  (A.measurable j).image_of_continuousOn_injOn (A.proj j).continuous.continuousOn
    (A.charts j).injective

theorem assemble (s : ℕ → Set Space) (meas : ∀ k, MeasurableSet (s k))
    (sub : ∀ k, s k ⊆ S)
    (localCharts : ∀ x ∈ S, ∃ k, x ∈ s k ∧ ∃ U ∈ 𝓝 x, ∃ P f, Patch (s k ∩ U) P f) :
    Nonempty (Atlas S) := by
  classical
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis Space
  let d := (Denumerable.eqv (ℕ × ℕ)).symm
  let V (j : ℕ) := s (d j).1 ∩ b (d j).2
  let ok (j : ℕ) := ∃ P f, Patch (V j) P f
  let U (j : ℕ) := if ok j then V j else ∅
  have legal (j : ℕ) : ∃ P f, Patch (U j) P f := by
    unfold U
    split
    · assumption
    exact ⟨0,0,fun _ h => h.elim,fun _ h => h.elim⟩
  have m (j) : MeasurableSet (U j) := by
    unfold U
    split
    · exact (meas _).inter (hb.isOpen (mem_range_self _)).measurableSet
    exact MeasurableSet.empty
  have all : ⋃ j, U j = S := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro j
      unfold U
      split
      · exact inter_subset_left.trans (sub _)
      exact empty_subset _
    intro x hx
    obtain ⟨k,hk,W,hw,P,f,chart⟩ := localCharts x hx
    obtain ⟨_,⟨i,rfl⟩,hi,inside⟩ := hb.mem_nhds_iff.mp hw
    obtain ⟨j,eq⟩ := d.surjective (k,i)
    have same : V j = s k ∩ b i := by simp [V,eq]
    have good : ok j := ⟨P,f,same.symm ▸ chart.mono (inter_subset_inter_right _ inside)⟩
    apply mem_iUnion.mpr
    exact ⟨j,by simp only [U,if_pos good,same]; exact ⟨hk,hi⟩⟩
  choose P f charts using legal
  exact ⟨⟨disjointed U,P,f,iUnion_disjointed.trans all,disjoint_disjointed U,
    MeasurableSet.disjointed m,fun j => (charts j).mono (disjointed_subset U j)⟩⟩

theorem exists_atlas (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) :
    Nonempty (Atlas (Domain p q)) := by
  let D := radial (p i) (det p q)
  let T := {x | Discriminant.critical p q x}
  let s (k) := Domain p q ∩ (T ∩ D k ⁻¹' {0})
  have ct (k) : ContinuousOn (D k) T :=
    fun _ h => (smooth h.1 q (p i) k 1).continuousAt.continuousWithinAt
  have meas (k) : MeasurableSet (s k) := (domain_measurable hp hq).inter
    ((ct k).preimage_isClosed_of_isClosed (Discriminant.critical_closed hp hq)
      isClosed_singleton).measurableSet
  refine assemble s meas (fun _ => inter_subset_left) ?_
  intro x hx
  obtain ⟨k,zero,nz⟩ := cover hp hq i hx.1
  exact ⟨k,⟨hx,hx.1,zero⟩,near (smooth hx.1.1 q (p i) k 1) nz (fun _ h => h.2.2)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtlas
