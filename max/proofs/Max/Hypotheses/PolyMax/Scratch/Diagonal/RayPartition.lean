import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPanels

/-! # Counting by disjoint injective patches

Count the full preimage in the extended nonnegative reals, including
infinite fibers. On the plane the regular part is a countable disjoint
union of measurable injective pieces. The omitted domain has zero
Jacobian, and its image is null by Sard.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPartition

open RaySurface RayPanels Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {X : Type*} {D : Set Plane} {F : Plane → Plane}

def number (S : Set X) (g : X → Plane) (a : Plane) : ℝ≥0∞ :=
  (S ∩ g ⁻¹' {a}).encard

theorem union (S : ℕ → Set X) (g : X → Plane)
    (sep : Pairwise fun i j => Disjoint (S i) (S j)) (a : Plane) :
    number (⋃ j, S j) g a = ∑' j, number (S j) g a := by
  let B (j) := S j ∩ g ⁻¹' {a}
  have h : univ.PairwiseDisjoint B :=
    fun _ _ _ _ ne => (sep ne).mono inter_subset_left inter_subset_left
  simp only [number,iUnion_inter,← ENNReal.tsum_set_one]
  exact ENNReal.tsum_biUnion (f := fun _ => 1) h

theorem one (h : InjOn F D) (a : Plane) :
    number D F a = (F '' D).indicator 1 a := by
  by_cases ha : a ∈ F '' D
  · rw [indicator_of_mem ha]
    obtain ⟨y,hy,rfl⟩ := ha
    have eq : D ∩ F ⁻¹' {F y} = {y} := by
      ext z
      exact ⟨fun hz => h hz.1 hy hz.2,fun e => e.symm ▸ (show y ∈ _ from ⟨hy,rfl⟩)⟩
    simp [number,eq]
  rw [indicator_of_notMem ha]
  have eq : D ∩ F ⁻¹' {a} = ∅ :=
    eq_empty_of_forall_notMem (fun y hy => ha ⟨y,hy.1,hy.2⟩)
  simp [number,eq]

structure Pieces (D : Set Plane) (F : Plane → Plane) where
  part : ℕ → Set Plane
  measurable : ∀ j, MeasurableSet (part j)
  sub : ∀ j, part j ⊆ D
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  injective : ∀ j, InjOn F (part j)
  omitted : ∀ y ∈ D \ ⋃ j, part j, (fderiv ℝ F y).det = 0

theorem exists_pieces (meas : MeasurableSet D) (diff : ∀ y ∈ D, ContDiffAt ℝ 1 F y) :
    Nonempty (Pieces D F) := by
  classical
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis Plane
  let U (j : ℕ) := if InjOn F (D ∩ b j) then D ∩ b j else ∅
  have m (j) : MeasurableSet (U j) := by
    unfold U
    split
    · exact meas.inter (hb.isOpen (mem_range_self _)).measurableSet
    exact MeasurableSet.empty
  have s (j) : U j ⊆ D := by
    unfold U
    split
    · exact inter_subset_left
    exact empty_subset _
  have inj (j) : InjOn F (U j) := by
    unfold U
    split
    · assumption
    exact injOn_empty _
  refine ⟨⟨disjointed U,MeasurableSet.disjointed m,
    fun j => (disjointed_subset U j).trans (s j),disjoint_disjointed U,
    fun j => (inj j).mono (disjointed_subset U j),?_⟩⟩
  intro y hy
  by_contra nz
  have bij := (det_ne_iff_bijective _).mp nz
  let E := ContinuousLinearEquiv.ofBijective (fderiv ℝ F y)
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have d : HasStrictFDerivAt F (E : Plane →L[ℝ] Plane) y :=
    (diff y hy.1).hasStrictFDerivAt one_ne_zero
  obtain ⟨_,⟨j,rfl⟩,hj,inv⟩ := hb.mem_nhds_iff.mp d.eventually_left_inverse
  have good : InjOn F (D ∩ b j) :=
    fun u hu v hv e => (inv hu.2).symm.trans ((congrArg _ e).trans (inv hv.2))
  apply hy.2
  rw [iUnion_disjointed]
  exact mem_iUnion.mpr ⟨j,by rw [show U j = D ∩ b j from if_pos good]; exact ⟨hy.1,hj⟩⟩

theorem Pieces.count (P : Pieces D F) {a : Plane} (reg : Regular F D a) :
    number D F a = ∑' j, (F '' P.part j).indicator (1 : Plane → ℝ≥0∞) a := by
  have same : D ∩ F ⁻¹' {a} = (⋃ j, P.part j) ∩ F ⁻¹' {a} := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨by_contra fun no => reg y hy.1 hy.2 (P.omitted y ⟨hy.1,no⟩),hy.2⟩
    exact inter_subset_inter_left _ (iUnion_subset P.sub)
  calc
    _ = number (⋃ j, P.part j) F a := congrArg (fun s : Set Plane => (s.encard : ℝ≥0∞)) same
    _ = _ := by rw [union _ _ P.disjoint]; exact tsum_congr fun j => one (P.injective j) a

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPartition
