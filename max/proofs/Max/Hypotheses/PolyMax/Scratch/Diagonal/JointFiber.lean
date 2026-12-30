import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPencil

/-! # Countability of a full physical fiber for generic observations

For each smooth chart Sard removes the critical values, leaving
countably many injective pieces. Countability is needed on the
entire legal fiber to exclude an arc on which the physical determinant
is identically zero. A finite sample on that arc cannot replace it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFiber

open Electrostatics RaySurface RayAtlas RayAngle RayIntegral RayPanels RayPartition
open Set MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {S : Set Space} {F : Plane → Plane} {D : Set Plane} {R : Space → Plane} {a : Plane}

theorem one (pieces : Pieces D F) (good : Regular F D a) : (D ∩ F ⁻¹' {a}).Countable := by
  let U (i) := pieces.part i ∩ F ⁻¹' {a}
  have tiny (i) : (U i).Subsingleton := fun _ h _ k =>
    pieces.injective i h.1 k.1 ((show F _ = a from h.2).trans (show F _ = a from k.2).symm)
  refine (countable_iUnion fun i => (tiny i).countable).mono ?_
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show y ∈ ⋃ i, pieces.part i by
    by_contra missed
    exact good y hy.1 hy.2 (pieces.omitted y ⟨hy.1,missed⟩))
  exact mem_iUnion.mpr ⟨i,hi,hy.2⟩

theorem thin (A : Atlas S) (diff : ∀ x ∈ S, ContDiffAt ℝ 1 R x) :
    ∀ᵐ a : Plane ∂volume, (S ∩ R ⁻¹' {a}).Countable := by
  let F (j : ℕ) := R ∘ A.param j
  have ct := RayIntegral.smooth A diff
  let pieces := fun j => Classical.choice (exists_pieces (A.image j) (ct j))
  filter_upwards [ae_all_iff.mpr fun j => sard (ct j)] with a good
  let U (j : ℕ) := A.param j '' (params A j ∩ F j ⁻¹' {a})
  have small (j : ℕ) : (U j).Countable := (one (pieces j) (good j)).image _
  refine (countable_iUnion small).mono ?_
  rintro x ⟨hx,hit⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.cover.symm ▸ hx)
  have eq := (A.charts j).inverse x hj
  exact mem_iUnion.mpr ⟨j,A.proj j x,⟨mem_image_of_mem _ hj,by
    change R (A.param j (A.proj j x)) = a
    rw [eq]
    exact hit⟩,eq⟩

theorem regular (A : Atlas S) (diff : ∀ x ∈ S, ContDiffAt ℝ 1 R x) :
    ∀ᵐ a : Plane ∂volume, ∀ x ∈ S, R x = a → Function.Surjective (fderiv ℝ R x) := by
  filter_upwards [ae_all_iff.mpr fun j => sard (RayIntegral.smooth A diff j)] with a ok
  intro x hx eq
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.cover.symm ▸ hx)
  have ch := A.charts j
  have same := ch.inverse x hj
  have nz := ok j _ (mem_image_of_mem (A.proj j) hj)
    (by rw [Function.comp_apply,same,eq])
  have d := ((show ContDiffAt ℝ 1 R (A.param j (A.proj j x)) by
    rw [same]; exact diff x hx).differentiableAt one_ne_zero).hasFDerivAt
  rw [(d.comp _ ((ch.smooth x hj).differentiableAt one_ne_zero).hasFDerivAt).fderiv,
    same] at nz
  intro v
  obtain ⟨u,hu⟩ := ((det_ne_iff_bijective _).mp nz).2 v
  exact ⟨_,hu⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFiber
