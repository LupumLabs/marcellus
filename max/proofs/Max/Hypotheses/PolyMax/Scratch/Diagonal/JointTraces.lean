import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull

/-! # Countable curve covers before observing field bearings

Keep the actual traces so the same curve can be swept out by
lines. This is a one-dimensional covering statement in physical
space, independent of the charge array and of a field projection.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTraces

open Electrostatics RaySurface RayAtlas RayAngle RayIntegral RayPanels JointCurve
open MeasureTheory Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S T : Set Space}

def Covered (S : Set Space) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (f : ι → ℝ → Space), S ⊆ ⋃ i, trace (f i)

theorem Covered.sub (h : Covered T) (s : S ⊆ T) : Covered S := by
  obtain ⟨α,c,f,cover⟩ := h
  exact ⟨α,c,f,s.trans cover⟩

theorem combine {α : Type} [Countable α] {Z : α → Set Space}
    (h : ∀ i, Covered (Z i)) : Covered (⋃ i, Z i) := by
  choose ι c f sub using h
  letI : ∀ i, Countable (ι i) := c
  refine ⟨Σ i, ι i,inferInstance,fun j => f j.1 j.2,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (sub i hi)
  exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩

theorem near (chart : ∀ x ∈ S, ∃ f : ℝ → Space, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ trace f) :
    Covered S := by
  choose f good using chart
  let U (x : Space) (hx : x ∈ S) := {y | y ∈ S → y ∈ trace (f x hx)}
  obtain ⟨B,hb,sub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U good
  refine ⟨B,hb.to_subtype,fun z => f z.val z.val.property,?_⟩
  intro y hy
  obtain ⟨x,hx,here⟩ := mem_iUnion₂.mp (sub hy)
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,here hy⟩

theorem Covered.miss (p : Fin n → Space) (q : Fin n → ℝ) (h : Covered S) :
    Absent p q S := by
  obtain ⟨α,c,f,sub⟩ := h
  exact JointNull.countable _ sub fun _ => curve ..

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTraces
