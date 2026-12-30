import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCap
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Many

/-! # Remove all boundary losses at once

For a fixed set of individual reversals and a common sample of failed
starts, discard at most two starts per label. Every surviving start
then sees an actual interior singularity on each selected reversal.
The surviving rows and columns form a rectangle, with no mixing of
initial configurations or of distinct regular components.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Trim

open Finset Electrostatics Cube Transport Obstacle FoldCap Many

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}
  {T : Finset Space} {L : Vertex n}

def Contact (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∃ h : Nondegenerate p q x, Collision h i

def Unbounded (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∃ h : Nondegenerate p q x, Infinity h i

open scoped Classical

theorem at_site (data : Prepared.Data p q) (i : Fin n) (T : Finset Space) :
    (T.filter (Contact p q i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨_,ca⟩ := (mem_filter.mp ha).2
  obtain ⟨_,cb⟩ := (mem_filter.mp hb).2
  exact PoleCap.one data.inj (data.boundary i).1 ca cb

theorem outside (data : Prepared.Data p q) (i : Fin n) (T : Finset Space) :
    (T.filter (Unbounded p q i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨_,ca⟩ := (mem_filter.mp ha).2
  obtain ⟨_,cb⟩ := (mem_filter.mp hb).2
  exact InfinityCap.one (data.active i) (data.boundary i).2 ca cb

theorem rectangle (data : Prepared.Data p q) (block : Block p q L T) :
    ∃ U ⊆ T, T.card ≤ U.card + 2*L.card ∧
      ∀ x ∈ U, ∀ i ∈ L, ∃ t, Hits p q i t x := by
  let B (i : Fin n) := T.filter (Contact p q i) ∪ T.filter (Unbounded p q i)
  let E := L.biUnion B
  have size : E.card ≤ 2*L.card := by
    calc
      _ ≤ ∑ i ∈ L, (B i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L, 2 := sum_le_sum fun i _ =>
        (card_union_le _ _).trans (Nat.add_le_add (at_site data i T) (outside data i T))
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨T \ E,sdiff_subset,?_,?_⟩
  · have sub : T ⊆ (T \ E) ∪ E := by
      intro x hx
      by_cases he : x ∈ E
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left size _))
  intro x hx i hi
  obtain ⟨mem,good⟩ := mem_sdiff.mp hx
  have avoid : x ∉ B i := fun h => good (mem_biUnion.mpr ⟨i,hi,h⟩)
  obtain ⟨h,fail⟩ := block x mem
  rcases (classify h data.inj data.active i).mp (fail i hi) with sing | col | far
  · obtain ⟨z,cl,root,bad⟩ := sing
    exact ⟨z.1,h,z.2,⟨root,fun reg => bad reg.2⟩,cl⟩
  · exact (avoid (mem_union_left _ (mem_filter.mpr ⟨mem,h,col⟩))).elim
  exact (avoid (mem_union_right _ (mem_filter.mpr ⟨mem,h,far⟩))).elim

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Trim
