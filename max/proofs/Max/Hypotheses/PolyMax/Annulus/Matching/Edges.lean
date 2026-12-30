import Max.Hypotheses.PolyMax.Annulus.Matching.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Edges between binary patterns

Compressing a coordinate preserves previously compressed coordinates and
cannot decrease the edge count in any direction. In the resulting downward
closed family every vertex is shattered, and its downward degree is its size.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset

set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {s : Finset α} {j x : α}

/-- Upper endpoints of unit Hamming edges in direction `j`. -/
def edges (F : Finset (Finset α)) (j : α) :=
  F.filter fun s => j ∈ s ∧ s.erase j ∈ F

theorem mem_edges : s ∈ edges F j ↔ s ∈ F ∧ j ∈ s ∧ s.erase j ∈ F :=
  mem_filter

private theorem down_of_insert (h : insert x s ∈ F) (hx : x ∉ s) :
    s ∈ Down.compression x F := by
  simpa only [erase_insert hx] using Down.erase_mem_compression (a := x) h

private theorem down_edges (F : Finset (Finset α)) (hne : x ≠ j) :
    Down.compression x (edges F j) ⊆ edges (Down.compression x F) j := by
  intro s hs
  rw [mem_edges]
  rcases Down.mem_compression.mp hs with ⟨h, e⟩ | ⟨h, e⟩
  · obtain ⟨sm, jm, je⟩ := mem_edges.mp h
    obtain ⟨xm, _, xe⟩ := mem_edges.mp e
    rw [erase_right_comm] at xe
    exact ⟨Down.mem_compression.mpr (Or.inl ⟨sm, xm⟩), jm,
      Down.mem_compression.mpr (Or.inl ⟨je, xe⟩)⟩
  · have xn := insert_ne_self.mp (ne_of_mem_of_not_mem e h)
    obtain ⟨sm, jm, je⟩ := mem_edges.mp e
    rw [erase_insert_of_ne hne] at je
    exact ⟨down_of_insert sm xn, (mem_insert.mp jm).resolve_left (Ne.symm hne),
      down_of_insert je (notMem_mono (erase_subset _ _) xn)⟩

private theorem card_edges_le_down (F : Finset (Finset α)) (x j : α) :
    (edges F j).card ≤ (edges (Down.compression x F) j).card := by
  by_cases h : x = j
  · subst x
    apply card_le_card
    intro s hs
    obtain ⟨sm, jm, je⟩ := mem_edges.mp hs
    exact mem_edges.mpr ⟨Down.mem_compression.mpr (Or.inl ⟨sm, je⟩),
      jm, Down.erase_mem_compression sm⟩
  · simpa only [Down.card_compression] using card_le_card (down_edges F h)

private theorem down_closed (closed : ∀ s ∈ F, s.erase j ∈ F)
    (hs : s ∈ Down.compression x F) : s.erase j ∈ Down.compression x F := by
  by_cases eq : x = j
  · subst x
    exact Down.erase_mem_compression_of_mem_compression hs
  rcases Down.mem_compression.mp hs with ⟨h, e⟩ | ⟨h, e⟩
  · exact Down.mem_compression.mpr (Or.inl
      ⟨closed _ h, by rw [erase_right_comm]; exact closed _ e⟩)
  · have xn := insert_ne_self.mp (ne_of_mem_of_not_mem e h)
    have ins := closed _ e
    rw [erase_insert_of_ne eq] at ins
    exact down_of_insert ins (notMem_mono (erase_subset _ _) xn)

private theorem compress (F : Finset (Finset α)) (u : Finset α) :
    ∃ G : Finset (Finset α), G.card = F.card ∧
      G.shatterer ⊆ F.shatterer ∧ (∀ j, (edges F j).card ≤ (edges G j).card) ∧
      ∀ j ∈ u, ∀ s ∈ G, s.erase j ∈ G := by
  induction u using Finset.induction_on with
  | empty => exact ⟨F, rfl, Subset.rfl, fun _ => le_rfl, by simp⟩
  | insert x u _ ih =>
    obtain ⟨G, size, sh, ed, cl⟩ := ih
    refine ⟨Down.compression x G, (Down.card_compression _ _).trans size,
      (shatterer_compress_subset_shatterer x G).trans sh,
      fun j => (ed j).trans (card_edges_le_down G x j), ?_⟩
    intro j hj s hs
    rcases mem_insert.mp hj with rfl | hj
    · exact Down.erase_mem_compression_of_mem_compression hs
    · exact down_closed (cl j hj) hs

private theorem downward (closed : ∀ j, ∀ s ∈ F, s.erase j ∈ F) (hs : s ∈ F)
    (t : Finset α) (ht : t ⊆ s) : t ∈ F := by
  induction s using Finset.eraseInduction with
  | _ s ih =>
    by_cases e : t = s
    · exact e.symm ▸ hs
    obtain ⟨j, js, jt⟩ := (ssubset_iff_of_subset ht).mp (Finset.ssubset_iff_subset_ne.mpr ⟨ht, e⟩)
    exact ih j js (closed j s hs) (subset_erase.mpr ⟨ht, jt⟩)

/-- The unit-distance graph on a class of VC dimension at most `d` has at
most `d` times as many undirected edges as vertices. -/
theorem sum_edges_le [Fintype α] {d : ℕ} (hd : ∀ s, F.Shatters s → s.card ≤ d) :
    ∑ j, (edges F j).card ≤ d * F.card := by
  obtain ⟨G, size, sh, ed, cl⟩ := compress F univ
  have closed (j : α) : ∀ s ∈ G, s.erase j ∈ G := cl j (mem_univ _)
  calc
    _ ≤ ∑ j, (G.filter fun s => j ∈ s).card := sum_le_sum fun j _ =>
      (ed j).trans (card_le_card fun _ hs => mem_filter.mpr
        ⟨(mem_edges.mp hs).1, (mem_edges.mp hs).2.1⟩)
    _ = ∑ s ∈ G, s.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← card_filter]
      simp
    _ ≤ ∑ _s ∈ G, d := sum_le_sum fun s hs =>
      hd _ (mem_shatterer.mp (sh (mem_shatterer.mpr
        (shatters_of_forall_subset (downward closed hs)))))
    _ = _ := by rw [sum_const_nat (m := d) (by intros; rfl), size, mul_comm]

end Max.Hypotheses.PolyMax.Annulus.Matching
