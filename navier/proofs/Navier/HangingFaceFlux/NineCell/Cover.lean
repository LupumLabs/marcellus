import Navier.HangingFaceFlux.Quadtree.IntervalCover

/-! N7: `face_covered` and `sum_area_eq_of_face_covered` are rectangle analogues of the planar
`side_covered` and `sum_overlap_eq_of_covered` of `Quadtree.IntervalCover`, proved with its lemma
`biUnion_eq_of_pairwiseDisjoint_of_sum_card`. `projections_do_not_cover` and
`area_without_disjointness` are decided controls. -/

namespace Navier.HangingFaceFlux.NineCell

open Finset Quadtree

/-- The rectangle of unit squares `[a, a + w) × [b, b + v)`, empty when `w = 0` or `v = 0`; every
theorem below holds for all natural inputs. -/
def rect (a w b v : ℕ) : Finset (ℕ × ℕ) := Ico a (a + w) ×ˢ Ico b (b + v)

/-- The area of the overlap of two rectangles is the product of the run overlaps. -/
theorem card_rect_inter (a w b v c p d q : ℕ) : #(rect a w b v ∩ rect c p d q) =
    (min (a + w) (c + p) - max a c) * (min (b + v) (d + q) - max b d) := by
  rw [rect, rect, product_inter_product, card_product, card_run_inter_run, card_run_inter_run]

theorem card_rect (a w b v : ℕ) : #(rect a w b v) = w * v := by
  rw [rect, card_product, Nat.card_Ico, Nat.card_Ico, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]

/-- If the rectangles `rect (c i) (p i) (d i) (q i)`, `i ∈ s`, are pairwise disjoint and their
overlap areas with `rect a w b v` sum to `w * v`, every point of `rect a w b v` lies in one of
them. -/
theorem face_covered {ι : Type*} (s : Finset ι) (a w b v : ℕ) (c p d q : ι → ℕ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => rect (c i) (p i) (d i) (q i))
    (hsum : ∑ i ∈ s, (min (a + w) (c i + p i) - max a (c i)) *
      (min (b + v) (d i + q i) - max b (d i)) = w * v) :
    ∀ z ∈ rect a w b v, ∃ i ∈ s, z ∈ rect (c i) (p i) (d i) (q i) := by
  have hfill : s.biUnion (fun i => rect a w b v ∩ rect (c i) (p i) (d i) (q i)) = rect a w b v := by
    apply biUnion_eq_of_pairwiseDisjoint_of_sum_card
    · intro i _; exact inter_subset_left
    · intro i hi j hj hij
      exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right
    · simp only [card_rect_inter]; rw [hsum, card_rect]
  intro z hz
  rw [← hfill, mem_biUnion] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  exact ⟨i, hi, (mem_inter.mp hzi).2⟩

/-- If the rectangles are pairwise disjoint and every point of `rect a w b v` lies in one of
them, their overlap areas with `rect a w b v` sum to `w * v`. -/
theorem sum_area_eq_of_face_covered {ι : Type*} (s : Finset ι) (a w b v : ℕ) (c p d q : ι → ℕ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => rect (c i) (p i) (d i) (q i))
    (hcover : ∀ z ∈ rect a w b v, ∃ i ∈ s, z ∈ rect (c i) (p i) (d i) (q i)) :
    ∑ i ∈ s, (min (a + w) (c i + p i) - max a (c i)) *
      (min (b + v) (d i + q i) - max b (d i)) = w * v := by
  have hfill : s.biUnion (fun i => rect a w b v ∩ rect (c i) (p i) (d i) (q i)) = rect a w b v := by
    ext z
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨i, _, hz, _⟩; exact hz
    · intro hz
      obtain ⟨i, hi, hzi⟩ := hcover z hz
      exact ⟨i, hi, hz, hzi⟩
  have hcard := congrArg card hfill
  rw [card_biUnion fun i hi j hj hij =>
    (hdisj hi hj hij).mono inter_subset_right inter_subset_right] at hcard
  simp only [card_rect_inter] at hcard
  rw [hcard, card_rect]

/-- `Ico 0 1` and `Ico 1 2` are disjoint and their run overlaps with `Ico 0 2` sum to `2`, while
`(0, 1)` lies in `rect 0 2 0 2` and in neither `rect 0 1 0 1` nor `rect 1 1 1 1`. -/
theorem projections_do_not_cover :
    Disjoint (Ico 0 1) (Ico 1 2) ∧
      (min 2 1 - max 0 0) + (min 2 2 - max 0 1) = 2 ∧
      (0, 1) ∈ rect 0 2 0 2 ∧ (0, 1) ∉ rect 0 1 0 1 ∧ (0, 1) ∉ rect 1 1 1 1 := by
  decide

/-- `rect 0 2 0 1` is not disjoint from itself, two copies of it have overlap areas with
`rect 0 2 0 2` summing to `2 * 2`, and `(0, 1)` is not in it. -/
theorem area_without_disjointness :
    ¬ Disjoint (rect 0 2 0 1) (rect 0 2 0 1) ∧
      (min 2 2 - max 0 0) * (min 2 1 - max 0 0) + (min 2 2 - max 0 0) * (min 2 1 - max 0 0) =
        2 * 2 ∧
      (0, 1) ∉ rect 0 2 0 1 := by
  decide

end Navier.HangingFaceFlux.NineCell
