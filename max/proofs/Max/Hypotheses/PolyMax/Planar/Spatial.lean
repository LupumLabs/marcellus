import Max.Hypotheses.PolyMax.Planar.Support
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # A third point per degree on a sphere

For noncoplanar support, pass a plane through three sites and cut it
away. If the remaining support is coplanar, cut by its plane as well.
For positive residual degree each side contains three points, hence is
noncollinear on the sphere and satisfies the double bound.
-/

namespace Max.Hypotheses.PolyMax.Planar

open EuclideanGeometry Finset
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {w : ι → Space} {c : ι → ℂ} {d : ℕ}

/-- Cutting away a coplanar subset leaves a nonempty relation of one lower degree. -/
theorem plane_cut [DecidableEq ι] (h : Cancels w c (d+1))
    (nonplane : ¬Coplanar ℝ (w '' (supp c : Set ι)))
    (t : Finset ι) (ht : Coplanar ℝ (w '' (t : Set ι))) :
    ∃ a, Cancels w a d ∧ (supp a).Nonempty ∧ supp a ⊆ supp c \ t := by
  obtain ⟨v, hv, b, he⟩ := normal ht
  rw [Cancels] at h
  refine ⟨cut w c v b, h.2 v b, ?_, ?_⟩
  · by_contra hn
    apply nonplane
    apply coplanar_of_level hv (b := b)
    rintro _ ⟨i, hi, rfl⟩
    exact by_contra fun ne => hn ⟨i, cut_mem.mpr ⟨hi, ne⟩⟩
  · intro i hi
    obtain ⟨hc, hn⟩ := cut_mem.mp hi
    exact mem_sdiff.mpr ⟨hc, fun hit => hn (he _ (Set.mem_image_of_mem w hit))⟩

/-- A sphere contains no three collinear points, so positive degree forces the double bound. -/
theorem circle_bound (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    (h : Cancels w c d) (ne : (supp c).Nonempty) (hd : 0 < d) :
    2 * d + 2 ≤ (supp c).card := by
  have size := h.card_le hw ne
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card (supp c) by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega)
  let p (i : Fin 3) := w (e i)
  have inj : Function.Injective p := hw.comp (Subtype.val_injective.comp e.injective)
  have sub : Set.range p ⊆ Set.range w := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self _
  have nl := affineIndependent_iff_not_collinear.mp (sphere.affineIndependent sub inj)
  apply h.double_le hw
  intro line
  apply nl
  apply line.subset
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, (e i).property, rfl⟩

theorem Cancels.triple_le (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    (h : Cancels w c d) (nonplane : ¬Coplanar ℝ (w '' (supp c : Set ι))) :
    3 * d + 2 ≤ (supp c).card := by
  classical
  have ne : (supp c).Nonempty := by
    by_contra hn
    apply nonplane
    rw [not_nonempty_iff_eq_empty.mp hn, coe_empty, Set.image_empty]
    exact coplanar_empty _ _
  induction d generalizing c with
  | zero => exact h.card_le hw ne
  | succ d ih =>
    have size := h.card_le hw ne
    obtain ⟨t, ht, ht3⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ (supp c).card by omega)
    have ht' : Coplanar ℝ (w '' (t : Set ι)) := by
      obtain ⟨i, j, l, _, _, _, eq⟩ := card_eq_three.mp ht3
      simpa [eq, Set.image_insert_eq] using coplanar_triple ℝ (w i) (w j) (w l)
    obtain ⟨a, ha, na, sa⟩ := plane_cut h nonplane t ht'
    have small := card_le_card sa
    rw [card_sdiff_of_subset ht, ht3] at small
    by_cases hd : d = 0
    · have hsize := ha.card_le hw na
      omega
    by_cases flat : Coplanar ℝ (w '' (supp a : Set ι))
    · obtain ⟨b, hb, nb, sb⟩ := plane_cut h nonplane (supp a) flat
      have bound₁ := circle_bound hw sphere ha na (Nat.pos_of_ne_zero hd)
      have bound₂ := (circle_bound hw sphere hb nb (Nat.pos_of_ne_zero hd)).trans (card_le_card sb)
      have sub : supp a ⊆ supp c := fun _ hi => (mem_sdiff.mp (sa hi)).1
      rw [card_sdiff_of_subset sub] at bound₂
      omega
    · have le := ih ha flat na
      omega

end Max.Hypotheses.PolyMax.Planar
