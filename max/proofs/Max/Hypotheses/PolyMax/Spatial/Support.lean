import Max.Hypotheses.PolyMax.Spatial.Affine
import Max.Hypotheses.PolyMax.Planar.Spatial

/-! # Four points per degree on a real sphere

In linear general position a degree-d relation needs at least 4d points.
We prove simultaneously that the space of relations on at most 4d+1
points has dimension at most one. The induction uses the four affine
multiples of a single relation and the six obtained from a pencil.
Otherwise cut a plane containing at least four points.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Planar Finset Module Submodule EuclideanGeometry

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {w : ι → Space} {s : Finset ι} {d : ℕ}

private theorem five (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    (gen : General w s) {c : ι → ℝ} (hc : c ∈ relations w s (d+1)) (ne : c ≠ 0) :
    5 ≤ (support c).card := by
  obtain ⟨sub, hz⟩ := mem_relations.mp hc
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have nonempty : (support c).Nonempty := ⟨i, mem_support.mpr hi⟩
  have first : 2 * (d+1) + 2 ≤ (support c).card :=
    circle_bound hw sphere hz nonempty (by omega)
  have np := gen _ sub (by omega)
  have second : 3 * (d+1) + 2 ≤ (support c).card := hz.triple_le hw sphere np
  omega

theorem general_bounds (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    (gen : General w s) (d : ℕ) :
    (∀ c ∈ relations w s (d+1), c ≠ 0 → 4 * (d+1) ≤ (support c).card) ∧
    (s.card ≤ 4 * (d+1) + 1 → finrank ℝ (relations w s (d+1)) ≤ 1) := by
  classical
  induction d generalizing s with
  | zero =>
    have b : ∀ c ∈ relations w s 1, c ≠ 0 → 5 ≤ (support c).card :=
      fun _ h ne => five hw sphere gen h ne
    refine ⟨fun c h ne => le_trans (by decide : 4 ≤ 5) (b c h ne), fun cap => ?_⟩
    by_contra! bad
    have eq := (ratios (by omega : s.card ≤ 5 + 1) b bad).1
    omega
  | succ d ih =>
    have b (c) (hc : c ∈ relations w s (d+2)) (ne : c ≠ 0) :
        4 * (d+2) ≤ (support c).card := by
      by_contra! small
      have lower := five hw sphere gen hc ne
      obtain ⟨sub, hz⟩ := mem_relations.mp hc
      have rank := four_relations (s := support c) (w := w) (d := d+1)
        (mem_relations.mpr ⟨Subset.rfl, hz⟩) (gen _ sub (by omega))
      obtain ⟨u, hu, eq⟩ := le_card_iff_exists_subset_card.mp
        (show 2 ≤ (support c).card by omega)
      have drop := delete (s := support c) (w := w) (d := d+1) u
      have up := (ih (gen.subset (sdiff_subset.trans sub : support c \ u ⊆ s))).2 (by
        rw [card_sdiff_of_subset hu]; omega)
      omega
    refine ⟨b, fun cap => ?_⟩
    by_contra! bad
    obtain ⟨size, c, hc, full, t, inj, nz, htc⟩ := ratios cap b bad
    have rank := six_relations gen sphere (by omega) hc full inj nz htc
    obtain ⟨u, hu, eq⟩ := le_card_iff_exists_subset_card.mp (show 4 ≤ s.card by omega)
    have drop := delete (s := s) (w := w) (d := d+1) u
    have up := (ih (gen.subset (sdiff_subset : s \ u ⊆ s))).2 (by
      rw [card_sdiff_of_subset hu]; omega)
    omega

private theorem general_complex (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    {c : ι → ℂ} (gen : General w (supp c)) (h : Cancels w c (d+1))
    (ne : (supp c).Nonempty) : 4 * (d+1) ≤ (supp c).card := by
  obtain ⟨i, hi⟩ := ne
  have choose : ∃ L : ℂ →ₗ[ℝ] ℝ, L (c i) ≠ 0 := by
    by_contra! hn
    exact mem_supp.mp hi (Complex.ext (hn Complex.reLm) (hn Complex.imLm))
  obtain ⟨L, hn⟩ := choose
  let a (j) := L (c j)
  have sub : support a ⊆ supp c := by
    intro j hj
    exact mem_supp.mpr (fun he => mem_support.mp hj (by simp [a, he]))
  have ha : a ∈ relations w (supp c) (d+1) := mem_relations.mpr ⟨sub, component h L⟩
  exact ((general_bounds hw sphere gen d).1 a ha (fun e => hn (congrFun e i))).trans
    (card_le_card sub)

/-- Noncoplanar support on a real sphere requires four points per
degree. The separate three-point count is stronger at degree one. -/
theorem quarter_le (hw : Function.Injective w) (sphere : Cospherical (Set.range w))
    {c : ι → ℂ} (h : Cancels w c d) (np : ¬Coplanar ℝ (w '' (supp c : Set ι))) :
    4 * d ≤ (supp c).card := by
  classical
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    have size := h.triple_le hw sphere np
    by_cases hd : d = 0
    · omega
    by_cases gen : General w (supp c)
    · exact general_complex hw sphere gen h (card_pos.mp (by omega))
    unfold General at gen
    push Not at gen
    obtain ⟨u, hu, count, plane⟩ := gen
    obtain ⟨a, ha, na, sa⟩ := plane_cut h np u plane
    have small := card_le_card sa
    rw [card_sdiff_of_subset hu] at small
    by_cases flat : Coplanar ℝ (w '' (supp a : Set ι))
    · obtain ⟨b, hb, nb, sb⟩ := plane_cut h np (supp a) flat
      have left := circle_bound hw sphere ha na (Nat.pos_of_ne_zero hd)
      have right := (circle_bound hw sphere hb nb (Nat.pos_of_ne_zero hd)).trans (card_le_card sb)
      have sub : supp a ⊆ supp c := sa.trans sdiff_subset
      rw [card_sdiff_of_subset sub] at right
      omega
    · have le := ih ha flat
      omega

end Max.Hypotheses.PolyMax.Spatial
