import Max.Hypotheses.PolyMax.Packing.Net.Bins

/-! # Counting changes of the nearby sites

At level k, use a center in the net two levels finer. Mark occupied half-open
shells. The resulting closed cutoffs also include sites exactly on
the outer boundary of a shell. For any such mark, the first
site outside the finer scale lies in one of three bins. The net estimate
bounds each bin uniformly, independently of the ambient dimension.
-/

namespace Max.Hypotheses.PolyMax.Packing.Charts

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {S : ℤ → Finset X}

private def level (d : ℝ) : ℤ :=
  if h : 0 < d then (exists_mem_Ico_zpow h (by norm_num : (1 : ℝ) < 2)).choose else 0

private theorem level_spec {d : ℝ} (hd : 0 < d) :
    scale (level d) ≤ d ∧ d < scale (level d+1) := by
  rw [level, dif_pos hd]
  exact (exists_mem_Ico_zpow hd (by norm_num : (1 : ℝ) < 2)).choose_spec

open scoped Classical in
/-- Marks use the finer net level as their first coordinate. -/
private def marks (P : Finset X) (S : ℤ → Finset X) : Finset (ℤ × X) :=
  ((P ×ˢ P).filter fun p =>
    0 < dist p.1 p.2 ∧ p.1 ∈ S (level (dist p.1 p.2)-2)).image
      fun p => (level (dist p.1 p.2)-2,p.1)

private theorem spec {m : ℤ × X} (hm : m ∈ marks P S) :
    m.2 ∈ S m.1 ∧ scale m.1 < nearest P m.1 m.2 ∧ nearest P m.1 m.2 < scale (m.1+3) := by
  classical
  obtain ⟨⟨c,y⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,hd,hc⟩ := mem_filter.mp h
  have e := level_spec hd
  let k := level (dist c y)-2
  have le : scale k < dist c y := (scale_mono (show k < level (dist c y) by unfold k; omega)).trans_le e.1
  have cert := nearest_spec (P := P) ⟨y,(mem_product.mp hp).2,le⟩
  obtain ⟨z,_,hz,hz'⟩ := cert.1
  refine ⟨hc,hz.trans_eq hz',?_⟩
  change nearest P k c < scale (k+3)
  rw [show k+3 = level (dist c y)+1 by unfold k; omega]
  exact (cert.2 y (mem_product.mp hp).2 le).trans_lt e.2

private theorem card_marks (h : Net P S) (ne : P.Nonempty) :
    (marks P S).card ≤ 30 * (P.card - 1) := by
  classical
  let B (j : ℤ) := (marks P S).filter fun a =>
    scale (a.1+j) ≤ nearest P a.1 a.2 ∧ nearest P a.1 a.2 < scale (a.1+j+1)
  have bound (j : ℤ) : (B j).card ≤ 10 * (P.card - 1) := by
    have le := h.bin_card ne (B j) j (fun _ ha => (spec (mem_filter.mp ha).1).1)
      (fun _ ha => (mem_filter.mp ha).2)
    rw [← Nat.cast_one, ← Nat.cast_sub (card_pos.mpr ne)] at le
    exact_mod_cast le
  have sub : marks P S ⊆ B 0 ∪ B 1 ∪ B 2 := by
    intro a ha
    obtain ⟨_,lo,hi⟩ := spec ha
    by_cases h1 : nearest P a.1 a.2 < scale (a.1+1)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa using And.intro lo.le h1⟩))
    by_cases h2 : nearest P a.1 a.2 < scale (a.1+2)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨ha,not_lt.mp h1, by rwa [show a.1+1+1 = a.1+2 by omega]⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨ha,not_lt.mp h2, by rwa [show a.1+2+1 = a.1+3 by omega]⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have le' := card_union_le (B 0) (B 1)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  omega

/-- A fixed center and cutoff for a split into nearby and distant sites. -/
structure Chart (X : Type*) where
  center : X
  radius : ℝ

private def marked (m : ℤ × X) : Chart X := ⟨m.2,scale (m.1+3)⟩

/-- One chart for each change of the nearby sites, and one singleton
chart per center. Reuse the latest occupied shell across any empty gap. -/
theorem cuts (h : Net P S) (ne : P.Nonempty) :
    ∃ A : Finset (Chart X), A.card ≤ P.card + 30 * (P.card - 1) ∧
      ∀ k : ℤ, ∀ c ∈ S (k-2), ∃ C ∈ A, C.center = c ∧ 0 ≤ C.radius ∧
        C.radius ≤ scale (k+1) ∧ ∀ p ∈ P, dist c p < scale (k+1) → dist c p ≤ C.radius := by
  classical
  let single (c : X) : Chart X := ⟨c,0⟩
  let A := P.image single ∪ (marks P S).image marked
  refine ⟨A, (card_union_le _ _).trans (Nat.add_le_add card_image_le
    (card_image_le.trans (card_marks h ne))), fun k c hc => ?_⟩
  have cp := h.sub _ hc
  let U := P.filter fun p => dist c p < scale (k+1)
  have cu : c ∈ U := mem_filter.mpr ⟨cp,by rw [dist_self]; exact scale_pos _⟩
  obtain ⟨y,hy,max⟩ := U.exists_max_image (dist c) ⟨c,cu⟩
  obtain ⟨yp,lt⟩ := mem_filter.mp hy
  by_cases zero : dist c y = 0
  · exact ⟨single c, mem_union_left _ (mem_image_of_mem _ cp),rfl,le_rfl,
      (scale_pos _).le,fun p hp hp' => (max p (mem_filter.mpr ⟨hp,hp'⟩)).trans_eq zero⟩
  have pos := lt_of_le_of_ne dist_nonneg (Ne.symm zero)
  obtain ⟨lo,hi⟩ := level_spec pos
  have le : level (dist c y) ≤ k := by
    have := scale_mono.lt_iff_lt.mp (lo.trans_lt lt)
    omega
  let b := level (dist c y)-2
  have mem : (b,c) ∈ marks P S := by
    refine mem_image.mpr ⟨(c,y),mem_filter.mpr ⟨mem_product.mpr ⟨cp,yp⟩,pos,?_⟩,rfl⟩
    exact h.nested (sub_le_sub_right le 2) hc
  refine ⟨marked (b,c),mem_union_right _ (mem_image_of_mem _ mem),rfl,(scale_pos _).le,?_⟩
  change scale (b+3) ≤ scale (k+1) ∧ ∀ p ∈ P, dist c p < scale (k+1) → dist c p ≤ scale (b+3)
  rw [show b+3 = level (dist c y)+1 by unfold b; omega]
  exact ⟨scale_mono.monotone (by omega),fun p hp hp' =>
    (max p (mem_filter.mpr ⟨hp,hp'⟩)).trans hi.le⟩

end
end Max.Hypotheses.PolyMax.Packing.Charts
