import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Geometry

/-! # Counts on the two open sides

The maxima split into two disjoint sets. The positive sites split into three, since some
may lie on the axis. The identities use extended cardinality throughout, without a hidden
assumption that the roots are finite. The last two lemmas handle collinear sites and the
case of no positive site.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Count

open Statement Geometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e o : Space} {b : ℝ} {k l : Fin n}

/-- Exactly the labels other than k and l are positive. -/
theorem positive_iff (hq : TwoNegative q k l) {j : Fin n} :
    j ∈ positive q ↔ j ≠ k ∧ j ≠ l := by
  constructor
  · intro h
    exact ⟨fun hj => hq.left.not_gt (hj ▸ h), fun hj => hq.right.not_gt (hj ▸ h)⟩
  · exact fun h => hq.pos j h.1 h.2

/-- There are exactly two more labels than positive sites. -/
theorem positive_count (hq : TwoNegative q k l) : (positive q).encard + 2 = n := by
  have compl : (positive q)ᶜ = {k, l} := by
    ext j
    simp only [Set.mem_compl_iff, positive_iff hq, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h := Set.encard_add_encard_compl (positive q)
  rwa [compl, Set.encard_pair hq.ne, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at h

/-- For m + 2 labels the positive site count is m. -/
theorem positive_count_eq {m : ℕ} {q : Fin (m + 2) → ℝ} {k l : Fin (m + 2)}
    (hq : TwoNegative q k l) : (positive q).encard = m := by
  have h := positive_count hq
  rw [← (Set.toFinite _).cast_ncard_eq] at h ⊢
  have count : (positive q).ncard + 2 = m + 2 := by exact_mod_cast h
  rw [Nat.add_right_cancel count]

/-- The three parts of the positive sites, including those on the axis, count exactly. -/
theorem source_count (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) :
    (positive q).encard = (sources p q o e).encard + (sources p q o (-e)).encard +
      (axial p q o e).encard := by
  have cover : positive q = sources p q o e ∪ sources p q o (-e) ∪ axial p q o e := by
    ext j
    constructor
    · intro h
      rcases lt_trichotomy 0 ⟪e, p j - o⟫ with up | eq | dn
      · exact Or.inl (Or.inl ⟨h, up⟩)
      · exact Or.inr ⟨h, eq.symm⟩
      · exact Or.inl (Or.inr ⟨h, by rw [inner_neg_left]; exact neg_pos.mpr dn⟩)
    · rintro ((h | h) | h) <;> exact h.1
  have dis : Disjoint (sources p q o e) (sources p q o (-e)) := by
    refine Set.disjoint_left.mpr fun j up dn => ?_
    have lt := dn.2
    rw [inner_neg_left, neg_pos] at lt
    exact up.2.not_gt lt
  have dis' : Disjoint (sources p q o e ∪ sources p q o (-e)) (axial p q o e) := by
    refine Set.disjoint_left.mpr fun j sides axis => ?_
    rcases sides with h | h
    · exact h.2.ne' axis.2
    · have lt := h.2
      rw [inner_neg_left, axis.2, neg_zero] at lt
      exact lt_irrefl _ lt
  rw [cover, Set.encard_union_eq dis', Set.encard_union_eq dis]

/-- The two strict side counts never exceed the total positive count in sum. -/
theorem source_le (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) :
    (sources p q o e).encard + (sources p q o (-e)).encard ≤ (positive q).encard := by
  rw [source_count p q o e]
  exact le_self_add

/-- The strict sides cover the in-plane crests, including when there is no positive site. -/
theorem maxima_union (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    maxima p q v b = above (maxima p q v b) (p k) e ∪ above (maxima p q v b) (p k) (-e) := by
  ext x
  constructor
  · intro hx
    rcases lt_or_gt_of_ne (off_axis f pos hx) with lt | gt
    · exact Or.inr ⟨hx, by rw [inner_neg_left]; exact neg_pos.mpr lt⟩
    · exact Or.inl ⟨hx, gt⟩
  · rintro (h | h) <;> exact h.1

/-- The count of in-plane maxima is the sum of the two open side counts. -/
theorem maxima_count (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    (maxima p q v b).encard = (above (maxima p q v b) (p k) e).encard +
      (above (maxima p q v b) (p k) (-e)).encard := by
  exact (congrArg Set.encard (maxima_union f pos)).trans (Set.encard_union_eq
    (Set.disjoint_left.mpr fun x up dn => by
      have lt := dn.2
      rw [inner_neg_left, neg_pos] at lt
      exact up.2.not_gt lt))

/-- Exclusion of opposite-side pairs means at least one open side is empty. -/
theorem noOpposite_iff {S : Set Space} :
    NoOpposite S o e ↔ above S o e = ∅ ∨ above S o (-e) = ∅ := by
  constructor
  · intro h
    rcases Set.eq_empty_or_nonempty (above S o e) with empty | ⟨x, up⟩
    · exact Or.inl empty
    refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun y dn => ?_)
    have lt := dn.2
    rw [inner_neg_left, neg_pos] at lt
    exact h x up.1 y dn.1 up.2 lt
  · rintro (empty | empty) x hx y hy up dn
    · exact Set.eq_empty_iff_forall_notMem.mp empty x ⟨hx, up⟩
    · exact Set.eq_empty_iff_forall_notMem.mp empty y
        ⟨hy, by rw [inner_neg_left]; exact neg_pos.mpr dn⟩

/-- For crests, exclusion of opposite-side pairs puts every point in one open side. -/
theorem single_side (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (h : NoOpposite (maxima p q v b) (p k) e) :
    maxima p q v b = above (maxima p q v b) (p k) e ∨
      maxima p q v b = above (maxima p q v b) (p k) (-e) := by
  have cover := maxima_union f pos
  rcases noOpposite_iff.mp h with empty | empty
  · exact Or.inr (by rwa [empty, Set.empty_union] at cover)
  · exact Or.inl (by rwa [empty, Set.union_empty] at cover)

/-- If both strict sides are empty of positive sites, there are no in-plane crests. -/
theorem empty_of_axial (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (axis : ∀ j ∈ positive q, ⟪e, p j - p k⟫ = 0) : maxima p q v b = ∅ := by
  have up : sources p q (p k) e = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun j h => h.2.ne' (axis j h.1)
  have dn : sources p q (p k) (-e) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun j h => ?_
    have lt := h.2
    rw [inner_neg_left, axis j h.1, neg_zero] at lt
    exact lt_irrefl _ lt
  have below := empty_above (reverse f) pos (by rwa [neg_neg])
  rw [maxima_union f pos, empty_above f pos dn, below, Set.empty_union]

/-- Collinear configurations have no in-plane crests in any plane through all sites. -/
theorem empty_of_collinear (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (col : Collinear ℝ (Set.range p)) : maxima p q v b = ∅ := by
  refine empty_of_axial f pos fun j _ => height_zero_of_mem_line f ?_
  exact col.mem_affineSpan_of_mem_of_ne (Set.mem_range_self k) (Set.mem_range_self l)
    (Set.mem_range_self j) f.distinct

/-- With only the two marked charges there are no counted points. -/
theorem empty_of_no_positive (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (empty : positive q = ∅) : maxima p q v b = ∅ :=
  empty_of_axial f hq.pos fun j h => (Set.eq_empty_iff_forall_notMem.mp empty j h).elim

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Count
