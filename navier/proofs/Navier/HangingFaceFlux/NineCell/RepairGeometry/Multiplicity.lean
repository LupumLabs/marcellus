import Navier.HangingFaceFlux.NineCell.RepairGeometry.Admission

/-! Each chart containing a fixed leaf can be assigned to a different oriented face.
The index calculation also handles charts whose refined box is the leaf's parent. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry

open Cube DualGap DualScale

private theorem eq_of_idx {A B : Cube} (hl : A.l = B.l) (hi : ∀ s, A.idx s = B.idx s) : A = B :=
  Cube.ext hl (hi 0) (hi 1) (hi 2)

private theorem child_bounds {A B : Cube} (h : A ∈ B.children) (s : Fin 3) :
    2 * B.idx s ≤ A.idx s ∧ A.idx s < 2 * B.idx s + 2 := by
  obtain ⟨b, rfl⟩ := mem_children_iff.mp h
  rw [childAt_idx]
  have := (b s).isLt
  omega

private theorem mem_children_of_bounds {A B : Cube} (hl : A.l = B.l + 1)
    (hs : ∀ s, 2 * B.idx s ≤ A.idx s ∧ A.idx s < 2 * B.idx s + 2) : A ∈ B.children := by
  let b (s : Fin 3) : Fin 2 := ⟨A.idx s - 2 * B.idx s, by have := hs s; omega⟩
  refine mem_children_iff.mpr ⟨b, eq_of_idx hl (fun s => ?_)⟩
  rw [childAt_idx]
  simp only [b]
  have := hs s
  omega

private theorem parent_unique {A B C : Cube} (hB : A ∈ B.children) (hC : A ∈ C.children) :
    B = C := by
  have h1 := mem_children_level hB
  have h2 := mem_children_level hC
  apply eq_of_idx (by omega)
  intro s
  have := child_bounds hB s
  have := child_bounds hC s
  omega

private theorem across_inj {A B C : Cube} {t : Fin 3} {e : Fin 2}
    (hA : A.across t e = some C) (hB : B.across t e = some C) : A = B := by
  apply eq_of_idx ((across_level hA).symm.trans (across_level hB))
  obtain ⟨ha, hta⟩ := across_indices hA
  obtain ⟨hb, htb⟩ := across_indices hB
  intro s
  by_cases h : s = t
  · subst s; split_ifs at ha hb <;> omega
  · rw [← hta s h, ← htb s h]

/-- Across a child's face lies either a sibling or a child of the neighbor of its parent. -/
private theorem neighbor_of_child {A B C F : Cube} {t : Fin 3} {e : Fin 2}
    (hA : A ∈ B.children) (hC : A.across t e = some C) (hB : F.across t (1 - e) = some B) :
    C ∈ B.children ∨ C ∈ F.children := by
  obtain ⟨hn, htan⟩ := across_indices hC
  obtain ⟨hn', htan'⟩ := across_indices hB
  have hAl := mem_children_level hA
  have hCl := across_level hC
  have hBl := across_level hB
  have ha := child_bounds hA t
  by_cases hs : 2 * B.idx t ≤ C.idx t ∧ C.idx t < 2 * B.idx t + 2
  · left
    apply mem_children_of_bounds (by omega)
    intro s
    by_cases he : s = t
    · simpa only [he] using hs
    · rw [htan s he]; exact child_bounds hA s
  · right
    apply mem_children_of_bounds (by omega)
    intro s
    by_cases he : s = t
    · subst s
      fin_cases e <;> simp at hn hn' <;> omega
    · rw [htan s he, ← htan' s he]; exact child_bounds hA s

private theorem mem_parent_of_point {D : ℕ} {A B : Cube} (h : A ∈ B.children) (hD : B.l < D)
    {p : Fin 3 → ℕ} (hp : InCube D A p) : InCube D B p := by
  obtain ⟨b, rfl⟩ := mem_children_iff.mp h
  exact child_subset hD b hp

/-- A coarse role on one face of a leaf excludes a child role from the same direction. -/
private theorem roles_disjoint {D : ℕ} {L : List Cube} (ht : Tiles D L)
    {A F : Cube} {t : Fin 3} {e : Fin 2} (cA : Chart L A t e)
    (cF : Chart L F t (1 - e)) {B : Cube} (hB : F.across t (1 - e) = some B)
    (hAB : A ∈ B.children) : False := by
  obtain ⟨_, C, hC, hc⟩ := cA
  obtain ⟨hF, B', hB', hb⟩ := cF
  rw [hB] at hB'
  cases hB'
  let V := childAt C (fun _ => 0)
  have hVC : V ∈ C.children := mem_children_iff.mpr ⟨_, rfl⟩
  have hV := hc V hVC
  have hlV := mem_children_level hVC
  have hD := (ht.1 V hV).1
  have hVp : InCube D V (V.pos D) := fun _ => ⟨le_rfl, Nat.lt_add_of_pos_right (w_pos D V)⟩
  have hCp := mem_parent_of_point hVC (by omega) hVp
  have hdom (s : Fin 3) := (hVp s).2.trans_le (pos_add_w_le ht hV s)
  rcases neighbor_of_child hAB hC hB with hs | hs
  · have he := tiles_unique ht hV (hb C hs) hdom hVp hCp
    have := congrArg Cube.l he
    omega
  · have hlC := mem_children_level hs
    have hFp := mem_parent_of_point hs (by omega) hCp
    have he := tiles_unique ht hV hF hdom hVp hFp
    have := congrArg Cube.l he
    omega

private def opposite (s : Fin 3 × Fin 2) : Fin 3 × Fin 2 := (s.1, 1 - s.2)

private theorem opposite_opposite (s : Fin 3 × Fin 2) : opposite (opposite s) = s := by
  rcases s with ⟨t, e⟩
  simp [opposite]

private theorem charts_nodup {D : ℕ} {L : List Cube} (ht : Tiles D L) : (charts L).Nodup :=
  ((tiles_nodup ht).product (show sides.Nodup by decide)).filter _

/-- Every leaf of a tiled octree belongs to at most six charts. The bound also applies when
the query cube is outside the leaf list. -/
theorem chart_multiplicity_le_six {D : ℕ} {L : List Cube} (ht : Tiles D L) (A : Cube) :
    multiplicity L A ≤ 6 := by
  classical
  let uses (p : Cube × Fin 3 × Fin 2) :=
    A = p.1 ∨ ∃ B, p.1.across p.2.1 p.2.2 = some B ∧ A ∈ B.children
  let S := (charts L).filter fun p => decide (uses p)
  have facts {p : Cube × Fin 3 × Fin 2} (h : p ∈ S.toFinset) :
      Chart L p.1 p.2.1 p.2.2 ∧ uses p := by
    obtain ⟨hc, hu⟩ := List.mem_filter.mp (List.mem_toFinset.mp h : p ∈ S)
    exact ⟨of_decide_eq_true (List.mem_filter.mp hc).2, of_decide_eq_true hu⟩
  let charge (p : Cube × Fin 3 × Fin 2) := if p.1 = A then p.2 else opposite p.2
  have inj : Set.InjOn charge S.toFinset := by
    rintro ⟨K, s⟩ hp ⟨F, u⟩ hq he
    obtain ⟨hK, huK⟩ := facts hp
    obtain ⟨hF, huF⟩ := facts hq
    change Chart L K s.1 s.2 at hK
    change Chart L F u.1 u.2 at hF
    change A = K ∨ ∃ B, K.across s.1 s.2 = some B ∧ A ∈ B.children at huK
    change A = F ∨ ∃ B, F.across u.1 u.2 = some B ∧ A ∈ B.children at huF
    change (if K = A then s else opposite s) = (if F = A then u else opposite u) at he
    by_cases hk : K = A <;> by_cases hf : F = A <;> simp only [hk, hf, if_true, if_false] at he
    · rw [hk, hf, he]
    · subst K
      obtain ⟨B, hac, hab⟩ := huF.resolve_left (Ne.symm hf)
      have h : u = opposite s := by rw [he, opposite_opposite]
      subst u
      exact (roles_disjoint ht hK hF hac hab).elim
    · subst F
      obtain ⟨B, hac, hab⟩ := huK.resolve_left (Ne.symm hk)
      have h : s = opposite u := by rw [← he, opposite_opposite]
      subst s
      exact (roles_disjoint ht hF hK hac hab).elim
    · have h : s = u := by simpa only [opposite_opposite] using congrArg opposite he
      subst u
      obtain ⟨B, hb, hab⟩ := huK.resolve_left (Ne.symm hk)
      obtain ⟨C, hc, hac⟩ := huF.resolve_left (Ne.symm hf)
      obtain rfl := parent_unique hab hac
      rw [across_inj hb hc]
  have hn : S.Nodup := (charts_nodup ht).filter _
  calc multiplicity L A = S.length := by unfold multiplicity; rw [List.countP_eq_length_filter]
    _ = S.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ (Finset.univ : Finset (Fin 3 × Fin 2)).card :=
      Finset.card_le_card_of_injOn charge (fun _ _ => Finset.mem_univ _) inj
    _ = 6 := by decide

end Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry
